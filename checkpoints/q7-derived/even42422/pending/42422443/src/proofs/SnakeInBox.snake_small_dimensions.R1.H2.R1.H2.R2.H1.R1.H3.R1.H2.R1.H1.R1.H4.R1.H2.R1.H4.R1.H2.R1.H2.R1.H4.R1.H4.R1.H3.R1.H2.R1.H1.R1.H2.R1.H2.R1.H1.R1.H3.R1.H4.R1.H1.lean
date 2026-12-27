import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s34718 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17248821441) (lf 111062083518506) (lf 90117)) (node (lf 88859811120682653817520134) (lf 954870335869190202) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101532530700077006856) (lf 8265105211006091182126) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7852564549) (lf 882810541734133802) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3359031) (lf 1098986069003108408) (lf 11476770955)) (node (lf 91276186993368266130636814) (lf 1117009268907638868) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750395977) (lf 981890277923422272) (lf 53331750395977) (lf 53331750395977)) (node (lf 2072811) (lf 13289119814) (lf 2072811) (lf 2072811))) (node (node (lf 1220755) (lf 3539287) (lf 8560235120479169036368) (lf 1220755)) (node (lf 1107989974220062870) (lf 981870486714155036) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1098999269653364932) (lf 1135039055815114824) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724936103172250566740) (lf 127552476479496) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 88521223348365) (lf 85767007526940) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 1008898681950797864) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709890977949) (lf 105015977697340) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025499227619420) (lf 7748524305053594992660) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1597579) (lf 3408145) (lf 936852081955274800) (lf 1597579)) (node (lf 22542605918217) (lf 981891934036115520) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173196812426) (lf 1008906378532159542) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040927463) (lf 115461539381296) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3440961) (lf 7674728343549600366652) (lf 1171471)) (node (lf 7583703087) (lf 1135043456478969976) (lf 7583703087) (lf 7583703087)) (node (lf 16107962577) (lf 9150512907644345892928) (lf 16107962577) (lf 16107962577)) (node (lf 16175194319) (lf 1044950575089516626) (lf 16175194319) (lf 16175194319))) (node (node (lf 5838659603) (lf 3162467) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550665770) (lf 9298167905236374257692) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798001593970114710) (lf 1080981565829988428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 891789696731316236) (lf 2023543) (lf 2023543))) (node (node (lf 221207) (lf 878307491728326696) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 9298140890235679752232) (lf 1613893) (lf 1613893)) (node (lf 778327) (lf 990866691188293640) (lf 778327) (lf 778327)) (node (lf 16980549821) (lf 114354578391076) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 10000375941) (lf 3440927) (lf 1044946171204288560) (lf 10000375941)) (node (lf 57727649128457) (lf 131952334995528) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 8265123229802647207990) (lf 1695823) (lf 1695823)) (node (lf 108807751488355205487820872) (lf 114362027737144) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3288440841) (lf 3375433) (lf 108864805060676) (lf 3288440841)) (node (lf 12550824083) (lf 783712102170083356) (lf 12550824083) (lf 12550824083)) (node (lf 133605361361107) (lf 9298239982621621616704) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161131920359472) (lf 74770012209160) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10067542152) (lf 3252619) (lf 10067542152) (lf 10067542152)) (node (lf 1423205656265465914) (lf 7822239234749645635624) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 120410684874907) (lf 9150539936938691559502) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259515496) (lf 8117414146134136815628) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1564815) (lf 927837191689322542) (lf 1564815) (lf 1564815)) (node (lf 1026937276495052932) (lf 8855274920576303972398) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1153045214564941984) (lf 12818939916) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105595) (lf 13959299108) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208417415) (lf 3424553) (lf 120958225186866) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 136352529055820) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125297862) (lf 1080966172667117626) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117024664621465768) (lf 1098983325056270396) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5570453523) (lf 3440975) (lf 8117504250012521594950) (lf 5570453523)) (node (lf 31339772796967) (lf 8265006121918684200988) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 1135020364117164104) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662515) (lf 97865662087176) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698373275) (lf 3383707) (lf 14698373275) (lf 14698373275)) (node (lf 1548445) (lf 8043645199630836695080) (lf 1548445) (lf 1548445)) (node (lf 51133398229021) (lf 9150666041026793046100) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615707) (lf 127552744914956) (lf 8389615707) (lf 8389615707))) (node (node (lf 319523) (lf 100060390408227) (lf 319523) (lf 319523)) (node (lf 1035945575865442498) (lf 1116988373153153070) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1876163) (lf 103360468844580) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 103365233573926) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 97860293378096) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 105564055601216) (lf 100616656707719) (lf 100616656707719)) (node (lf 58829979623499) (lf 9150666020136072118318) (lf 58829979623499) (lf 58829979623499)) (node (lf 16443580645) (lf 945849386612178986) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476885643) (lf 3522871) (lf 936859778536783928) (lf 11476885643)) (node (lf 96218744414351) (lf 1008923977362178134) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223437) (lf 1135012667535720512) (lf 6510223437) (lf 6510223437)) (node (lf 2072805) (lf 936859779543466058) (lf 2072805) (lf 2072805))) (node (node (lf 14295408787) (lf 3490139) (lf 9003056057440805912656) (lf 14295408787)) (node (lf 66524279136297) (lf 1134992876326453276) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002017000365523092) (lf 981897974504865868) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 747674506507878412) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121508719730837) (lf 927831143905607708) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231151776) (lf 8043708250025619996712) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 139103322218709) (lf 630578720997998600) (lf 139103322218709) (lf 139103322218709)) (node (lf 14020088513050675216444) (lf 8117504222524730900500) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 872488965) (lf 3522833) (lf 909834881834975280) (lf 872488965)) (node (lf 57727649128487) (lf 1080971125838446656) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921869) (lf 954863182198439990) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911047) (lf 120952655151152) (lf 16040911047) (lf 16040911047))) (node (node (lf 647183) (lf 3547567) (lf 7674755365147364638780) (lf 647183)) (node (lf 7583834161) (lf 7084306414808068325404) (lf 7583834161) (lf 7583834161)) (node (lf 47834460741651) (lf 9150539929242110165056) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040911055) (lf 15570821224) (lf 16040911055) (lf 16040911055))) (node (node (lf 1499287) (lf 3211625) (lf 1499287) (lf 1499287)) (node (lf 138001260109995) (lf 7084333443002902364200) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398212635) (lf 1080983764853276748) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130803) (lf 9395634188) (lf 16712130803) (lf 16712130803))) (node (node (lf 778263) (lf 107213658619944) (lf 778263) (lf 778263)) (node (lf 55531042054213) (lf 9150666016837537234984) (lf 55531042054213) (lf 55531042054213)) (node (lf 1827031) (lf 105012755988492) (lf 1827031) (lf 1827031)) (node (lf 1056891) (lf 134148203610148) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1105927) (lf 3178789) (lf 1098992666072973360) (lf 1105927)) (node (lf 128104447402121) (lf 138551552344136) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929465358) (lf 7822284280641524072506) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 108807751488355205353373736) (lf 1826872) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10035244966473235529736) (lf 3162443) (lf 111063828348996) (lf 10035244966473235529736)) (node (lf 8929061901273685835922) (lf 819740898920677404) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605092909203) (lf 117653516157000) (lf 133605092909203) (lf 133605092909203)) (node (lf 17248952553) (lf 747672308692598792) (lf 17248952553) (lf 17248952553))) (node (node (lf 3959660571) (lf 3449251) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187741) (lf 7084387486198430908456) (lf 106115557187741) (lf 106115557187741)) (node (lf 9224371956933029675162) (lf 9298122896727891165262) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710125199416) (lf 107761535320076) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 4362346525) (lf 954870335063883822) (lf 4362346525) (lf 4362346525)) (node (lf 43435608825863) (lf 7896071250339426730030) (lf 43435608825863) (lf 43435608825863)) (node (lf 876645) (lf 81370236092436) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 14764703780) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1122313) (lf 3244331) (lf 936852081955274808) (lf 1122313)) (node (lf 12550758539) (lf 963883583041880142) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092016033906830) (lf 8043735281518988918842) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7181262891) (lf 936856487451033668) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161191059) (lf 3244369) (lf 127556637229126) (lf 14161191059)) (node (lf 65424767508503) (lf 85767007830044) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327672045589) (lf 1117009263874179144) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315699) (lf 9127264264) (lf 16846315699) (lf 16846315699))) (node (node (lf 51129237020685) (lf 3506559) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 9298023796645367906344) (lf 532543) (lf 532543)) (node (lf 53332555767837) (lf 9150566962934502342742) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599027) (lf 882786895388868628) (lf 16980599027) (lf 16980599027))) (node (node (lf 1400995) (lf 954870335600754742) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 1008901980485681198) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892547) (lf 111057050353700) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 8560181054193896308774) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 107756703383600) (lf 1335429)) (node (lf 6715398561535624495238) (lf 105558217089088) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233316286277107722) (lf 7822257256844736544822) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443547845) (lf 1098983323848310826) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3391803) (lf 1044949469739221048) (lf 1155085)) (node (lf 1071961176664260750) (lf 1008926176385433690) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583965257) (lf 981890277923455040) (lf 7583965257) (lf 7583965257)) (node (lf 7584211047) (lf 945870277333106768) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220741) (lf 3318163) (lf 127558113624156) (lf 1220741)) (node (lf 1405189058262908968) (lf 8265096193911231774748) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 12618104422856248573974) (lf 963886874261880908) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104933028053) (lf 747674507178983436) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8117414157133615939732) (lf 981874339434151964) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 565315) (lf 8855392010868080934952) (lf 565315) (lf 565315)) (node (lf 1135030266232520916) (lf 882810539452432392) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980598973) (lf 134150351650836) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 2483134469) (lf 3326229) (lf 1044942872669356080) (lf 2483134469)) (node (lf 31339370061861) (lf 1135014321366990912) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132727140421) (lf 1135007169977614390) (lf 51132727140421) (lf 51132727140421)) (node (lf 15503777959) (lf 891817741525762098) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222791) (lf 3260741) (lf 8560226102284798001212) (lf 11745222791)) (node (lf 63225878470707) (lf 7895963154052764991516) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020456222141603906) (lf 8855401031261475225664) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974385) (lf 1099005865245966440) (lf 1974385) (lf 1974385))) (node (node (lf 12282159239) (lf 3375473) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 7822203205952626606120) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357895706) (lf 1135030259721961548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880279) (lf 846753699786588172) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319055) (lf 1134999476013858856) (lf 1319055) (lf 1319055)) (node (lf 97926090784102505085681668) (lf 819750794525327406) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944728738600452128) (lf 765688908842614796) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1007735) (lf 458788) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4764917767) (lf 3309861) (lf 15570108464) (lf 4764917767)) (node (lf 127554691580040) (lf 116561319460940) (lf 127554691580040) (lf 127554691580040)) (node (lf 131405666967755) (lf 102259682246714) (lf 131405666967755) (lf 131405666967755)) (node (lf 136905372803301) (lf 882810542942093372) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10035389090458612383752) (lf 3293515) (lf 8560226106682844512324) (lf 10035389090458612383752)) (node (lf 16443220117) (lf 837755297430192156) (lf 16443220117) (lf 16443220117)) (node (lf 8929188018558074372242) (lf 136347495530568) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011731804368) (lf 93467615510536) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10537361555) (lf 3219847) (lf 10537361555) (lf 10537361555)) (node (lf 12685107357) (lf 8855274917277769089064) (lf 12685107357) (lf 12685107357)) (node (lf 53332555817045) (lf 9150593980134220103758) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315284712) (lf 7674755338759085572108) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6510092321) (lf 1080959579020197934) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768226848834) (lf 9298023799943902789678) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942187) (lf 891817739512496148) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 846767993437683750) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11342520453) (lf 3457327) (lf 1044938474622779448) (lf 11342520453)) (node (lf 12684976269) (lf 1080977171206242382) (lf 12684976269) (lf 12684976269)) (node (lf 62127843434573) (lf 8265105217603160948794) (lf 62127843434573) (lf 62127843434573)) (node (lf 1925291) (lf 13154902084) (lf 1925291) (lf 1925291))) (node (node (lf 14161240211) (lf 3277139) (lf 8117504252211544850506) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 981870486714122268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330785941) (lf 1008926169741606984) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867123) (lf 103363220307976) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 85837127537679366701088780) (lf 756694358065217564) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581247) (lf 1008898681950765096) (lf 1581247) (lf 1581247)) (node (lf 68725718556749) (lf 9150666042126304673878) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846315739) (lf 97866467393556) (lf 16846315739) (lf 16846315739))) (node (node (lf 10773348921001831055364) (lf 1135007172595253302) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729796874311) (lf 7822347324439237607470) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925283) (lf 778276) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 115459861659686) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 458800) (lf 1335431)) (node (lf 8486322024707295297670) (lf 954870336271843392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509461643) (lf 8265006136212335362102) (lf 129206509461643) (lf 129206509461643)) (node (lf 7047274567) (lf 108858027065392) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797112474035109892) (lf 3277117) (lf 15570108472) (lf 9887797112474035109892)) (node (lf 3288719401) (lf 1117015863829921888) (lf 3288719401) (lf 3288719401)) (node (lf 15034097870) (lf 1135012667535753280) (lf 15034097870) (lf 15034097870)) (node (lf 7449927759) (lf 14094426194) (lf 7449927759) (lf 7449927759))) (node (node (lf 117108525670533) (lf 3473761) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064487963) (lf 8043744272225569259548) (lf 33539064487963) (lf 33539064487963)) (node (lf 1108007568553951430) (lf 1117009263874179148) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549861) (lf 8117315066942334484492) (lf 16980549861) (lf 16980549861))) (node (node (lf 270363) (lf 1134996726765027356) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 9298122875837170237480) (lf 1614019) (lf 1614019)) (node (lf 1135030266232471708) (lf 945830694914506760) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249050845) (lf 11408850980) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 990900775847247920) (lf 4630814725)) (node (lf 57728185999397) (lf 117660831105096) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249052440094493458500) (lf 9150539923744552026166) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 66528037642313) (lf 107764957872184) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288457229) (lf 3211591) (lf 127555966140476) (lf 3288457229)) (node (lf 11289920815357025861650) (lf 9150341751067296202780) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102158438020456222074355730) (lf 8855446067257749012544) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132323209264) (lf 76974940848136) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10805747849) (lf 3506545) (lf 10805747849) (lf 10805747849)) (node (lf 35738222026781) (lf 9297942731852075089960) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003542139083) (lf 7896161339924160348238) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577650871) (lf 9395699724) (lf 16577650871) (lf 16577650871))) (node (node (lf 1564827) (lf 878307492130979886) (lf 1564827) (lf 1564827)) (node (lf 125358554259650) (lf 7084387489496965791790) (lf 125358554259650) (lf 125358554259650)) (node (lf 141302345474257) (lf 891817738975625228) (lf 141302345474257) (lf 141302345474257)) (node (lf 974943) (lf 13153894436) (lf 974943) (lf 974943)))) (node (node (node (lf 11208302727) (lf 3260711) (lf 107764085456946) (lf 11208302727)) (node (lf 32438747488267) (lf 119859854393420) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532717255) (lf 1116994970222919738) (lf 131405532717255) (lf 131405532717255)) (node (lf 1117024664621465828) (lf 936852082962071612) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5570207763) (lf 3457357) (lf 127556503011396) (lf 5570207763)) (node (lf 16376021140) (lf 864776895194464284) (lf 16376021140) (lf 16376021140)) (node (lf 51132995625029) (lf 981897974504865864) (lf 51132995625029) (lf 51132995625029)) (node (lf 7718199347) (lf 936823494652854280) (lf 7718199347) (lf 7718199347))) (node (node (lf 12550627475) (lf 3473789) (lf 12550627475) (lf 12550627475)) (node (lf 16980123837) (lf 864783492532666408) (lf 16980123837) (lf 16980123837)) (node (lf 51133398294605) (lf 8855419056655101018196) (lf 51133398294605) (lf 51133398294605)) (node (lf 140754200461544) (lf 114358605185036) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1581217) (lf 1135014320159031342) (lf 1581217) (lf 1581217)) (node (lf 98531217821735768159698950) (lf 963865983540854830) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106994141370981130044981282) (lf 9932890132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 846767993437749286) (lf 2105473) (lf 2105473)))) (node (node (node (lf 5033271307) (lf 3195187) (lf 936856480001851448) (lf 5033271307)) (node (lf 12617859212) (lf 981901280086278228) (lf 12617859212) (lf 12617859212)) (node (lf 5436465225) (lf 105558217130048) (lf 5436465225) (lf 5436465225)) (node (lf 16846250155) (lf 1044942872669577284) (lf 16846250155) (lf 16846250155))) (node (node (lf 46731190509587) (lf 3408215) (lf 127556905664586) (lf 46731190509587)) (node (lf 135801968418983) (lf 1134992876326420508) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 1080987063388209224) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724936103172250681444) (lf 111059801817096) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 85837127663781805736230924) (lf 864780749122306076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581121) (lf 927833887450169384) (lf 1581121) (lf 1581121)) (node (lf 105180088500219139439820828) (lf 9298167939321234718810) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16846119099) (lf 103364025614356) (lf 16846119099) (lf 16846119099))) (node (node (lf 30239724216359) (lf 107214866546746) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 8265096203806836424750) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 945847187588923430) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 936842186350526506) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 114360618450986) (lf 155653)) (node (lf 100617059377319) (lf 1008908582051905594) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 8855401021365870575662) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 882798991828877354) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3408183) (lf 936857579513495608) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 1135023667417153620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418185) (lf 1008911876090298432) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980517093) (lf 13288333382) (lf 16980517093) (lf 16980517093))) (node (node (lf 14295408787) (lf 3359067) (lf 120960238452816) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 1008892084881031196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990909030104334484) (lf 1135043453861691464) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104933028083) (lf 134149546344456) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 121506840682645) (lf 89620667269148) (lf 121506840682645) (lf 121506840682645)) (node (lf 96718788228421268288176160) (lf 1080956277062467624) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 139103053766869) (lf 1564767) (lf 139103053766869) (lf 139103053766869)) (node (lf 14020102025499227619388) (lf 108861583835156) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1335443) (lf 3440913) (lf 12616958000) (lf 1335443)) (node (lf 57727112241189) (lf 1008911880586788928) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 1080963973643829302) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577798375) (lf 115455096930352) (lf 16577798375) (lf 16577798375))) (node (node (lf 122891) (lf 3473729) (lf 107764756545596) (lf 122891)) (node (lf 4362477609) (lf 6420223628153316507676) (lf 4362477609) (lf 4362477609)) (node (lf 1728595) (lf 8043735284817523802176) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 1098993770618060882) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838921751) (lf 3309923) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 9150666010240467468316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 1117010363385823308) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 909804095509233676) (lf 8121147479) (lf 8121147479))) (node (node (lf 221199) (lf 107213658587176) (lf 221199) (lf 221199)) (node (lf 46734412161093) (lf 8855446054063609479208) (lf 46734412161093) (lf 46734412161093)) (node (lf 778319) (lf 1098983321566609416) (lf 778319) (lf 778319)) (node (lf 139104664395965) (lf 393252) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13221601413) (lf 3473695) (lf 13959299120) (lf 13221601413)) (node (lf 57728185999369) (lf 131954482479176) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523139655) (lf 9150593966940080570422) (lf 44535523139655) (lf 44535523139655)) (node (lf 108807751488355205487820840) (lf 516152) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5435924489) (lf 3424585) (lf 8117459212916736180292) (lf 5435924489)) (node (lf 16308986035) (lf 7822203199355556839452) (lf 16308986035) (lf 16308986035)) (node (lf 120410819158163) (lf 9298276011418640646208) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194345) (lf 74770549080072) (lf 16175194345) (lf 16175194345))) (node (node (lf 10738647176) (lf 3375481) (lf 10738647176) (lf 10738647176)) (node (lf 1423205656064114716) (lf 8264961092519480180776) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 138003407790235) (lf 8043744299713359953998) (lf 138003407790235) (lf 138003407790235)) (node (lf 13872528070710259515448) (lf 7305793435686459179020) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8191210140627507527822) (lf 927848737299611694) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 864786790799114286) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005126304) (lf 9396019212) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105591) (lf 990906273405468708) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355901063) (lf 3457321) (lf 882808885621522488) (lf 13355901063)) (node (lf 12550791339) (lf 138549404860492) (lf 12550791339) (lf 12550791339)) (node (lf 8191291231262545068174) (lf 1116994970222952506) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1117024664621449384) (lf 891820491177246788) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10134659219) (lf 3457359) (lf 115462009143366) (lf 10134659219)) (node (lf 31339772796951) (lf 8855301932278463594524) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327135158293) (lf 981901273039798344) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 882780298319167496) (lf 16577880275) (lf 16577880275))) (node (node (lf 8043618171440365453450) (lf 3408255) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2072765) (lf 8265006128515753967656) (lf 2072765) (lf 2072765)) (node (lf 68725718605853) (lf 9298239993616737894484) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 134149814779916) (lf 8389615675) (lf 8389615675))) (node (node (lf 352291) (lf 100060390514742) (lf 352291) (lf 352291)) (node (lf 963883583311200390) (lf 1135002771931070510) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876131) (lf 107764957872164) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 7453367402570055188518) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 936846584397054000) (lf 1106053)) (node (lf 127005875314855) (lf 107215269199936) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829979607051) (lf 9298239972726016966702) (lf 58829979607051) (lf 58829979607051)) (node (lf 15638241477) (lf 12819185706) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624369291) (lf 3277113) (lf 13556596792) (lf 13624369291)) (node (lf 131403384971431) (lf 1080981569252753494) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965261) (lf 927847081589702720) (lf 7583965261) (lf 7583965261)) (node (lf 138554573144292) (lf 945866978798223434) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 10537312389) (lf 3539291) (lf 120960372670546) (lf 10537312389)) (node (lf 66524816023593) (lf 7896134290838605381660) (lf 66524816023593) (lf 66524816023593)) (node (lf 1098999269653250196) (lf 1008919572671742028) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980549875) (lf 76969035464716) (lf 16980549875) (lf 16980549875))) (node (node (lf 121508719730829) (lf 927848736091652124) (lf 121508719730829) (lf 121508719730829)) (node (lf 1153027620231151776) (lf 8855364989270316662824) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123709890928797) (lf 860280996443275272) (lf 123709890928797) (lf 123709890928797)) (node (lf 14020102025498824769596) (lf 115458653700116) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 2483101701) (lf 3178773) (lf 936856480001851440) (lf 2483101701)) (node (lf 31338833174537) (lf 1116998271643877440) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458688581) (lf 1008906378532192310) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911015) (lf 127550328922160) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301985295) (lf 3178821) (lf 111063291478076) (lf 5301985295)) (node (lf 11216124835161333678120) (lf 756690504137375772) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 63228026200147) (lf 9298113881832055013440) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040911023) (lf 15570108511) (lf 16040911023) (lf 16040911023))) (node (node (lf 1761431) (lf 3309929) (lf 1761431) (lf 1761431)) (node (lf 138001260044443) (lf 783718698971414568) (lf 138001260044443) (lf 138001260044443)) (node (lf 50033349713947) (lf 1135026961187029068) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130791) (lf 990868890009862156) (lf 16712130791) (lf 16712130791))) (node (node (lf 86441664369572614215221262) (lf 954870334661230632) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 46734143692805) (lf 9298239969427482083368) (lf 46734143692805) (lf 46734143692805)) (node (lf 1827023) (lf 76972189581324) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 11945787428) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 14093533232) (lf 2617319431)) (node (lf 11342758024) (lf 113260637044812) (lf 11342758024) (lf 11342758024)) (node (lf 100949364644900102929432590) (lf 8265006138411358617658) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905372803303) (lf 120959097602104) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10035389081661311385608) (lf 3195211) (lf 8117477227315245695044) (lf 10035389081661311385608)) (node (lf 12685041813) (lf 819740899189112860) (lf 12685041813) (lf 12685041813)) (node (lf 133605361344659) (lf 119852807848008) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175145169) (lf 7231871349203642138632) (lf 16175145169) (lf 16175145169))) (node (node (lf 6107144219) (lf 3473785) (lf 6107144219) (lf 6107144219)) (node (lf 1548475) (lf 837761894499958824) (lf 1548475) (lf 1548475)) (node (lf 9224371956933029609626) (lf 8265123242996786741326) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554793) (lf 8117450174931155845132) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6509830173) (lf 981880387217866798) (lf 6509830173) (lf 6509830173)) (node (lf 56630687899719) (lf 8265006131814288850990) (lf 56630687899719) (lf 56630687899719)) (node (lf 942181) (lf 860280997248581652) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 15570108452) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4899282953) (lf 3260715) (lf 945859281344233528) (lf 4899282953)) (node (lf 15772115115) (lf 981897979403911246) (lf 15772115115) (lf 15772115115)) (node (lf 1712209) (lf 8855392020763685584954) (lf 1712209) (lf 1712209)) (node (lf 1958123) (lf 936856481008582724) (lf 1958123) (lf 1958123))) (node (node (lf 12013723795) (lf 3162451) (lf 134153707094086) (lf 12013723795)) (node (lf 30239992635415) (lf 927827290380369948) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 981902372551442504) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 990866690986672136) (lf 16309182643) (lf 16309182643))) (node (node (lf 51131384569877) (lf 3539327) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 92364077596712) (lf 516155) (lf 516155)) (node (lf 68725987057741) (lf 9298140915524447191126) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599019) (lf 9932505108) (lf 16980599019) (lf 16980599019))) (node (node (lf 1466531) (lf 963877534855512118) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 1080959575597350958) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892515) (lf 114355585286180) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 7674755353052736733222) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 108856349229104) (lf 1597573)) (node (lf 8486322024707362447522) (lf 107215269232704) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233317385788735498) (lf 864791188845625398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892455) (lf 12818251824) (lf 1892455) (lf 1892455))) (node (node (lf 5167489035) (lf 3440955) (lf 1098992666072973368) (lf 5167489035)) (node (lf 1071961176664227982) (lf 1080983768276009050) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7584096337) (lf 1008911876090331200) (lf 7584096337) (lf 7584096337)) (node (lf 7584211023) (lf 13960208464) (lf 7584211023) (lf 7584211023))) (node (node (lf 14295408773) (lf 3375457) (lf 134155183489116) (lf 14295408773)) (node (lf 1405189058732695592) (lf 8855392004271011168284) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 135804116164807) (lf 981901273039798348) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980582645) (lf 747674507715854348) (lf 16980582645) (lf 16980582645))) (node (node (lf 8117414157133615939724) (lf 1008895937198424092) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 9150539916047970631720) (lf 581699) (lf 581699)) (node (lf 1008927827197329564) (lf 891817738707189768) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139105067049149) (lf 91263223513124) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 1098986069003108400) (lf 4630618117)) (node (lf 26940786647049) (lf 10939367496) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 7896134305132256542774) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 936853737799548978) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892706439) (lf 3293509) (lf 9002947960054632546364) (lf 13892706439)) (node (lf 11289668611578869858322) (lf 8043537106642709839900) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102157552558725185994768402) (lf 8265123235300205346880) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856913489) (lf 630578718380752904) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429642887) (lf 3441009) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150619963546) (lf 8264925063722461151272) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439179) (lf 1117024657037197388) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880247) (lf 882782497342423052) (lf 16577880247) (lf 16577880247))) (node (node (lf 1564833) (lf 1135014319756378152) (lf 1564833) (lf 1564833)) (node (lf 97926681079912863791333380) (lf 819750794793762862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12987084341976450695200) (lf 860285394758287372) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007727) (lf 127550328602660) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 16375513136) (lf 4765048839)) (node (lf 127554691580040) (lf 117658683621452) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912858300559) (lf 927843783054786618) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506789388457) (lf 882808887433527356) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10035389090458612367368) (lf 3342667) (lf 115461874925636) (lf 10035389090458612367368)) (node (lf 12617924756) (lf 837755297698627612) (lf 12617924756) (lf 12617924756)) (node (lf 8929206032956583854226) (lf 138546787221576) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1990771) (lf 74770549178376) (lf 1990771) (lf 1990771))) (node (node (lf 10537361547) (lf 3375485) (lf 10537361547) (lf 10537361547)) (node (lf 16980091067) (lf 9150422822457658785832) (lf 16980091067) (lf 16980091067)) (node (lf 53332555817037) (lf 8265105231896812109908) (lf 53332555817037) (lf 53332555817037)) (node (lf 140754200477940) (lf 111060070252556) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1319069) (lf 1080971124630487086) (lf 1319069) (lf 1319069)) (node (lf 98530627489893313900199942) (lf 95662612480046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876579) (lf 909808494965243924) (lf 876579) (lf 876579)) (node (lf 1958111) (lf 882796790993518630) (lf 1958111) (lf 1958111)))) (node (node (node (lf 92368171745412) (lf 3522863) (lf 1098981670956531768) (lf 92368171745412)) (node (lf 1548459) (lf 1135020366734786638) (lf 1548459) (lf 1548459)) (node (lf 5436465229) (lf 8265123232001670463546) (lf 5436465229) (lf 5436465229)) (node (lf 16040943819) (lf 13154115652) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161436819) (lf 3293523) (lf 115462277578826) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 1008892084880998428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 1080983764853276744) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329415253) (lf 107761266884616) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 85837127663781805736280084) (lf 783715955829489692) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 1080956277062434856) (lf 1564859) (lf 1564859)) (node (lf 51132995575837) (lf 9298239994716249522262) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846315707) (lf 936830091722686484) (lf 16846315707) (lf 16846315707))) (node (node (lf 10773348921001831055364) (lf 864793393975787578) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535120453641) (lf 8043708253324154880046) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990851) (lf 120952655151140) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 120957419880486) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 120952453529648) (lf 1597575)) (node (lf 1384489) (lf 963875884313002048) (lf 1384489) (lf 1384489)) (node (lf 1053962173398212802) (lf 8855301946572114755638) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7047274535) (lf 111057050353712) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537246859) (lf 3350935) (lf 16375513144) (lf 10537246859)) (node (lf 62125695688745) (lf 1135030262339436640) (lf 62125695688745) (lf 62125695688745)) (node (lf 16107839694) (lf 7822347334334842257472) (lf 16107839694) (lf 16107839694)) (node (lf 7449731119) (lf 14093639762) (lf 7449731119) (lf 7449731119))) (node (node (lf 14295474325) (lf 3490145) (lf 14295474325) (lf 14295474325)) (node (lf 32439015923739) (lf 8265105201110486532124) (lf 32439015923739) (lf 32439015923739)) (node (lf 999917328870719638) (lf 1135023662652096588) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549845) (lf 76969572433932) (lf 16980549845) (lf 16980549845))) (node (node (lf 270359) (lf 783718705078321192) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 8265123222106065813544) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 12818907144) (lf 1826911) (lf 1826911)) (node (lf 17249050813) (lf 3758489636) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 9463472261) (lf 3522845) (lf 936859778536783920) (lf 9463472261)) (node (lf 57727112224777) (lf 119859854393416) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344237589254090412032012) (lf 9298113876334496874550) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642281) (lf 107758515421240) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435940877) (lf 3227975) (lf 134153036005436) (lf 5435940877)) (node (lf 12550856883) (lf 9297915703657241051164) (lf 12550856883) (lf 12550856883)) (node (lf 120410953392339) (lf 9150593972437638709312) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577312605488242360368) (lf 8117197971152999383048) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 87970997764232) (lf 3539313) (lf 87970997764232) (lf 87970997764232)) (node (lf 68723839311931) (lf 6863008542915004121128) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733373595) (lf 8043735292514105196622) (lf 121510733373595) (lf 121510733373595)) (node (lf 2039929) (lf 1044912086343680012) (lf 2039929) (lf 2039929))) (node (node (lf 1826971) (lf 95668450951214) (lf 1826971) (lf 1826971)) (node (lf 116561454579844) (lf 837765193034842158) (lf 116561454579844) (lf 116561454579844)) (node (lf 123709890896033) (lf 891789698409218060) (lf 123709890896033) (lf 123709890896033)) (node (lf 909407) (lf 13288128548) (lf 909407) (lf 909407)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 108863597101106) (lf 13355786375)) (node (lf 10994520702000933650442) (lf 123156241842252) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 113813078204559) (lf 1135009369000837178) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150666052579048063144) (lf 12819333180) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5570224147) (lf 3539277) (lf 134153572876356) (lf 5570224147)) (node (lf 134153036513428) (lf 864776895462899740) (lf 134153036513428) (lf 134153036513428)) (node (lf 64327672045651) (lf 1008919572671742024) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577896691) (lf 9127198728) (lf 16577896691) (lf 16577896691))) (node (node (lf 14698111123) (lf 3506557) (lf 14698111123) (lf 14698111123)) (node (lf 12953559197) (lf 7600923341861002149928) (lf 12953559197) (lf 12953559197)) (node (lf 68725718605909) (lf 8855446078252865290324) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056315) (lf 8117504218126684389388) (lf 2056315) (lf 2056315))) (node (node (lf 1843361) (lf 837769597188259894) (lf 1843361) (lf 1843361)) (node (lf 127008023109831) (lf 981880382318772270) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 990873288258060308) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 11140530214) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 5033517067) (lf 3227955) (lf 13153894456) (lf 5033517067)) (node (lf 1433647) (lf 1008922875703066708) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 927847081589669952) (lf 62128917192783) (lf 62128917192783)) (node (lf 15772246187) (lf 1098986074036666436) (lf 15772246187) (lf 15772246187))) (node (node (lf 1243039678052057092) (lf 3424599) (lf 134153975529546) (lf 1243039678052057092)) (node (lf 855784546461073558) (lf 927827290380402716) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510330671253) (lf 1117015860944044104) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936103172250681428) (lf 114358336749576) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 86322065875085) (lf 878307490923020316) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222010417) (lf 954855485617045544) (lf 35738222010417) (lf 35738222010417)) (node (lf 105181121531399715726983196) (lf 9150666044325327929434) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 9298289549712696230074) (lf 7305793440084505690132) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 56628540203047) (lf 102265520750650) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 8855392014166615818286) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 12819152934) (lf 7852597349) (lf 7852597349)) (node (lf 17249018049) (lf 11408965674) (lf 17249018049) (lf 17249018049)))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 115460130095146) (lf 155655)) (node (lf 96218610196615) (lf 1080966176089964602) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033081294923) (lf 8265123225404600696878) (lf 50033081294923) (lf 50033081294923)) (node (lf 6778560549) (lf 891817740988891178) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3424567) (lf 13288128568) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 981902379597906006) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436448841) (lf 1080969471201968192) (lf 5436448841) (lf 5436448841)) (node (lf 1974501) (lf 990900782491205702) (lf 1974501) (lf 1974501))) (node (node (lf 10537312403) (lf 3391835) (lf 127557308317776) (lf 10537312403)) (node (lf 35737953558569) (lf 1080949679992700956) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269653364884) (lf 954876376337989708) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641320661) (lf 7674512144379207122956) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 121506840682637) (lf 85767007789084) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268019740704) (lf 1116985074618302504) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 121510733455517) (lf 120959097626716) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658288700) (lf 111060607123476) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 990895278289027120) (lf 7158066364012550996100)) (node (lf 31339370061863) (lf 1008913531800387648) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535388921925) (lf 1116992771199664182) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257863) (lf 1564720) (lf 15638257863) (lf 15638257863))) (node (node (lf 122887) (lf 3506497) (lf 8117450201319434911804) (lf 122887)) (node (lf 62126769446953) (lf 6715371533333206204444) (lf 62126769446953) (lf 62126769446953)) (node (lf 50033618231379) (lf 8265096213702441074752) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943823) (lf 14765514844) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237139) (lf 3342691) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550600218) (lf 9298275991627431346204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398278219) (lf 1135024762163740748) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147447) (lf 936825693676109836) (lf 8121147447) (lf 8121147447))) (node (node (lf 778267) (lf 92369916100648) (lf 778267) (lf 778267)) (node (lf 55530505183301) (lf 9150593959243499175976) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843423) (lf 860268902083624972) (lf 1843423) (lf 1843423)) (node (lf 16980353213) (lf 120952453464100) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 13221666949) (lf 3490079) (lf 990906273405468720) (lf 13221666949)) (node (lf 89464347826477860678582280) (lf 136350381572168) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 61028197556295) (lf 864793387868880954) (lf 61028197556295) (lf 61028197556295)) (node (lf 108807456308923179341512744) (lf 1564728) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5436219405) (lf 3457353) (lf 7674755369545411149892) (lf 5436219405)) (node (lf 16308920467) (lf 8855220867485170778140) (lf 16308920467) (lf 16308920467)) (node (lf 133605361377491) (lf 113254932774984) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194321) (lf 9127100424) (lf 16175194321) (lf 16175194321))) (node (node (lf 10738630792) (lf 3408249) (lf 10738630792) (lf 10738630792)) (node (lf 12953559227) (lf 8855256902879259574312) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956933029675210) (lf 8855401038958056620110) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872496543863466164280) (lf 7453367388276404027404) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1318945) (lf 954858789453594670) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 864786791067549742) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153045214564843680) (lf 1044940126306500620) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105583) (lf 1044949469739221028) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13356032135) (lf 3162411) (lf 891816085010481208) (lf 13356032135)) (node (lf 11745452171) (lf 138551552344140) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125297806) (lf 1135009369000869946) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449960523) (lf 909834889686761540) (lf 7449960523) (lf 7449960523))) (node (node (lf 10403094675) (lf 3490127) (lf 8117513257211776352326) (lf 10403094675)) (node (lf 65424767508531) (lf 9150449837458353291292) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327672045637) (lf 1008922871206674504) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880243) (lf 891787497708126216) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286173) (lf 3441023) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 8855301938875533361192) (lf 16980091037) (lf 16980091037)) (node (lf 53332555767885) (lf 9298276022413756923988) (lf 53332555767885) (lf 53332555767885)) (node (lf 8255332443) (lf 81367081975828) (lf 8255332443) (lf 8255332443))) (node (node (lf 417827) (lf 100066497495094) (lf 417827) (lf 417827)) (node (lf 1035941177349128326) (lf 927837185985052718) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925351) (lf 107758515421220) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 7674728331454972461094) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 11945787440) (lf 1138821)) (node (lf 100617059360903) (lf 105558217064483) (lf 100617059360903) (lf 100617059360903)) (node (lf 99739700883462732043010058) (lf 837769591081353270) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007269) (lf 11409285162) (lf 2007269) (lf 2007269))) (node (node (lf 13624500363) (lf 3326265) (lf 945870276460675128) (lf 13624500363)) (node (lf 855780147877691534) (lf 1135024766928781398) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192777) (lf 954868679756578880) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 13557555274) (lf 1957999) (lf 1957999))) (node (node (lf 1286293) (lf 3178845) (lf 127557442535506) (lf 1286293)) (node (lf 1405158271937331240) (lf 8265069172313467502620) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1761367) (lf 1080977167783411788) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 846753699786424332) (lf 16443662549) (lf 16443662549))) (node (node (lf 6936696433977169445004) (lf 954870333855924252) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 140750441922720) (lf 9150512894450206359592) (lf 140750441922720) (lf 140750441922720)) (node (lf 139103322218653) (lf 860285394489851912) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599029) (lf 120956211920916) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 13153894448) (lf 4630585349)) (node (lf 57728185999399) (lf 1116999922857476160) (lf 57728185999399) (lf 57728185999399)) (node (lf 42336231399437) (lf 1080963973643862070) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781959) (lf 134153237332016) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222795) (lf 3195205) (lf 114361826410556) (lf 11745222795)) (node (lf 1466419) (lf 756690504405811228) (lf 1466419) (lf 1466419)) (node (lf 50033483997203) (lf 8043744292016778559552) (lf 50033483997203) (lf 50033483997203)) (node (lf 16040714415) (lf 16376127604) (lf 16040714415) (lf 16040714415))) (node (node (lf 12282159251) (lf 3342697) (lf 12282159251) (lf 12282159251)) (node (lf 7010609527555859234970) (lf 783718699239850024) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104576584825608357357961290) (lf 1080987063388209228) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130775) (lf 1044912086343614476) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319067) (lf 1080956280485314600) (lf 1319067) (lf 1319067)) (node (lf 55531042086981) (lf 9298275998224501112872) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 747674510333100044) (lf 1843297) (lf 1843297)) (node (lf 1056879) (lf 103358120001572) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 1044950569250865200) (lf 4764803079)) (node (lf 15570641062) (lf 113262784528460) (lf 15570641062) (lf 15570641062)) (node (lf 100949364644899552838074382) (lf 8855301948771138011194) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132506789404841) (lf 127556167467064) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10035389090457404407816) (lf 3244363) (lf 114362363281476) (lf 10035389090457404407816)) (node (lf 16443220147) (lf 7822239228152575868956) (lf 16443220147) (lf 16443220147)) (node (lf 8929206034056162730178) (lf 123151745384520) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17248952529) (lf 91268592222216) (lf 17248952529) (lf 17248952529))) (node (node (lf 6107127827) (lf 3539321) (lf 6107127827) (lf 6107127827)) (node (lf 12685107357) (lf 837761894768394280) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956382669815962) (lf 9150566958536455831630) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283625) (lf 7453376395475658784780) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 532513) (lf 1008901984982138926) (lf 532513) (lf 532513)) (node (lf 47833655336967) (lf 8855301942174068244526) (lf 47833655336967) (lf 47833655336967)) (node (lf 876647) (lf 105013292957716) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 16375513124) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9740205152082650513412) (lf 3309867) (lf 12616958008) (lf 9740205152082650513412)) (node (lf 102816082649227) (lf 981897981551394894) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523156041) (lf 9150539925943575281722) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056427) (lf 945863680263340100) (lf 2056427) (lf 2056427))) (node (node (lf 14161207443) (lf 3195219) (lf 7748569370736682729546) (lf 14161207443)) (node (lf 65424633258023) (lf 954848888547246108) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330785989) (lf 1008923970718318664) (lf 121510330785989) (lf 121510330785989)) (node (lf 9224480056519836713138) (lf 1044909887320424456) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 51131384569869) (lf 107215269134371) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 927833887450136616) (lf 516151) (lf 516151)) (node (lf 53332555702301) (lf 9150593984532266614870) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980599003) (lf 990873288056373268) (lf 16980599003) (lf 16980599003))) (node (node (lf 1315073083908046852) (lf 1008906383028650038) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 57729259987013) (lf 1116988373153185838) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 115455096930340) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 111061815083046) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 111055640920112) (lf 1138823)) (node (lf 8486285992611741450374) (lf 927847087293972544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314800843) (lf 864791189114060854) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449944167) (lf 107764957872176) (lf 7449944167) (lf 7449944167))) (node (node (lf 5167489029) (lf 3506491) (lf 14093533240) (lf 5167489029)) (node (lf 8781505959233624260750) (lf 1135026963804553306) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901350691461298487368) (lf 1080969471202000960) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584210991) (lf 13959422032) (lf 7584210991) (lf 7584210991))) (node (node (lf 1745045) (lf 3408225) (lf 134155988795496) (lf 1745045)) (node (lf 1531963) (lf 9150539909450900865052) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 1008922871206674508) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 7231871351402665394188) (lf 16712114405) (lf 16712114405))) (node (node (lf 8117414155484147122316) (lf 1008913529384468508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 9298113868637915480104) (lf 614467) (lf 614467)) (node (lf 1135030266232520860) (lf 909832137216704520) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050869) (lf 11140382756) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 2483200005) (lf 3391773) (lf 936857579513495600) (lf 2483200005)) (node (lf 57727649128485) (lf 13086851144) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132727140365) (lf 8265096208204882935862) (lf 51132727140365) (lf 51132727140365)) (node (lf 1908841) (lf 12819251250) (lf 1908841) (lf 1908841))) (node (node (lf 13892968591) (lf 3342661) (lf 115461338054716) (lf 13892968591)) (node (lf 11289920815357227327522) (lf 8264898035527627112476) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102158438002440724053245970) (lf 9150566950839874437184) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129454063665) (lf 6936606350433440595976) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429905047) (lf 3457393) (lf 14429905047) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 8855220874082240544808) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003542139091) (lf 1135039055815114828) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577781975) (lf 909804095509299212) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269911) (lf 837765199141748782) (lf 1269911) (lf 1269911)) (node (lf 97926681115941660810297348) (lf 7822239238048180518958) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106390194929471084095471648) (lf 105012756152332) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007711) (lf 936852081955274788) (lf 1007711) (lf 1007711)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 1044956066809086000) (lf 9597689991)) (node (lf 15570641032) (lf 117660831105100) (lf 15570641032) (lf 15570641032)) (node (lf 131405666967751) (lf 954865381221662778) (lf 131405666967751) (lf 131405666967751)) (node (lf 136904835899561) (lf 891817742196850748) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1204243) (lf 3375437) (lf 8117513256112264724548) (lf 1204243)) (node (lf 16376103090) (lf 8264979100320919928860) (lf 16376103090) (lf 16376103090)) (node (lf 8929206034056095482002) (lf 954876376337989704) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 846751500763267080) (lf 7852679251) (lf 7852679251))) (node (node (lf 12550643867) (lf 3391869) (lf 12550643867) (lf 12550643867)) (node (lf 1581245) (lf 9297996775047603634216) (lf 1581245) (lf 1581245)) (node (lf 68725987057755) (lf 8855401042256591503444) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905708437736) (lf 8117477196528920117260) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12953329821) (lf 1116999921649516590) (lf 12953329821) (lf 12953329821)) (node (lf 98531217785703672605851654) (lf 927837185985019950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942147) (lf 945837291984273428) (lf 942147) (lf 942147)) (node (lf 1958079) (lf 936839987327270950) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1138699) (lf 3244337) (lf 891820483057057848) (lf 1138699)) (node (lf 1400973) (lf 1135020368882270286) (lf 1400973) (lf 1400973)) (node (lf 53331750412361) (lf 9298167921729048674362) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943787) (lf 990899676537126980) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 3342675) (lf 8560235117180634153034) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 1080949679992668188) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 117112149942421) (lf 1117012562409111624) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867109) (lf 7674737322161552801800) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 85837127663781805736280076) (lf 819744752848519196) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 1116985074618269736) (lf 1564855) (lf 1564855)) (node (lf 68725718556701) (lf 8855446081551400173658) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250203) (lf 9932570644) (lf 16846250203) (lf 16846250203))) (node (node (lf 1315106069256880132) (lf 878307492936286266) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729259986953) (lf 7896161322331974303790) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990819) (lf 127556167467044) (lf 1990819) (lf 1990819)) (node (lf 17249050817) (lf 127554489745446) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1204363) (lf 3326221) (lf 127550328602672) (lf 1204363)) (node (lf 26940786663461) (lf 963877535526600768) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982089117834) (lf 100060658991158) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449927751) (lf 114362027737136) (lf 7449927751) (lf 7449927751))) (node (node (lf 10537246853) (lf 3375425) (lf 1044956066809086008) (lf 10537246853)) (node (lf 4362477615) (lf 1117024659922944112) (lf 4362477615) (lf 4362477615)) (node (lf 131956429430990) (lf 7896134310629814681664) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194347) (lf 990907379560972370) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295408773) (lf 3514795) (lf 14295408773) (lf 14295408773)) (node (lf 67623924949035) (lf 8265123215508996046876) (lf 67623924949035) (lf 67623924949035)) (node (lf 1108007568553951382) (lf 981902372551442508) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547861) (lf 846753699786522636) (lf 16443547861) (lf 16443547861))) (node (node (lf 270351) (lf 837761900606865448) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 8855419032465845207080) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 9127583752) (lf 794719) (lf 794719)) (node (lf 141304224522429) (lf 103358119936036) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 10000343173) (lf 3359007) (lf 13556596784) (lf 10000343173)) (node (lf 31339370061833) (lf 123156241842248) (lf 31339370061833) (lf 31339370061833)) (node (lf 12249052440094493458444) (lf 8043744286519220420662) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129453998121) (lf 108864469516344) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3288457225) (lf 3293511) (lf 7453376426261984362564) (lf 3288457225)) (node (lf 12282388627) (lf 7084333436405832597532) (lf 12282388627) (lf 12282388627)) (node (lf 133605092925651) (lf 9298167925027583557696) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132323012656) (lf 81372987424776) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 87970997764232) (lf 3277173) (lf 87970997764232) (lf 87970997764232)) (node (lf 68723570860061) (lf 819747495990444072) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003542139035) (lf 8265096221399022469198) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528440295481) (lf 7674692288364302270476) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1237135) (lf 107214061240366) (lf 1237135) (lf 1237135)) (node (lf 125357547602052) (lf 837765193303277614) (lf 125357547602052) (lf 125357547602052)) (node (lf 1153045214564942032) (lf 909832137485139980) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 909375) (lf 13556596772) (lf 909375) (lf 909375)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 114361155321906) (lf 11208351879)) (node (lf 10994736881380318601250) (lf 123158389325900) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405532717199) (lf 954865381221695546) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080992019110461608) (lf 12617244732) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3422773267) (lf 3359055) (lf 111063962566726) (lf 3422773267)) (node (lf 16376103060) (lf 7822284264148849655836) (lf 16376103060) (lf 16376103060)) (node (lf 51132995624981) (lf 1080977167783411784) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846332147) (lf 990866690986606600) (lf 16846332147) (lf 16846332147))) (node (node (lf 12550627467) (lf 3539325) (lf 12550627467) (lf 12550627467)) (node (lf 16980123837) (lf 7822284270745919422504) (lf 16980123837) (lf 16980123837)) (node (lf 51133398294557) (lf 9150593983432754987092) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615731) (lf 115458116829196) (lf 8389615731) (lf 8389615731))) (node (node (lf 15101075617) (lf 864791194952532022) (lf 15101075617) (lf 15101075617)) (node (lf 118211393151111) (lf 1008901980485648430) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925349) (lf 93464864047140) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 990883183661088806) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9597722763) (lf 3277107) (lf 990899676335603768) (lf 9597722763)) (node (lf 26941189349415) (lf 1008922877850550356) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510223439) (lf 954868679756546112) (lf 6510223439) (lf 6510223439)) (node (lf 16980517099) (lf 909835989198389318) (lf 16980517099) (lf 16980517099))) (node (node (lf 10182981046450943836164) (lf 3473751) (lf 8560280153176907939914) (lf 10182981046450943836164)) (node (lf 1107989974220161190) (lf 954848888547278876) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134705007206549) (lf 1135030259721961544) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724918087124272316500) (lf 8117504215927661133832) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 121506572230805) (lf 89620667236380) (lf 121506572230805) (lf 121506572230805)) (node (lf 35737953509409) (lf 963862685006004264) (lf 35737953509409) (lf 35737953509409)) (node (lf 123709890978005) (lf 9298239996915272777818) (lf 123709890978005) (lf 123709890978005)) (node (lf 2072701) (lf 107762072190996) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120685952419553314) (lf 107214866579514) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729796874249) (lf 9150539919346505515054) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 11140849702) (lf 7047258181) (lf 7047258181)) (node (lf 17248952545) (lf 990885382684344362) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 155659) (lf 3195139) (lf 120957688315946) (lf 155659)) (node (lf 127005338443943) (lf 1135009371618508858) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829174317131) (lf 8855446057362144362542) (lf 58829174317131) (lf 58829174317131)) (node (lf 1908965) (lf 936842187357421610) (lf 1908965) (lf 1908965))) (node (node (lf 13624270987) (lf 3506487) (lf 1044943972181000248) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 1008923975214694486) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192781) (lf 1116998268757803072) (lf 62128917192781) (lf 62128917192781)) (node (lf 2072817) (lf 1098987173548294214) (lf 2072817) (lf 2072817))) (node (node (lf 117108525670547) (lf 3473755) (lf 134154378182736) (lf 117108525670547)) (node (lf 66524816023607) (lf 1116978477548535836) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098995421161226388) (lf 963883575726948428) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114419) (lf 81373255860236) (lf 16712114419) (lf 16712114419))) (node (node (lf 121506572181645) (lf 107212853313564) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115624304800) (lf 1134999473396219944) (lf 106115624304800) (lf 106115624304800)) (node (lf 139103053766813) (lf 860264503768612872) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020102025499227422780) (lf 114359142055956) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1089541) (lf 3490065) (lf 1044938474622779440) (lf 1089541)) (node (lf 26940786663433) (lf 1080969474624847936) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132727140427) (lf 1135007169977581622) (lf 51132727140427) (lf 51132727140427)) (node (lf 15638257831) (lf 778288) (lf 15638257831) (lf 15638257831))) (node (node (lf 385039) (lf 3522881) (lf 108864268189756) (lf 385039)) (node (lf 7583703081) (lf 6862945485923151052828) (lf 7583703081) (lf 7583703081)) (node (lf 63227757764691) (lf 8855392024062220468288) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040943791) (lf 14764728412) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237127) (lf 3178857) (lf 1237127) (lf 1237127)) (node (lf 103916399648939) (lf 6862972514117985091624) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626206978123) (lf 1008926169741606988) (lf 67626206978123) (lf 67626206978123)) (node (lf 7986667575) (lf 945832893065068556) (lf 7986667575) (lf 7986667575))) (node (node (lf 188431) (lf 92364077555752) (lf 188431) (lf 188431)) (node (lf 42336097181701) (lf 9298167911833444024360) (lf 42336097181701) (lf 42336097181701)) (node (lf 1827035) (lf 666609717040283660) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345000124) (lf 127550328537124) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 882786900221427845) (lf 3522847) (lf 1044949469739221040) (lf 882786900221427845)) (node (lf 89464347826477860678565896) (lf 138549404860488) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 100948774286038799349235726) (lf 864793388137316410) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 108807751456828358694338600) (lf 778296) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5436219401) (lf 3490121) (lf 7748542345840383574084) (lf 5436219401)) (node (lf 102816619585683) (lf 7084369465202851627036) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410953375891) (lf 116553870311496) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507192074449) (lf 1044909887320260616) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269787) (lf 3424633) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 9297978760649094119464) (lf 12953559227) (lf 12953559227)) (node (lf 8191345281055680184474) (lf 9150548944137946316878) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710259417144) (lf 7674728317161321299980) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 270365) (lf 954858784151855150) (lf 270365) (lf 270365)) (node (lf 56630151028807) (lf 7822284274044454305838) (lf 56630151028807) (lf 56630151028807)) (node (lf 843877) (lf 1044912086343999500) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 14093533220) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7305658333200028598407) (lf 3195179) (lf 909830483788398648) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 954876383787122766) (lf 15772016811) (lf 15772016811)) (node (lf 8781650092566125265038) (lf 7896134307331279798330) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255266891) (lf 909834883244310596) (lf 8255266891) (lf 8255266891))) (node (node (lf 12013707411) (lf 3211601) (lf 120959567364166) (lf 12013707411)) (node (lf 31339772698647) (lf 9298023790048298139676) (lf 31339772698647) (lf 31339772698647)) (node (lf 51132995510293) (lf 1080980466318344264) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315731) (lf 936823494652919816) (lf 16846315731) (lf 16846315731))) (node (node (lf 33537050976269) (lf 3473791) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 9150449844055423057960) (lf 16980091037) (lf 16980091037)) (node (lf 68725987057749) (lf 8265123247394833252438) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255135803) (lf 9932406804) (lf 8255135803) (lf 8255135803))) (node (node (lf 1368227) (lf 927841589735833654) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 954858784151928878) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990887) (lf 108858027065380) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 107763280150566) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 103358120001584) (lf 1204357)) (node (lf 127005875364007) (lf 105564055633984) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 837769591349788726) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1876165) (lf 990885382885965866) (lf 1876165) (lf 1876165))) (node (node (lf 7453250302387237781643) (lf 3359035) (lf 13959299128) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 1008926174237950042) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223433) (lf 963875879145537600) (lf 6510223433) (lf 6510223433)) (node (lf 7584211051) (lf 13556768842) (lf 7584211051) (lf 7584211051))) (node (node (lf 14295474325) (lf 3342685) (lf 134154512400466) (lf 14295474325)) (node (lf 11511308769138242404392) (lf 8043735265026314502172) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 12618104422856248672278) (lf 1117005965339246668) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028069) (lf 9395535884) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8117288054694580748428) (lf 963877533110681628) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1597507) (lf 8265096200508301541416) (lf 1597507) (lf 1597507)) (node (lf 139103053717661) (lf 105012487716872) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599005) (lf 127553281785876) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1409392645) (lf 3293461) (lf 990899676335603760) (lf 1409392645)) (node (lf 57727112241161) (lf 1135012670153392192) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458688525) (lf 1116992771199696950) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577781927) (lf 105015306289202) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 3227973) (lf 8117504244514963456060) (lf 13892706443)) (node (lf 32439284424723) (lf 7822176177757792567324) (lf 32439284424723) (lf 32439284424723)) (node (lf 63227623530515) (lf 8265105220901695832128) (lf 63227623530515) (lf 63227623530515)) (node (lf 8855513644349823500462) (lf 16375513183) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429642899) (lf 3285391) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 7600842277067709333544) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357961242) (lf 1117015860944044108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130743) (lf 6936777489418304241676) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319063) (lf 1116985077504344104) (lf 1319063) (lf 1319063)) (node (lf 97926681115943860034904130) (lf 7084369475098456277038) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 12987084341976450695248) (lf 860280996711710732) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1056863) (lf 114354578456612) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4764852231) (lf 3260709) (lf 14764703792) (lf 4764852231)) (node (lf 127554691580040) (lf 116559171977292) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912858300615) (lf 9150449853951027707962) (lf 114912858300615) (lf 114912858300615)) (node (lf 136904835915945) (lf 134153237332024) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10035389090458612383756) (lf 3260747) (lf 8117504248913009967172) (lf 10035389090458612383756)) (node (lf 16443138197) (lf 9150404801462079504412) (lf 16443138197) (lf 16443138197)) (node (lf 8043744303020015894674) (lf 131948912148552) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419314385) (lf 8560036922513145774088) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6107389979) (lf 3187075) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 8264979106917989695528) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 9298140911126400680014) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284712) (lf 108861046964236) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 794657) (lf 1008913530592428078) (lf 794657) (lf 794657)) (node (lf 56629748359175) (lf 9150449847353957941294) (lf 56629748359175) (lf 56629748359175)) (node (lf 942183) (lf 81370236190740) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 91263223595046) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11342520455) (lf 3359023) (lf 990895278289027128) (lf 11342520455)) (node (lf 8633913991695749628042) (lf 1008919577168183374) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412365) (lf 8043744288718243676218) (lf 53331750412365) (lf 53331750412365)) (node (lf 1925323) (lf 13153894463) (lf 1925323) (lf 1925323))) (node (node (lf 12013756563) (lf 3227987) (lf 114362765934666) (lf 12013756563)) (node (lf 65424633159703) (lf 963856087936204828) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206611) (lf 1080981565829988424) (lf 134705007206611) (lf 134705007206611)) (node (lf 2007157) (lf 7674692286165279014920) (lf 2007157) (lf 2007157))) (node (node (lf 85835946946058649289785356) (lf 10939367491) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516143) (lf 981877083783888936) (lf 516143) (lf 516143)) (node (lf 68725987057693) (lf 9298167937122211463254) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 1044916484390125588) (lf 16980598971) (lf 16980598971))) (node (node (lf 1315106069458231330) (lf 1080963977066709046) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 40136939708425) (lf 1135002771931103278) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 1564708) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 114360350015526) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 114354578456624) (lf 1204359)) (node (lf 8486322021408760414342) (lf 927848738507571264) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410416439435) (lf 7822284278442500816950) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986815079) (lf 107758515421232) (lf 7986815079) (lf 7986815079))) (node (node (lf 5167620109) (lf 3522875) (lf 14764703800) (lf 5167620109)) (node (lf 35737416622121) (lf 1080987066810892384) (lf 35737416622121) (lf 35737416622121)) (node (lf 132506252353743) (lf 1116998268757835840) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449960527) (lf 14966980688) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537312389) (lf 3440993) (lf 10537312389) (lf 10537312389)) (node (lf 33539064487979) (lf 9298113862040845713436) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804116066455) (lf 1080980466318344268) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114389) (lf 7674593209172499939340) (lf 16712114389) (lf 16712114389))) (node (node (lf 8117414157133615890572) (lf 1080953531236483100) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 680003) (lf 8855401018067335692328) (lf 680003) (lf 680003)) (node (lf 1135028616763703452) (lf 945860934235734024) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224719069) (lf 1044926379994693668) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630683653) (lf 3473693) (lf 13288128560) (lf 4630683653)) (node (lf 31338833158153) (lf 113262784528456) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132458639373) (lf 8855392018564662329398) (lf 51132458639373) (lf 51132458639373)) (node (lf 66527500738633) (lf 11946156082) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 927837190347636870) (lf 3162439) (lf 120958896275516) (lf 927837190347636870)) (node (lf 11289920813158002606098) (lf 8855193845887406506012) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102158438020455122562727954) (lf 9298140903429819285568) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323209296) (lf 7231754255613330292744) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10134659209) (lf 3482023) (lf 10134659209) (lf 10134659209)) (node (lf 1548349) (lf 9150368779262130241576) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 1135043453861691468) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781943) (lf 936825693676175372) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269903) (lf 864786796906020910) (lf 1269903) (lf 1269903)) (node (lf 97926681115943859833552900) (lf 8855256906177794457646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12987084341976450596896) (lf 882810539720867852) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 974959) (lf 12616957988) (lf 974959) (lf 974959)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 11945836594) (lf 10134560903)) (node (lf 1400875) (lf 119857706909772) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 1080966172667084858) (lf 131405666967695) (lf 131405666967695)) (node (lf 136905372803241) (lf 909830485197799484) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3422724115) (lf 3391821) (lf 120959433146436) (lf 3422724115)) (node (lf 134153036513428) (lf 9150422815860589019164) (lf 134153036513428) (lf 134153036513428)) (node (lf 1744981) (lf 963883575726948424) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 882780298319101960) (lf 7852679219) (lf 7852679219))) (node (node (lf 14698127515) (lf 3416479) (lf 14698127515) (lf 14698127515)) (node (lf 12953559197) (lf 864783492264230952) (lf 12953559197) (lf 12953559197)) (node (lf 53332555816989) (lf 8265123246295321624660) (lf 53332555816989) (lf 53332555816989)) (node (lf 140754200477928) (lf 8560199054298754662412) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 15100813469) (lf 1135002774548742190) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821732469624815622) (lf 954858784151896110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942115) (lf 12819005460) (lf 942115) (lf 942115)) (node (lf 9445859000902036996286) (lf 11140464678) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2885787659) (lf 3162419) (lf 909834881834975288) (lf 2885787659)) (node (lf 1548429) (lf 963886881576763476) (lf 1548429) (lf 1548429)) (node (lf 62127843434569) (lf 9298276008120105762874) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846250187) (lf 1044942878508122180) (lf 16846250187) (lf 16846250187))) (node (node (lf 1220629) (lf 3359063) (lf 120959835799626) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 1116978477548503068) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704470319253) (lf 1135026961187029064) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867093) (lf 108860778528776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127663780156267462668) (lf 837759151358033948) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564847) (lf 1134999473396187176) (lf 1564847) (lf 1564847)) (node (lf 68725718491165) (lf 9150593986731289870426) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846250171) (lf 7674692292762348781588) (lf 16846250171) (lf 16846250171))) (node (node (lf 1368103) (lf 102265520717882) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 8043735274921919152174) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 882796792805621798) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 134151559610406) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1335435) (lf 3375377) (lf 882808885621522480) (lf 1335435)) (node (lf 31338833174565) (lf 981890282822516800) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053955576127045770) (lf 954863182198407222) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 6912794663) (lf 114355585286192) (lf 6912794663) (lf 6912794663))) (node (node (lf 85771370446980) (lf 3408193) (lf 7453367414664683094076) (lf 85771370446980)) (node (lf 62126769446959) (lf 1135039058432458864) (lf 62126769446959) (lf 62126769446959)) (node (lf 131956429430990) (lf 8043708263219759530048) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194343) (lf 990907373118521426) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 3539297) (lf 1237015) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 9298140883638609985564) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1108007568553853078) (lf 1008923970718318668) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298276040563618513108) (lf 882782497342357516) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 778273) (lf 864783498371137576) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 9150566937645734903848) (lf 1728707) (lf 1728707)) (node (lf 778331) (lf 990896930509520904) (lf 778331) (lf 778331)) (node (lf 16980549853) (lf 107756703318052) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13221568645) (lf 3408159) (lf 990902974870536240) (lf 13221568645)) (node (lf 57728186064937) (lf 123158389325896) (lf 57728186064937) (lf 57728186064937)) (node (lf 12249052440094493409292) (lf 8265105215404137693238) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 66527500509225) (lf 111063492804664) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5435940873) (lf 3342663) (lf 7748524331441874059332) (lf 5435940873)) (node (lf 16308953267) (lf 783712101901647900) (lf 16308953267) (lf 16308953267)) (node (lf 118211795902611) (lf 9150666030031676768320) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991730552880) (lf 747672307484622856) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10738647188) (lf 3342709) (lf 10738647188) (lf 10738647188)) (node (lf 68723839311901) (lf 819747496258879528) (lf 68723839311901) (lf 68723839311901)) (node (lf 138003407855819) (lf 8855392031758801862734) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528306077753) (lf 103363488743436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1564823) (lf 95668450983982) (lf 1564823) (lf 1564823)) (node (lf 1026937276495052932) (lf 7822257252446690033710) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1013431976714698912) (lf 945860934504169484) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 115457138689183988937637950) (lf 990902974870536228) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355835527) (lf 3375401) (lf 115460666966066) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 131952334995532) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532684431) (lf 1008908577555447866) (lf 131405532684431) (lf 131405532684431)) (node (lf 1117020816129425576) (lf 990895278490615868) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5570256915) (lf 3408207) (lf 114362497499206) (lf 5570256915)) (node (lf 1499191) (lf 8043645193033766928412) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 1117005965339246664) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 1044909887320358920) (lf 16443662547) (lf 16443662547))) (node (node (lf 14698111115) (lf 3359103) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472861) (lf 7896071247040891846696) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718605901) (lf 9298167936022699835476) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615723) (lf 120955675049996) (lf 8389615723) (lf 8389615723))) (node (node (lf 303139) (lf 878307492667850806) (lf 303139) (lf 303139)) (node (lf 127007486173319) (lf 1080959575597318190) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990885) (lf 6375735332) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 1044926379994841126) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10403029131) (lf 3326259) (lf 1044942872669356088) (lf 10403029131)) (node (lf 26941189316623) (lf 1080980471888609364) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965263) (lf 963875879145504832) (lf 7583965263) (lf 7583965263)) (node (lf 1974507) (lf 945864786217418822) (lf 1974507) (lf 1974507))) (node (node (lf 10537312403) (lf 3490135) (lf 115462680232016) (lf 10537312403)) (node (lf 1107989974220161174) (lf 963856087936237596) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134704470204565) (lf 1117024657037197384) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936101522781798484) (lf 115457848393736) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 121506572230797) (lf 107212853280796) (lf 121506572230797) (lf 121506572230797)) (node (lf 70922862534705) (lf 981877083783921704) (lf 70922862534705) (lf 70922862534705)) (node (lf 139103322218715) (lf 9150666047623862812768) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329235005) (lf 8560172037099036901396) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88859811084653856798556166) (lf 927843788759089210) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532530700077023240) (lf 9298113871936450363438) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7047258149) (lf 93464864096298) (lf 7047258149) (lf 7047258149)) (node (lf 17248952513) (lf 107763548586026) (lf 17248952513) (lf 17248952513)))))))
set_option maxRecDepth 524288 in
private def p34718 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x219601485e10bba1082405c4eb09ca137c7ba9097212a03a48d045d58bf217842ee83b509ca137c8cf8420805307c4774860d213617e400e80831e7200a4307907b07220fec2ea9193076a23248d090968bab07c477480831e7200a42fc88b3101e21447d8823b225107c641685d5212e202c46481f08bab183484d88650daa4254405801d0bc2177c8cc908b010646842998f3909aa00cc28685d5211e10cc0f845d58c1a426c36a90950a6617542e785f90bc2177420d8441089e42141f683b507a246ae8ac88aaa33318344058e451c92466479c807f04ee463c16e5199885a07c2432c80b0c1e41ec0f888c9212e21947fd8081011a46fa464c437085646aa432c5f923663ec480c91ad10a2203c45981f10c1e41ec1c8880b003a0054306909b0bc2176c432908b0106468479c83b508660fb48cc908e90cb17e48d98fb1203246b442488051242232443281f10c1e41ec1c881df101601d400a85e30bc2176c7228e49085a10943348f39211e176412f807f00fa186430d827b210a3f6c10c83e707ca04d422081c3082616ec0e9852309421a0c2ca51a18bc2177c26b84df234146b611a912883e317e4306909b1016183c83d81f1232622cc40788511f62077c8d991aca3270e441d980331e7201fc8c951af8bc2176c1f2480b901620b6307907a83df077c0f7480ba376183484d85e10bba46bc424880511d6202c01d803d1e723dd4216843709d6422c84b917f0841202e8d7884f101620b47d880392362183484d85e30bc2009406a91b91eea13ac07d51bf9e7210b484551b981aa214440788b31092201447583910c1a426c2fc80e701d2415c84a86d709be12d41da850d237146be8d78fb0a3773ec401c839103be183484d85f9237600f47ba91bf231546ee7d8803903be46c4306909b0bf2178c2f08025237646fe459880f10a246b28dec16501f946ee1c8918b076e3dd426f80e9212946e62f085db07da46de1f39084a36b074c09f51b1a36246ce3078fb1007241ea8d8d1b11f6201647ed81e10bf2088c0f951b19f62012402d90851092201442a80591fb6078430c822303fe46c47fd827d203146c602d90850c322124402804910a2203c45988b7072617e4307827520f63ce41f683d5076611042169167211546be01c85f9235d46b68d681f2a35f44a48d6c235203146ae84580831e7146a679c91a7830e4696020809ea347110422790850c3201341ea519fa12e14cc84a51918e7204d417f41f1a322422c8cf88b3101e21442fc81f0a32346942fc91911166203c42891a2a34b00e47d8519587ee42628c8d1910c1a426a8c8c3910bf20edc26b85df004200747228e492316137c7ba909509a6057c8d2908507de46548c851a58042177c00e84d30a460e442fc85db00ea00541f28441081a2324402884923473ec40fac1df03e946561f791951dd1467e1c885f90bbe008400e80831e7200cc1db84d7233e42141f690990c12426c27284df212e468684a853309a5467e26b85df0bb6008400e801507ca113c20b908f09a60fdc84a909909be182484d519d9192253c455519b9dd2030480c51978d62126a0f8c0831e7200cc0468ffb03c6465c0f88fb0a333421422783e4a32f0054006821b00d601cc774519582be148c00a800d00e601d47228e49027204dc0e18087010a422c7fd919520f6183c010800d077946563348395043610b420888c9100a21247d8803303c618140f851938722462c7ba8e451c920ecc019802d23233ce4774918f80fa463609c81370385462e300803709d60eda8c4c6c90d861f5a8c3c4e301b203f28c2c60303e9460e39c81350a3946060e581ab0b6620f44b08912a2ff148c299909522fb0e5c36a80d9096d45ee07e9179909e45de497882ca2eb213c405882d01f545ce3a5874d0fad45c602183bca2df1a8c149516d910225844a1516b8eda15228b4c5a50b89459e1ce867b011a107a071c0e501c6070a8b2c02b017a3e8a8aad15510a91196356846485230ddc148511b8b561ab4234418182f6060404d81c301c6079c04f802502f6060488d5163825204ea42ec5ab08c9204e409885ca2c3216c45ec9111179457e3df86bf12be45764b08930a2b7253c4645159900a22da8abc8b722ab253c49348d9926e236227fc39909fd454e4a78864a2a304ac0e1488d90262232478c80b11e1453e30c83d4a29b202449448b98c16452a43ec80b10f921e640488b890af215c4a8887890db2344436514b87320ef227fc61109fe0f02146c3770519234640788d090cf215c4a8886690f7253c42a486990f6250443451499232209649b8824a28f04bc0998024a28b04c40968024a287049c092802487170dc41c551418eda055c2a4513f814e0a74068513d8c0e1b4289dc065042d44e6447896112a50e0e1b48382a26f1a5424387e90b3e073c2da88159232205449a86bca26b1f1c3e28265052144ce83d84d9212944c60e98129028544be0f3801b0bd20862896c1b1036e064a895c3ed07f63bda894c1df03e1449e3e387c104d20cca891ca59094a2952890c7c70f82055419849d393a628a415089b893a70aa414e89d288e344842389123224b124c6665123891a11dc6855121a24234b42478ccea243121488fc48919f111c6241848708e2336a88ec05d223701840e1511980860f0288bc1d10701) (ReplayFast.packedGroup 6 0x493e1ce91188a8b169c2a243bb87320eea1e0c39907810ee61cc83b888470e74211441d873a107220dc39d0835118e2d5846288c316ac23044678b56119a17ec37505f90c061ba830086070dd418144cd873e133219ac37306690cbe1b9832e865b0dcc196421783ce085a109c1e7042508660f3821889ab0e7c26a44cf873e133a108c1e704210f9e1cd83e68a4316a4290451f8b52147a28ec5a90a390bee1ba82fa85ff0dd417f5135815a44d2164c1eb059109be0f4826e87cb0e6c1f243e187360f821f1c39b07c5107e1ce841e88430e7421044d3873e134a28cc5a90a31146e2d4851a870f0dc41c345c18b4a17022a6c5a70a9915262d385488a8f169c2a3454b8b4e152a2dfc5a50b7d16f62d285bc8b8716942e143e987360fa21afc1d506bd460e2d49182a3230dd48c84043808622e227fc04509fd493635186d0a497017410a483f907e06aa924c037076921864a4886091ff247447f488592922212923c263065949160ec838a87d3019431883e8a48702c40568024876b0e441da52418bd2006c10a523f86ea1cbc09482fea47b16743f685b2a47716242e0512782ba449a91ac339246948e691c84e309be3df291ccf8b09d6434a91bc76d0b0e1e9a268c39f09a148d62b4921691f3072419c814902e5066e0a485a124561294481890512c2255c41988f902e6066c28752338c0e197a90ec7e50ad24874918c1cb245f247c916c173107722a441d521783a2485a915c14f0ece129429752298ede0cba2dbc59d0b6d0efe01f83bea44f189c32f469d8d3e1a742fb522586ea04a417d52238b3a1f942d992218e82487e48b89479292251a90ec59d039615a42d944d18dd6134290dc1530136063290cc1db027d134607984d0a42f16743f685b3116e0e0a90ac39d0cf617da909c5a503b61fcc2e0433186e60cc2908c1db0b81483e90081d3036a0642906c0e909a5482e9029206a4133f1c26c8fb8a40f016410b52058c5e18ac3eb520384c60cba15bc1e5056d48060e9813aa3ff0a845e74c6d962a31b419c8ca8a3fb0e7c07484d0a3f71dbc19851f9992e2c1c19c8c6290131fc440451f7873e134240cc911103145760f3862704250e261b881d906b20e22437d15d10dd47d6053828486670dcc19951f386e61dbc19951f182aa064a149c377052547be1b881d5070d47b62fe8646a3d70a3c8f4c6ab0d4e17da1d8c3910761479e0f1807704c147968f290d907ea43028f2c3fb07de43a21c6c8010719478e21a84330852432a8f0cbe1053a321a8efd1df1da6030c78d51df818a031c75951dd8f921f043ab51db825614728ecc1ad036a04f28ebc1e300f60982459c911116547560d681b50285474e06c803509c645d48c2482f922220ba418c89b106147462f285e70ef544ee318913aa39f181c3138768a39b124c3f486951029472e40081dd0715472634a836f0542029c141435f86be471e3fa838aa38b1f841c051c38b3a1fa424985b48303026c0c0805d004947063b487ef0fad171640085c4a37f01ec12f51bb84ca099c2104877929e21da2e2c5a503ba17120a2c5f70e061a2a0a0c141035e0512179c36d05e520b61b4882ca37322748dbc96110dd46ce2ce85b502e246c648a883592ae20d28d4c12b0285468e35f91a1a2ba23723b4c76b0ed217da76ccfa11faa088476c421583ce08528cfc083083d44ee0f3913aa3330dc41c651938346033a8c0c14b0a6111962d580b508c945fe04184209c871dc42608548925319dc2fb491b8b3a074441685b5116f2294432c91d123521561b68305105b07441c2481786da07e434a8285034e0bd2407c767029e0c8a405c3730eee202634e87d6900b16942c585c08eb3169c1b987790fad0ef602283bc832f1c443d34195832a06b40cb41f38bfe07ca3aac61f00a60f5a2eac84b03e3254440b40298052181c84c40bf8076027a014c5f903e23ba405f8fb103be08ec0148fdb0c1e41ec3ac880510aa07cc1fd884b101224a42ea40298c1e07c47748fb10476077c05f85f903e6202c0f88ee920f60fec30680bf0052422c1ca909b0bf2214440788b307660ed4216842b09ae13ac26f87551e72425c7ba9095030e14540a181db0d121662405c1f11dd241ec1fd860d017e00a48458395213617e42f085df0eaa01944058851101e22cc1da84d709d6137c7ba909523721342405c1f11dd23ec411d81df017e17e40f9475583e23ba47d8823b017e17e43ac88050ea91d660ef884903e51d560f88ee9210a013430c863520f60fec3068fb10476077c09080bf0052422c1ca909b0bf222dc490914f0882110c847849b0d0609545b58b7716ea101c37885d88bab078430d822f009607fc32282a1203104863ac87c30ea902fe0158fb0805300a41c8882c805320b401485e10bba108405f90970c1a426c405802903e23ba41fd85d51156201445b83a10bc217742ed841f2346423c2188cc70a0212ec0908049009a46da090c1f10c1a426c0148ee907f617544558805116e11044568809102e453c0f88ee90bc2176c84283e700ca3f6c117806c817f183484d880b005207c477483fb0baa22ac40288eb116e17842ee8e431c8e2194291853322fe42547ba86d5096e12c409080df083e468c84780bf086646a2464c187013d02fe2a78cc70b0a160c2be8ae919a633343ef80bf2301)) (q (ReplayFast.packedGroup 6 0xcf4979532d82ae064a421c82510854cae48288dea65318f40359258a64f0f0c22553258fc20cec95d53239e563c7c2158f22a6431cc43eb531f880a1a6c224531d8ee60cc498dc6e50fad4c660ea93178ffe0e2a98ac647262745344255311914a21942db530f91a2211281fc033013140a681f8437085e40a281fd02f085a40fa986c77706654c2e0e98142a613200c42481f4a60f029c34a91bea60b098c95c81b723e54c0e0a4833902e94c0619f87e107054bfe0e392fb248f0cf492352fd814e0a7406752fb8ade1f7c2da52f984c61f043e28333036e4ae28e6c2a123994bde95c87cb06654bd60a492f38ec60c92978c7fd0b854bbe30883c0a2a316a48a852ed8fc24ba2975c7ff0da14ba61c192e78f0e4b9649e889e918b231448c52e3821603fc01252e191ca249296fc8fb0a214b7605081a30d8149c693886bca5b7068c95d52d990a622d296bd1b7103d4b562bf85c0a5a71d9c2028530a5a3451418052cf8156112a966c7790a994b2e34285f6a5930f14963c727258b048c28852478ec615bc3ef9246a587124c1549280a58304a417f527b8d2649ea95fc0a908960fd435f52bd853a029c95dc3832512033a95bc695053e4ada95cc26305214ade946893b0d794ad64818832a5671e1c958c83b12b94abe0a7876706494ab611080c8a55702840e152a982520c02953d2470b69464e8c98174a54b189c10a52a38c1e0ee2950c1d70b1a170a94fc1d722d14a7623585c4a537055c2a552998d26112294bc06b01a14a5631883e6a527052c2b187610a614a460e9810f031d4a3e0b087790a951b06192825705211aee36087ad0d754a360e4928b8fd60e0a944c82711494a1e2c6926ea50b1fb41c15283a36205d2940c7ed070649fe45b85b4a4fb04a409f527b8152112293cc9350d7d49de0ba91b10b6949d63499273878a112a49dc8a7127549c693385b6a4df075c2e0526d878a0ffa935d1eb00e549a60a58761094a14ba933c865127149968dd80d0a4c71a8c14852618d5a0a4292fc69b050949763139206a4b7182c1dc525981a246ec35f5257904a20da92ac8f11161494e0de8142a48f1e1c91dc93d12290e361b8838ca45702bc0e1520b820604fa901c811122547d60ea9198a3d7015402b81c2a3a707648cc51cf81ee04ea8e2c1ab124946fe06786bd237720a449d51b38ec225228d6c0a901a13ea67cf86011f51463e3ef856f24a14616351828e912f225c48f518184ae0c920c0c0410301066e2ae819a828b18340a251378aa644da8a7c37723d544fe0f3920a902f072c8d9429b8536205a88bc07f231d16ce3f285b292370da448d496b86e6491a4b4c5a5247520262cf922a8ed71dac404496786de47d24b2c377240525860f391ce92af0da48e2495583be474a4a8c669237d253e1ce91ba9293167c8c049418726453a49bc0352309247630181f483e7077c0f948558fda2152488c03b00e5065e3f78196921317fc8d642b383ca0aca0f6c1df03d90e161b4838485070dbc141425d83c60972130c1e304c1097e0f1825e88270e5420948a9839a44fa2dac59d0b690f461c983d087af0e4c1eb42f586da0bd2100c1e1040107f60f081fc83ff07840ff428586de0a12140c36f0501103e1ca840e85ef0db417b42f186da0bc2190c36b06410a1e1b7828684b7078c12d42b983ca0ae215ac1e5056912d61b4911687030da41c043b387220eca1d7c391075d0ede1c883b6872f0e5c25a43d387260f4a1eac39307a90f661c983d889630e5c25844b9872e12e2259c397096514c62cf85308893168c224452d8b3e14b2420c8a91081229e45488a6912f22a444b488991522222439c8a910e520a64548828835724740d54839923a20e2472c91d11c9231e48e8908904f2474413489b923a231a004c89b0011214e44d8852903b226c40e487f913621fa406c9111019206e488881a91e724444794935926e24d2471c93711c5231649b88c490e324dc4384863926e218a47dc94911f5230e4a488c2927b255c4aa490592ae241246bc95711ad22464ab889092432584490481192c22042481c961120523de4b088f691bb258446e488f92c2223a440c961110124be497893c913324bc44c488b925e222a474c94111d123364a088cc90eb250443a48e792a2239a2ecc94f0bb1200e4a7880291d7253c47547bf92ce1efa4b1c96b0f7d257e4b187be924b25a43df492392ca1efa490c95f0f7d176649085d8908f24942ec4845924617620d5c8450355210e42181aa9083211c0d5483d908206aa408c83d035500264088008901b20340044807900e0022401c803001113ee02284fb07810c7e1b5831e86470dac191432586d60c92297c59f0a5d143e2d0850e8a23168428844478b46111a226c5a30899112e2d1844a881b0e542064411872a104225bc397096d49462ce85b28b5f16742d745b18b3a16c291ec1d1247948a61b99228877f0e641df516b8b4e45aa1c6c1dd071948462d29210a40f079c9035119873244628edc5a923b548560f49214a3f70dcc8fd520d873e48328e1c1cf238520b63f6882ca3af19a48eb517f873a45fa8c5c391231520160eb8804901f0dac407519f873a467a3aac3930ea90ef61cc83bca2e30e648b84e438b4e390a8b7c37722dd45062c39140851f0ddc147429586ee0a52234c5ab08d1) (q (ReplayFast.packedGroup 6 0x363a1a1c3431b3d3746306871f1b7317b43454d9f872639c21a1cdfb1bde50cc01c912910a2213c4598899076a0ecc6cf8e871b72381473f8dd1059e0b44a2a8e311caa3a1418b85730ae20d0a73fc60d09c2139c73f8e850dbe513a6cfcdef007244a442888b3076a18643228d9f01ee138427386b11bf60dd41bb94530bb61794345836305ba0b4c3cf941d1d39367e6fd8def007244a442888b307660ed440c884922b251346eb86b106ea0ddc6cf80590432176c2f2868b06c60dd41bb80590432179ca3182d528aa50cca2f8ea4a8c70dcc1ba946181ce0b22a2fc4d9037e1f4428f91fd1d31367e6d194551b3e10ac12a8940a8bb0a849c1886f12cd516e15482a1178d51663bf86fe98730c1461c54578cde467aa2ac60d06ea0ddc3cf871f0bce514e109821900b20952a28c60d289f1e7c38f54478072511c894544d809a01b273ecda30e7e363a6dcc275287e36e42168e7ca8971b7c07484f723ed51269898642a88f212c8a6940a8317062c04f5445a67a44a2a09c37306ea0ddc1088213002e504aa21c08104dd36561f68e80928350cc1ba83770422084c9fe8049002a17946c98d95083e0fb42208940a88350cc1ba83770c26186410c80591b2550fe1b98377287b19ec046826e8727183c1c94db3a62619121c9c3932806366a1c9c3931bf5361e15482a117890e4e034943306e60dd41bb83bd22e2452c005800d001e009c1088219043617942f3862704de0b246c38ea91d0237bc6eb8e0b1c6a0e4c02681df0bfe01dc06b8db2a877179420f54138bce0b2298ac5ff262a07ca8cbc02b03e537162d180ab035536be06b94129b5311048cb4d8786e60ddc1378dc51b72361c6d48daf07ea013420f81f3088236f64249159128136cea1c912891e723cc4284daf9b8a36946dc8db31b7a361c6d48daf0726079406b804d00f607cca1cc80d10a150de244848508e6336aa1ac2c905b150ce1ba8377286318c40328218a85f3914756873f1d5150b600a8218a2ff19bc8bf542b802a027aa14d34102e5509e99e81f487a318641e854258a6645faa11c05b07cd508603d86690821507e8ba81f48df3213c49786f8a83b0dcc1ba941b81e61bac16454198cde1a2aa0bc0010006098443482b8a82b21cc4b1541381f645e40f943d787ea186402683d6a82318441df540f806a503607d91792251502e1f6861923d9502631283e6a80f07d437e9405925e213aa01c03f2295500630583bea7ff1b7c90653fd86ea0ddc02c8210a7071a549c15339892e4ce29fdc36b0ec624829fcc7eb039a0aa495d53f7a5b244a29fac1e903ce0a3a9f9c7ff23a54c6e374931aa7e31d8c3c353ef858a03d436f82d8a6c700949219362a7db00d40f65137854244da9f5c097038e05d29f4c61122e14f9e148829304ce081c2fb53e583b604ac2e087c30a3d4f8e3918740a7c31a5424882a10d7d4f7e338868aa7bb06d42a653db825604f247ec0a911fa23dc471891308961eb49e053d983b20e1a9ebc02b046e180c03685d58baa44a29eac1610ef215229e9c7ef0e221d4a9bcc7df26f14f463fc8752a79f4a241c253cd82924f2e3b18322a7930d4c8f953c78fbe15542da53c58aa6101423790f0a7871fb49e0533f839e11f499f53c1839e123c2db53bf8e4e048c17a53bd8ade05d29ddc57725654ee64298846a76f08dc7d353b58ff64662959c33d256509069da82411f6608cc80e4241848208ec7cd53b59da63bb411a8ec2a767451401282bd05fd4ec68a3851ea5074a0c92853af826a14829d6c7230e854eae07880ed03854bd65a88bab25ea2ada58fc56b0ada154c58f53a9897614629d3d2c102520b2c09f4b178ad615b42b28b16a74b1f148cc53a382aa0d340c653a18f821dcc3bb913d0bed4e7e35680b508cd4b7e09192dea73b0c949cdc891113d4a160e892848cc7071c3ee8097260d198633085db0cc5464e0e388271072464a9ccc097038e122497d9397a292033a99ac15526694e563569261016a0a4c4a78205040e0f9c234533b8fd2073c99d53938162083414953918206044c01248439086033a9c7c4bb0a394e3624d93738d5a4dca9c5c28d271306f41815387900217029c2c7610f0d4e0e15086bca7034d940b9537f91c624628f8c35123e14df60a88107031d4dee09a851ea6f3494491d8784a54f1f7c9535377a4860a4a9bac39f073a151a9b9c0b505254b7e39382f2a417482c0a181410226450a905c06f00e2450c905802491c34b7c470537182461c9c8e2536f82b6070a9b6c06901a14dae3e087c50a964da60db885ca6cf4ac40ba536590722252959c1490ec64acc0ba536384ca0a429b0c3250a62231c44a535f836e152a9aec203051e0a343e7935aa61f112c2248619261e10429adc1bd06014d6625d918287170d1c1c5535784c6498605a9260a6ab207445a535383ee18d412952f183ae4bc298ec37326394d4601e91eb00494d3e91d9250a69b00fc1dd534b8c5a0f9a9a4c83502e9064e0ab858103254a060e89280a68f23ec48b516b89ee45aa482c90512294d161c1934382ea4d0641c88a4a67f02a4067533da5b20ed299dc693015246fa950c7f325414ce63fe916887174be4131838b035a06c497b53378f964ae2943c7f3250d4cd613191f2a667095c979c14925e54cc60a8815300494cbe095851ea5e7) (ReplayFast.packedGroup 6 0x504e4a38746a81b4b943c153f780724fdc1db53d7886e0eda9d7c11b03214d1617f8301057e4c9610585f6a64749e41c25267a4ce1afa93cd27911454ba613e81fea5b703a426752958cde106a91bc05b07c5487e2bb848b012e071c3ee833f05524b6c9a251ed8ef2058419951bd8fc21d849745029a0524c8a8cbc1e70499461e03292948b6716742b386f70b66487c3a14ea3869e47ea73ec7f70ead399673e8e6512aa3a8a8bdc05303fd45d605281aa9d6f18941f24eb181fa12dc475882a9d4700fc0228ebc9d43059c8c34e9d8eda1512743c5251a253a160b3917b03e93a06337841e9cfb00fc762493783be24da33dc67b084139de98991289ccb00fc7814e618b22055c2cc4e558b221664728c1570a99393e11d91969c9b18641fa804d07a9392e41880fa9c7f022c04683329c731ce49d74e318bba176c22783e5002a107a717c03100563ada710c26902ba0cb2709c0e1057220bc0fa42b39c26172c0f7884922a621dc1594e13856a505c43e884f03d921ae01a831701ae0984435915310fa212415c8e118b9607d26fdc21d22513736299920c85670ad415985d1000e098242bc6030dae44a415b882f90ee21220fec82f109244a42e585c7056e215c0fe482f90f621dc417425b84b609dc6e04dcba602204444e4dbf83924d126dbce55076d36960708da49b6b181401c81f49b4b1b6425b425b9cb637046f781e104b639c212ec2e10621096e71a80390c0a07d4424887722a636d412d8dfb1b95096e18b8da504ba096c2e88007057136966d280489b6b00e430281f5109221dc8a9804901ae36d418b82b90ba2097413e8e249b6b37ec7054da584fa37324a6c8a71299368e15c887f108d367e3f383849b2f2b2c60a8339181d36360e69324905f07f42e782b683c307846f7481990f607fa0f0c1e10c0a39c20f0d41d009220646c68e71007207846df8da501b213846d18db483c3375c0f0941d1d42138406c80390092368c72641e19c221cec0f08d97283a36dc6c8803906e60dd48948851105e03f40b28e0105921b8475641e1807250741b9837509d607848948851109e20bc49786fd0da60b2406a91bd1c01078601c804903c208746cf89369c23507470884d709c2139c2758ea31d3a1824370944e9c23384c7084e1586c20b72709c6ef04ee0b72708cd9700723644a064e01801e007404f4d979b2e01226dbc4e11d31368e10f940c9b2303546c843438c0e0d0a6cfce2109c603648ba4d8d9032012416794630bda177c1658d8d1b6e38e4020821f03de2124426915310ea38546d18e011ca201240f087c704fa0dec4a88e2f1cca1ac48bf80830d1648dc04f4d8d809200e46c6893f10a644a46cbc21d043e384a6c6cdc10596518c2ef85ed0bce0b3ca0e82ad1b1a365c39d8da31b3e382c72d86d30dfe010401c804903c224743bf884922a6389413e8e1112a2392c71f8e2d830e020c04f4e1180920ddc1b8837b04fa04545e34d9f807201247588d9f1cc2384410f9129109a21d432c86b11c5a0dec717c27d0555368e1b983772885365ea0e82cf1b1a518c36986fd1d59363675684df1d312066a0e8049044638bc01c8e31059e518c36981f310a2213c4258819125e45346c68d9700960fec0364d8d8092186c31a8e4f1b19365e6cb8da31cfa39a626f86fc9c9f0fb431a804903ee09347274e638e7e1bf2727c03d00e6016c7404e319bae38bc01c8049044607cca0e8e311d3138f612680729c63214441780d909c203ea717c049044607bc6db8849109a212c8a9887b10ea4534024861b044637ec7008e2f0c863854024861b044609f415581fd060e38e2717cdfb1c02012430d822303c21ac470a86b504fa39a40ff895100a63994731844f093537ee1b983770ce2510a6fac6190c89378e36f91f69b3f393c1678e2e9b270dcc1bb8646928344a496c83b2809337ec4a080489b2303641b98375283a0b243708ea29b1f059404f494186ea0ddc8ae82490725191e13c867104dd0e4e0df81b302850d0e365865880930e4c02483430bfe17f46f143439cee18146fa40499d5237ec1c98def28661f1c1ba87d106ee012439d87510c1a1c4c6c783431cc6191c71883f50bca364402c82188687363ca19837506ee00e48949447109645344a080690686184c12a8212928350cc1ba83772882364c32180590d6208641c8c5e50d150d0e01c9129288e212c6c9914d07f647b2024cdfb1bde0d0c6cf8039072244a4425914d12820feca19837506ee3a143098619043238f402493d69d0b0fec3778d8da85e47b24a0cdef00720e44894884b229a1bbca19837506ee51046cd80590432176c2f285e71cfe25043588d8b86c61a2a4a0c6430c8a1cfc1f68e3c872300e41c881df06e60dd41bb821b0476084410993fd2826510400a85e51b1a09bc36b8d8b03ea21248ac85d90cd2250273fc2dd28c60b52718d4331cc618640f7868b10961ac46cad14d0c850d0e6fd8393068639c4a198d94868737bc1a184d71c6239ee01c94269cab22d442981f49c630e4c6fd8e7b0c1a1c6c323821b04764ff46c846479bf650cc1c98e630c32077c1ba837703de2124425915322b2453432386450d621f8c34585e50cde19c410c8e651c0201244a883d50d2a110ca2e43439bf637bc6c78343125a381642981ee9b1f086c11c823b27fa)))) (q (q (ReplayFast.packedGroup 6 0x1e12ab6c599222555ae2ba93cd067a05249c055698c421962ab3c83502e55236354948caacb1bbc28355638fb61bdc3a15561aaaa17daaafc70727a107760ee93b4aabb4cbca6a94caaab705547515559840a019aa93c6392a4d555e08a81408267147428c813307c955561cf839b0a31554e0f5839f0dd617da7fac2bf05fd1eae15f92c08e93426411a8fb0845308a411a821d1fe912f625e91da8e8b1d243d58744a987530c11e8240aaa3025c7a7554f812e3d22aa6c6c522d151f63ef947caa971bdc3c25503aa06323a5afd32f16bd540e0959502aa9302dc0e1547d8ad616ba917d47d0b6111d623a81cb0ad248baaa3d105219a0fb486f5545a5a64cae995931eaa8715340da852091c3048c47052b1a56205ca854c40521514d3e9a793f091c30f1439388e0aa831cfc8825083a122420c1f69078aa7f15c494dc3a3087d161e2c3929aaa7b1f942db522fa45e16c2a9dc01d002e02daa9cc2bb232154de09a8302aa6b0d5c98c55338c3636cc6da55318ada025c7ad450f8246143a127c069049d48c691885b4aa5f1f945d4547da36251f2a6cc48d29b11d563aa917aaa5b1f7c2b39250aa5706b42a448e191c2112a865c559080a432aa94c56f067e53a244dc4770fc618e435b889b24d9549e18394e0aa4b0e8c2b98f4aaa473df47c183ed1f1d201e101824c83e307c440355218a9615140ad91f6aa3f0e8c2b9843ea4ff1fb493f84b4aa3b24f44a2551b8fd216daa8cc57f0a95479644282f4834f069c22548bda3ca22f2a6cc6390fd253642db55178ada4c0aa8ad0df07de4332a89c61f07b154460b0815909a539de73b8df4aa1f04d4180550d807244a240cc8191091226e44d8938aa17123c3f29508928300e44a05509839e16dca83d149019545ee30f917aa70b18e4882419983920cfc4ab417982964d9c9c2417782ee06640bc550588d645a2a81c3c30a3d54062b792fb236205e2a7fc3e501620a32a7ec32705b153ee6b08ca7060e30daa7ccb65060e2d12a7bc061042d53d62be938680af015c29054f39d8a3f041fc8fb8a9e3019410a54139d8a089c7ca51558c36517c8aa8644a2571c942d948bd9e0244ac77948678702504c450485b8f8a1f3c3ab42299f9608a47ca41ff90ce07fa3aac85b117a1d52a77c1db22d153b67628fb907de3eea460c8f71181231646285b6a9d70f1428854e783a2539aa74d23d116e12d2a73c7ed262212d2a72c11505b9538e10192a8a9c31c943a354df80b63adaa6ec1550661536e4a38932a9b3246449a86b6a9af0a2c35754d580b60f92a69c2a10c8951d60a880f48303079c0c052bf89224afa709c6d91c254d8e9fa9362a7cf47a49f353a18f964e82983c2a1260d4aee0e692ba9cc717ec731546980ee51a2a2ec03728e93a160188e848b671f6c2d948fd88f223f26d7c0351b5d4ff634a945ca67711fc99d53bd83964ef2331c48b0cc54ade3f592b6a57b073495e513fa7fa44faa50c621294152562479494a387073c8e14db78c0a36daa68c0312251533e01a9128a84f00cca1354798bfa51e2750c02f1d414f5e01993d69b8b0dbc6e2531f81564c7a969c14f25a54bf60e692fca4eb11dc93a52c3839e4b0a934c55d24d1532630294c8a99b1ffc8cc54978262525a717c0391c5d4f3619e93cca66b0d4c99a530183924c020c9c1d703254bee0e592faa997076c8d449518fe625a20f1c1e312a112d63f684b4a7ff13dc9ff43898fea0e228a0c5a72281532601c83b2a98f0cec19f8976a51311cc05481cd12ae4a2406554c58c0a139c6db54c3848208c411f8ec6a98314cc210546f8bfa00e4a37537b8e724deaa5fc6210c461f5a12ec21f04b952f63059402a9671614a5954bb8e4a0bcaa5cc351296f098c8f654b58b6a4dfc22554b3897652baa58c01d001e061404f54af82ae1522a56c1d70b7d52ae2f485e10cb152a603183e2a94f529c1fc83f32181529e77b83eb1de552960da81af031d528e3398422a94319ac30385f6a93f18a41f2549d80be070aa4dc485091e11e46855499891e12442428d2ca92f082418054958912124c66753b7847a090c9db5493815211f4223444d81561a6c2265491a922524c06180c71e51524e75c80c51db552468218efb01823d627f4c3fb07de3fa2a47c59d0b4235b295fc69301522294451882711ca24d495f80d0a91b1a942fb548b8f9621728e1c2a1014e124c9cb91c292371fb448d5489815211fc349844aa70f07749c354878dc21c7aa42c08b0a7610826dbc0391b6d4dbe2d3936ea9071fec8e954818ede0aec1a78331036a0beaa3fc71702411b060a381b70d8151f60e58174a6070724981547b8dae0adaa3cc3ed249151de11a940aa8e31b7c26a53c984c64f228bcd17928e151d62709426a8e70a4410c5405a80a44a2a38c03501f551be11c9128a88b00e4a22546d83c609f44a84e8789b210ac743546b8c1e45c2a34c16d0131519e41d8962a8cb1b5437e490980622422626c0e105712ee662682a117710ad643b82b4a8bf186c025822f03fd4d560e887ed070a22dc91e4529a6aa0eca293c5290a4e4712a2ac5a50b561262a29c0450775513e11c81f2a89b14946d254478e82251c49143d580a6187c1ea483d91f620f22eac5d5289951062d485ab246d50ce30784faa84f10b41db4e4b9c9622d2a0bc7ad0b69) (ReplayFast.packedGroup 6 0x49c240ac8150b6153660e887ed0b6e22dc94254358fd61ae29a2c7eb0d724c9649d928aa5631ec4192522baae24d12849d571026a543c7fa932498eb42ec39f90b895ab31d419d833f15a931d663a8339164131de131815506a20cca56bc76302922b5a5f2c36304c60b0c9144b258ec2052c2b1852e95af4ac43c349cf8d561c2caf849c38516092a44bd2fb112e4bca357c15b2b651a7e34f833b067e2b5a34fcb25067231da1f4d43505b90b1e3e283e903b655343e291d307d2076c34f81290f9e4b04ab8866b2552082c35789d3292e5694aef82c71816270c9d38278858f1f543e982c7004a0574915469f87d2076c3e2954d2c090fa63e291d30f9e424c34294d92ae20fa44e795c887d3424c35087c523a62f943e794d92552424c35086850cd61a7c960955323060fa4ab886c50d861f148e987ab04aa17dca0195472b9d57263d5869ca9b3424c36195ec898313042cc50938f8a474c5e581cf0cd658143e792a904161abc96082ad2ae2581c8ff87e513a6270c34687ab2be217dca508bd10c1e1834ae495db180e12842db94d91226223c849960917724f345715609839e0a741bd8bc1269e2b12849cfaf2106424c79b907908b21bdc6db9089885a4222b03d5d72c0b5694af65561897a5582b01c56b0b69545633984510835302e3ea87d30cea09bca8a8085038506860d0832297a3302c1548bd0a4ef073c93b56018dee159c9bc55ff8b0249ba93bc0970ada49daafec09725653b9e79b80c11dcd57e62028f50abef07a413c55e980a60802aa4c11b032955062c487a693871f3cafb86a11386074cafe95410252525caa4817f0d8a4bc2aa0cc032bd9270e601954103b657dc4e187c523a657a2aa0cc032bf20084aa055fd93861f148e98c032bee57a64e795e8abf7288c14e89cc939f273c14e8a24997b1f9c65e5589ab123262acfc7db256555263ea87d32b3e5522afcd5df013d57de60187c523a6274c4e18bcb03b65502afac94d2759577e0388254aa831f3c12a91972bda00ec094959f2b5d54f6a2d953d194d302e5e8829d181554f614e8bfaaa2f423caa0910697d719ac34549d586960cca4e1c7c523a6300c5f586a117ca073c4ea87e5012216dc48c88251386032c034825493871a8405480a7138657a29c2c1cf2a792f96244847d17ca0a7464552ab83a216da5f5c9d50fca300c04887d50fa61f148e989d3232e2fac04e809b03a6577c8a195c900d201bc012950902a24aaa5f5c7c523a657240e789d50fca300c2db9385122a246441a8825039e1f148e9809104aa57b403495d70196029c5e68ac517d6545c5e0538593aa16b46019384abe7128488253858f8a474c9c28c06abbf02748cb809b22861f543e995dea70b12849c255f18cd657be34485f6abdb095412680592b292ede49e8780975f2ebc1548bb6abbf577c9008253002e0602af5c255049a01bc10c49d598061f148e991ff13aa57a63e78255049a465c03795950f561a1434e55e7992e579614e8becaa0f541c2da55e3a4ae032aaf0d1430285577e04d92e324015776124814281e703cc2694c1b992212946474baf975e306aa1ac34b2869576e1b095d9821a0b72571cae3157b0a8455e55d78f961f3c1a595938576564c1984bd199820a845e848678e4a0c1c43355d58926122464a551380a6544a5d7c2a1175d574e3ef94b493ab28b414e89d4aba306b42e155cf937a0a745054bb7853a2edaae4c489092632e65f5829d192932c61f790ea980f573cae44c038d8656925e4cbc905420a746584bcb980e0aa45e54bc997920aa46014c0799720a7460351ffa3fe32fc14e8c08a3ff0aa48ff4bcb85422f2aae7c2a905422f0aae6c011003e027aae5cf4f07ea3d825eec29d17b950ae005942aab932f7c14e8c84989b1b5c62655c786c209e2aa1c7cb0f9e550aae2c3ed1be932f63ed8cbcab87421484c83ed20f54d3e2b7934e9c430d2c15d8e20850f0a1c12b8278ab831e7c6e855bf8c1a1a2aadec70b057e0b52a8ac0892a29231646283feab7700e401a8f7c98971f9c1c04ae195c2312c19e8cbcab730cec56955b7885a428a568c33b15a156cead9854cab6b1f943f38cb890cf1f9c43355b38a96130c2cc48578056215aad8c7cb04e20cc4a8a50dfa1be56c41fe83f11ded56c678083f321d1437e77d90df07ea4412ad7d497276556b6803827d1fe5545633a826ea94f529ca8a8efaab573bec86683fb220956a631483e0a28b006400a800b0412451403353b1aaaa4ec2236ca0b142e11b450955a78fce1fac67f4e87a1de433487f8e87220554060e59500ab4b181cab455a38aee158c69355958faa1f2c3e987c52b295686339841eab3f1f543e9959d80fe01f40e1559b8016003405b559980be0f920d3c723078a069c28855978ada2deaacad2050431483e0e9810d241e0644038806f02a2054c01281eb05a53a8e15d8ea32b2706d417f446f944a284c2378a16ab230fec75c558f836e0cd2127c635049d56361a291caab17047c18155898ac63242a6ec56d102d0d361a682c329b94e2e0f481e703d64e2aac3c6210cb945b68b694e0ab0b1314376558384663b32ac0c1c9067e255c4a69562aaff06bc28e557d85fe0bf40988214aaf71c5c9e855798e261d4aabbc57d0b8155d60aa834d2ae70aec198557183ce07ac17e556f92a6)) (q (ReplayFast.packedGroup 6 0x5b363fa9244ad9714dc26984cf0e624cbab64c4d91b6d37ee3028dfaaa37113cb5b5347aa364d1c28852c38ade0cfc96156c78ff2484215ac7e90b690ace10f82e103da0acc42485d1056949fe0e8927ead8b50dc666847d19895b0e1ba872f0fad5b0639087cf05ea07dc14952cb8cfe4b2ab5fc6a32ca95af615187eb1d9d19ee046867aad6f0194b5b56bb83b616fab5cc6510c9617da88ed11d04313d3e7a48f4f07da3d82b5bc63107c908a61149628ad6b1cd428f52b58bca177432f49498ec210140a58949256a4faab59c14925e64d969b293eaa80f180ca03538182924e0497956b18dce1b8c3eb49098e621f5c373852090eb183c8a5484d9d02459c05682908557242411a884d10ea0aaa457d4c9115e1252accccc71a0a0f1468851399d6e1894acc806522dd23a63ed876325e644e43c248af91d222bab57c6dd0db61f5aafac1cd0fce57d41c2455b8ec2156c3c052978546073423c9296822f041408b9242a4bf35bc19d8c709c9302ac92f4e459c9239140e156ad8c0e19629f0c72b0e5217da8ddc4910fd622a48dd93e0abdf1a04af756ab8ff647d235ec69308fe1af2b50c1cd2d415aa684a909b09be41eab53c12903b61cbc91f813f059e4f42b52c1cd01521fac349847f24b15a8e2c485bc8e9f1cb43a756a1a79e0342b4fc72f29c55a7615495f0ad37125c35087fd0da15a4e3f49692ad33105c23456978fc6124cb4989171232251c49a87412d2b1edc35f5693839e124c2db5691803e1082b47c51500c60f9ab46c72d0a3d5a2e265854c9d9f1a540538ecead133b6c82883fb20595a1eb3e8b35053a2d92b42c3e12b525a0e31687d6ad0352fc32c567f8c4e092a658d0db19623c0ab3ec2a905422ca2b3dd18705261ab4ad456798ff217020a9c10b01fe0ddc92181c302a64b8ab3bd3f5004a490c02c8292aceb2d9c1548ba8ace7079c14a567180220064039566f839a32eaaacc06f2ab151c628594710a0559b60e68382acd704340ca54db8c721a54a6d93e2acd31c84954486f8d2a0a1443796058fc65812a0ac5a306de1a6ca0a8284834f1a4c3f186390d7e24cc49c88fb034d43969e780ce9f033e0487284e7217d4fbe2f993ee834f23940d353ef8bea4fbc012405f80be1182b33c6df099959962f38658acc718e43a3489b8d26226ab30c5e72b31597e23f93f8a9b7536c35f405f87ce017c42e504d80b601ca7b7d04d206213847b7565d8cee106a0d0c8a1113a221444781a105e5581e3f1848d2c0d596e3f3931183a24c423b4c6510c961da2b2cc1db2caf1fe48b456558cae1fdc36856538c0a138406c940eaca3189432e543983be0884025943903d92a9e19d8aa6ac9b183c34556438736590a81ccb4b15560ce45ab4ae195522da419e8b4895ab2b54570502fa0aa40e41f6902eac1718f435d55b5a9b61d02841d0311e5a10b48204fdfa106582c83f83eb210d198e15086629da709a47ef46758cea3b4a65ec7e5197954663f195b4aa1f1db4a8c4ff58e663fd24b4c1db12d14b3e34d92ce8f571ccc3d5434d8ee60d322c3c76d0b0d12f639884bca9e31ce4a8753298c6253c2293c59f0a4d368e0f28da29d9f1244994405780b6015a617cecf185e593464b4c2f860a0c2c617564f860a30a2b26c30918292cf659e8c25984a0c241858c12984b30941828c86ac971154a4f56498d86587ab23c7a50f3e0b72b22cfe7043e3ee2b21c6290bed590686b8f5f085a43dab1fd02d20860fac81b563d848a21844505639ac722ab2b1dcc9518c20ce45825639969a0ce45ac563796e62dc42438b6aac6b4334b19c4371eb12f965f291e8ac6342e41fb90a2ac5f36dc86c562d80b6527a882cfc11fde088c882562b9eb243bc21690ccac533e8c82882231fad586e3079402a067016481955b3836a1522a6bc42b1ea14cf62b0856d1aad4b665df8bc706722b0a7efc15d13a93f4621a84372055310e7ce82231fa12d061838b4098333064182830b188518ae31582129f67098c4ea48158fd2205259ecb5716ea0c1c59e493b927657c27cbc2bb24513e4eb0d8b649da718aca6b4ecf970a2d641838b3e997724ec9454c1999760c2460c4b4396c62d0c1838ba49d9307440e58aa89d8f407480883fb1da524ee49d95b29d8736d4302803926793afe6da92d9299108b61218ec91d8e3afc1168ec29d933b2411c821f1d9d3b267648eec84873e4c121822b046e3e5a7c9cfdf1f2608bc7d94fdf847608847ef50338c560852764c2231d913ea67d486030c0a40ca76fd02d20a613ac7b54ec19dbe08e476046ff8daa1bfab13cedb1fae08847d15625a06e40b41f78edaac27584c8215623894a412ab10d0371db60fd4828522f8ada072c917561f8c425876303865cac372d4419c8ab6ac330c2c63c560d86725832a7cd4f917512d3e5b18ab506722d3a240d6190902123452f561994b6120c54b56179fb642641178ee8ac2b18fc31e8d32ac273b6c1fc902caaf31f143e7957881e71bac0795611a06e40b41f69050a4f31fac93c928c9a27155c689560f99fe0c1c611560d829236fab05d08307ee0fc483a47d58faa1f4cb04d3ab099d581ea8d863924cd581631c86beabe31fac1c249418c0a2502af6c72505e1572638982dcab671fac35e55a58e4e221417b5311a62220b2aa6d01920a21cfc82952718fd2) (q (ReplayFast.packedGroup 6 0x11ac46583f3008a1f0cb79876b8afa4e3c0d785be8bf311ac2fc88cb008a1f0caaa892907e61ff43fc876a9253179c2f583db2dfd1dae32c8928808b0fcc2d080450ed61fe43fe8d710916348a3b5c3f30d6b11aca77404587e6232c2fc8eaf0b4616842358d7314ae1bdc35a85bd22d215fc0d88d49008a217235aceaf14ae1bdc1f985a10ffa1fcc35a8d24808b01143b54a5788d60fcc46585a30b42295c69c857d0b7a1ff46a2848b1a0d295e1f988cb0bf211ac688857d14ae16f49b587fd283134461f9846b0b423444a7787fd2dd935ce39d83f311963abc2d0846b0f8a16f42bf857d2ba239ec35096ed0d6b1bdc2458d72808b135c1e080450d6a3a9c2998dd909c63a6a6c1c15b00491dae73984df09ca3a6c2998ea6898b1fbc3a943f38bf2168c2ce876b19b6360cafd94031d060fcc6ce4133898a04ca6c1d3dd1b0504ce3988132a7bb0004b824d838b3a168c3b58cdb0bf20f94a6a97028ed7232c2fc8eaf0b36167423593dd073e375425d84c51b0628f4672948d2dfe144c1ed96e30bee105442e81c10fae1dacb80ccf9091633323b5c59b0b3a1dac3fb8cfd0dee33eab7fd48d08c2119c20a81bd2d6a17da6c1d3dd1196375425d85f91b060ee4afdce7307d63a0a6c1d3dd1196375426284bb073e17e42ce83db1b0610541dc85f72e02296a6c1cdd527ba232c25d85f9077224a423584651baa0f6c9ee851311960e7c2fc859b0b3a360c73983f91b3a5c1c42e81b12e125c2ca668e272bf65b8cb7f87d6ae171fdc32b87d72ce25b8ab84c59d0cb2389c9da8bcaae0f1f1435087532ad14f769ee8dd4ae0b189475557038016452cb77ce7307f23672a45c1b5037a522c2a653dd919611acb7296ef0f9e1f2c22c93dd0a395c0653d83a31ce55bbe09596eeadff17e43648658addf11acb7283db0736232c2fc859d0a3a1f24398845b10ba10542fb8a3d125211acb7285f90a3a232c20a839b0b3a5bbc1d7445b836e116c2a656e58a3614640de87cf08cd352e2cf859d0b46352c35095691d55232eb7e88cb1a13167c2d08d08aaff595c396957e9197232cb7291daa5cf4b9c1c056e588d61f0ca7756a3a6820e02b48d6910bed35ee2358d298fe653ba684cd1d090a33aa52bc7f32d45232eb7e859f11961ff4694492980023aaa465c8cb2dfa5bfc23585c5073e17e42cf859b0b4216f494f91692d46153c69481b31af6342435096b110ba119c2428d1d14ae144c1ed89290fad35ee2d1859f034a1ebc66c8c8119ee332c57886a1067e025c42e8dbf0cf60a749308bda9197167c2358eaf2dfa232ca7747698d421da43eb4d098b46167c2428d089a5334a4b808cf29a5312142488d2891971fe43fe87f311965b942488d7aadcb5b9467156ff88d606c48b48d7d8ffa5bfa6bdcd7b0dee35f2b7fc59f2dfe1244b80c48b19955bfe2cf8cf3090a34a2b7ec59d2df7167c67896f98b3a167c2428d26adef06f429056f5836e15329afc46108c61f2c9af53698a8a151c3e59368ade717e41dc52cd82c24b32b78ca3d2ddf121452d4e7b8b46168473d550f8fe6543ab76c48b1aa957466918d250dee3442013c5a30b3e009aa87c57f2ba2543ab75ccdf0dee3382aa1d54308c15b962488d58adc71dc43ba85f6adbf1a8442e52558c06136c3bf86fea33b01141e04e7b9a72351c37b8d489bab16842ce8d1f090a33b26e6ccf11a9f349c2418d749a9b022c21048e78f9e116429048cb99c633dc37b8cf48903120451e43af8c461cc42fb40279a9a1bdc6a740018002009c2fc91711b85009e00080270bf2500a013c0010bf20ef4b7280011d5e0ebc46584d71b3a3a9c6f884ed1c9e009c74d48cba5460002456c33f25d90ebe2a78435075e4a8a35ac4e91bb10ebe1d78504892b19bc2fb43af8b3e1684b71402791e65b82000d6e51ce63abc2fd80011d1e0ebc21984311b86020c013849509d600047478083004e19bc75391a71ba9125624a8e7b1be5125633794251cf637b2013c5fb24aa009c01c80371be623246e443af9d5e0004747866f119600e401985fb0b4616746ef8dab0d6a125447388ad075e5b7c26f94251bd9232e75785fb0b4616741d988ad11ce373424a40018bf6168c2ce8425233a09d400083b3115622b48ad88e72dd2125435a8dfe800310942d1859f0b3a000401c840d1bbe232c35a88e7092946762fd84251b8600ccb6b919d07655ba62d1859f00f619a420956e58bf20fdc1fe8e73280636722fcc60f0bf11d3e3fc874eadc7332425d8cca915f1604a5645f99ce65b8c2fc88af08623a9ab6fd4c9075e13946f948afadbe37c44578dcd8d6a389a2fccdf11d5e5b7cb7296e9084a17e401c92550bbe177473d84eb1b8637346ea56e98bf200e4b7483b2adcb17e4b6f803924aa177c21983b3115622d4062915b10a65b5c70d89371c465b946e756d78b46167cb6b4dd59ba650946ea56e9916a214c6da56e789ca3a9a906c4f12419373626b84e51d4e3a6c6e68e8eadcb13c46e656e38c0e3aaa92ac4df076a4954b70c59f0b421b5425856df8c0e5b7673983f71d555b6e0418024adb301f4041885c87a3168c2d083d0a99f08e4a6756d780f21032b6ac21b00e515e60b485788967167c2d080d909652436206915b12195b4e0748024ada31ff42de56cf8e5a476a457c5a30b3a22ba15bc6d9056d) (ReplayFast.packedGroup 6 0x374400041a988b201143e1846b03521c7468441a98b3e16842ce8d67090606a4620919101e6460a241c59d0b3e11ac022859b19e2120c5478a910b42359c39d87c50f860004095932f23b60f6c1ee93ff09e612fcab0813f02825b7495a81b100e2217420c8024835316742cf859b035233c41838783196506a62cf859d12ba06a46784783808a167c2ce87ff1a9d06a62cd87b912ba011400086ef0f6a167c0d487af0b3a353c3f887ff1af21e0c65947b980021bbc3dc87af0e851e0e3e08943128a220449e8783066e0cfc19d8b1d18e64484aba82ad297631024aecd7d0089166e22c804508d6166c022859f0b3a35dc3fb8dcc8b37166c3e1871d8256076cb5d813f241a476a2cdc59f0b4216746b387f91ad11166022871d10021fcc3fc859b00021b843e186ef0f6a167c0cf87af0b4211ac22c8d6b195a35a4b5d854f12ba239c18392c1187925762cf85a1066e0cfc19d8b19224231ba473c78525ca312a38ec59d2df6166e00086df008a1f143e0846b08b6166c38e8d2311ce01143e080010dbe166c2a481b50f8616842ce851d1a3d239e022846b0f82000436f859b119715240d685be8e3b1c34000459b80021c3402280010f2e1ed40cf87af0b42167422c859b0b321ad46b78d530dde1fdc3ff8d6d195e0d3492f8d7112ba229c62583070f5630fa382d2e50705116e230845b10b91ad62ef8db88b37011400087970bbe17b43fe868a88bb025c6df4459808a000436f87c323b50fceb7b8466808b000423580450d6a35d422e871d0dbe1b6c22c83f3291614721f9c0010bbe167c2cd859d1aae33c427c870507e65b7431a8d4a88b3000438e86df1aea166c23583f308b25b9238ec0011196120c35a80450b3a1c7467248cb88d635d44658a7b0d6a166c2ce96f111cd29ee1cf839d0736550a473d48d12525bfcb7185f7082a21740e08d110fad232e35a96fc89070004308848288bb167422e86b52df511766ba86b5008a00042ce846b08ba4da49af839f0dbe12ec28983db14f633944658cd510b9232e00086a52c86232c241c6092db911766ba86b5008a00042cd859d090606dc0e0845d2d5e33543e487350a9212ec53d8d24890735d435a80010b3a11ac24188e70dba5bc469248e78b3600046ba88e708d6120c35a80450b3a12546c28a7a91cf1b7c2a481b50372239cb574d859aea00042cd84bb0a9206d40dc88e72d5e18346ba846b090610541ce86b50b3a5bc42fb4d758d6a37526a2d6e30bee10542a54a89860e5602022c46b29de351439d804509ae00042cf85a10b3a359c5448d751b0a2c6c6c08df78dba1b7ca574d858b4216746b784d70b3615d46c28dd10d425abc6c0c60d0e3d35d60228a891a8a1cec26b800128a216642ce85a10b360d346e886a106c25abc6c0837124be32ba544c045000211ac6fb879f0b3e16742d08d670eda2a1c54484d70b3635d420a8d1f1cf62c6c2b98e5f253e4f54927529f9cbe167c2ce85a11ace1db426b84d10a820cc4927cc7106720e246574e7b8eda18340ab91410dbe512c2fb948d032206c40d9968308cd37de3d080009aeb548436f93689ae705843bc83309a8b1ad42d080450b3a351458d948f00021c4c6b785751ae635d419f9245195d35d602286b5291e16742d08d45163600043898d6f0aea35cc26b85991cbd35ce2d0859d00021c4c6b786ef0f6a06940cf87af066e1e144ad895d1072229c0ba8d7306aa32ba6b9c0c52601351635a859d008a1684a478a871512000438987150e0e5aaca468caf1a8a0d8472e4d718f0a15c468f4d458b4216745438a890b3e359c19b925f23da09ac9f0875888bf1894a1140458b3a167c22f804519e2117cb7c8045808a06c4a82445f808a06c42359169008a07042cd800108be5abc2ce846b19aa3444230839d2de21dacb7f4d25892a0002691c0011d4e10c421a8e731b8618449274d118f92144c22d4cd5838206f42cd846b0fae33541cd83db00021674b78860d2dc53356290853f08c1117e02281bd0f9e117c28f4a47aa3a1d02465c611078200442fb45f98c121c7a241c6a907b6119a022c0010b46167c2d0859d08d601142fc87cf0d421ab446586d30dc21b7cb72851d08b206d40d7916919e235d42418e8f1d3638dc07084b911de2334b74840d2dae383403a95b11b85232e3e795550002232c306948c8bf30114000859b08d6217423383f307b617e2465c59f0b3a11aca778a8e915b18441dc45f9873a0004306866f2d2112561ce860d0929011626b80010b36167423585f910ba119c1ce841507b61dac1dc804507e617dc90a81e7052a22b47018df71196273413e8e16919716f4299957f28a122b63da819f0b3a11ac1d18431147a17142de929f0afe26ec504897d148e0a7445643f3ad5e1b7c66a404588d6119c1ed885d082a0e74000859b0b3a232c1f985f7008a335636d81bf0a390fce2ce83f314b6295e0ed933891970e7436f85330bee16f452d476b8c1a00022fcc0010c1a0004235876b0dbe1f3caaa86a50d5217e42fb476b8f9e5b9428e8459291517e6350846b0bf216f42bf8bea8bf31a842ce848087e7297c2488a32808b5b8c3eb885d0e6210542fb400187e611aca77846b11960fcc02287c30ed617e43f987fd0ff2000475785a314ae3354b758eab2bf6537cb774cd599aa34fc2418d0494af))))) (q (q (q (ReplayFast.packedGroup 6 0x381629c965c9bdf092492e923f0cbd375e718844f2296002c006943b07c9370636f853309a5366e10182929b231cbc95447c7857648fa2e3c7232cc513d6b5c8e7c87bb071c04b930685670ce4946422182920cf40ba41798ac605e20f0c6a107ba119a0e0c1cb0aae0ad4482852e81ab0a9c1548b68805f01240df81c1036606e40f08e35283a3a640178ea501aa396c1108dd7059e37bc7228ead043e495430182619c0a24fa110cdef03c238d4a0e8e99005e3a9426e80d51cb605ac06c8049037e07040d981b9006a03f48bb884f1c8a087c9f640d58372078471a941d005e3a940d98e99009206fc0e082cd059637bc7568dd71c8a180c26d80d4805f078471a941d1d3201240df81c1036606e41108ead005e396c1658def1bae391430184e301ab036410f940e805f00bc06a946b1ce100be1108ead03c238d4a0e8e9901aa39c46e094331bae00bc7509177109e24746f7422183c238d406a8e7106e60dd437082c9001e3ac20f0c22103c20ab4169422181aa39c427f81e1055a0b520fec07902da10bc04c41e19bde01240d981b9037e07040f08e45043e0b841688ead0c06035473881ef109221ec43b947b000a03841008e990c3613d475494010285078613b8dc11bae37bc01a80d51ce201240f0803f1b36012c110804904e6382c2e38e2483c3035443a8e7081ab37bc06a80390f8e078471a82d11bae035c1398e0b009206fc0e081b30372389410e827d03fa0b8472240d58f8e37bc0f08e350072181402481f706e60ddc72d8e850566364406a8e0b0ce209bc00680151c4a03140608e931b36255471e40d583ea212443b915300ee0c5c1308e1323ae174474c8e8d05721b7c277853301aa134a159cdef03c238d472d8039009206fc0e081b303720aca742cdef03c238d472d87c7007201240df81c1036606e43cf8d910567370413a8e0b062e0acc7224d919d4a37bc3e380390c0a1f340dc843703ea5b24a6288511d32375c40d93ff28d2152ca1f8e0a8f8f37bc0f08ead0f8e0b540f08e351d5a00e43028049037e07040d981b904e6382c0fa884910ee3914170821f28f6389400285c692ab181c365868a8f8f37bc6e087c704ee396a3e3c2751c16078471a86d70072181448e83171092213c7099153125e3a648eb8e8d0cde45fca12921528b23a920f0d41d1d32364475686d509be0e840f080390f8e1f444aa94630bce1d4c6db9407086650bc1a18e9292ab507474c8d911d5a25546eb4d91a83a3a641d081e10c0a1bbc1678dd71b2213841668e851cb5497e8a988491b69493e29993fe9c5b0104716521589be139474c85331d4916a62d49320a37f179c2ef865ea2434c6c16450898fba46fa83bc2a908fe32ea5f2c68917c914c62028767029e4b4c2988907033a238c2244f37869609e279ac149063d3ac627c92ee9bab13646ea4e7b869652da6eac60527ad373606c8e850b963ac2069c03d2da50336066819d01a536fe3f188a11146251c49a96950e8d36e60da83309b0b1f840a585631b7d360e054965e9afb154c20285318b6a24142984d7786724a340a4939c9aeb1ec419147fb8ff649126b8c0a7019d35b63ff92449ad7122493b4d6985460c2c4164d57854e07e4053869512ce4b5c0684d4f8e2604826a5c72f0ead351e15086950fd25a4c2499266941f284c50780249a4b18ec12242b781c20ada691c5ff03dd25163378420852f0a5c4a24d1188ee1a4c4704d098c9e19542fb4ce58f92148266accad1e663cdc2128f34995b32b483c842920ed32b62199088916f22dc860465b8bd6178c32d4c9d8be2178c3454c738bde17843454c6f8bca177432c4c4183d259ca61fc3610c8d30f69bd932929e130ce1bb87fd0d461f5a58cc72f05fd2a6615e82fa94f74cc40c6495d867a311a262c7130989251618281f91f9d24a657e8d1b0ade34522e3c27d0b8d239e30194050dfd232e24382b4916f43ac26f90e2915f1b5425b48818c1e50622e3c07703ff22042e485c703fe097a440d129103221242e6915304bd206640c912890cf15bc0e593788f735a4c45b969c8f07055c0eb858103211dae05388428e3b1cb428c459b86ee1aac3eb445b8d3a1b4222cc1cb2505011631283e080030114000845b026713e44564045808a168c2cf84590266336222dc46b2d76116a099c76b08d6116c00081330bce166a099c46b08b622bc38e85c5008a00043da85a3033e1ebc2d087830dba1b7c0998c9d16161ee42be88ca8f73352469c86ef0aea0cfcb2c8d470f56239c1838c3282670114099478388d6116c2cd80008e3b1fcc2bf85bc8b37076c8b485bf2cae1e5c2be871e8907057c6c1448180765b6a22dc59d008a168ca4d8cda88b30114b7796dd29be57ea0d4d3670f090116000860d0906167402294992e010116240846b008a1f0c2cd9555035224a424184590f8a1f04000819f0b3a1fdc3ff871d097652cc9ac938f08b606d420a92150a9217dc27c81eb1532288c51e89ed2dba0cd4a63863510cd120623580450f86166caaa81a91252120c22c87c50f8200042ce84810fe21c7454d84bb0bee105422d448188d601143e1859b2aaa06a4494848308b200042ce84810bee10549b58797293233f238ec7f70fe21c7a2cdcdd5090706a402287f30ffa000423584830afa4dac20a95be890701143f987fd0ff2) (ReplayFast.packedGroup 6 0x11fc05480210732004c4bd809f0ada025ca8394b51e8e432e1f78a0aa187285c514847f093631cc509802100260e74950950f12f6027c51080972bf142fe2c089c89f032a1450e4f7b867a4fc27a1c06b141526ae35689aa94b327d43b092cd1441280600d85e92c521d5c397821691fb0f1447e92c893570e6c1ce80b508d1263e4c589ab131e29645004a9187320e7c53f4a0193920434ab781b71502280252cc68714b22a16396955495030e6c1ce86a108d1296652c85f30bc20e641cf871f14ff442c86b84df222529de1cd839f14db04ac28d4a6787320e7c88590d709c23e3252cc9c914b22a442ac8a5c94b327242b2855114b129363508460931f262c4d58995131e15944c3498f8732435c1d18986931726ac1cd8b6313164f944c7498b92fe1ff4010839900260e6c1ce81db0b86125c4c3809f13160e8c1e28f43218610bc85e4a0187320e7c50083a3149a299c5368a690ab2129486a4a6787460e641ce83c521962a12526c39907360e7c86190bf09ba3dea500c39907360e7c52c8a4d14aa12941e28f809393055c9ba49ab931a59acab7815714f2055450081b7028e26ac53e8a7714321fb40e887671392299c23e8d7d14a127261cd839d08d21ab435089c914fe44dc5284a77a63255bc0db89ab14fa055c53c839b073a29dc2318a67278a294253bca7f2ade06dc4d58a7d02ae29e41cd839d14a2127489b94c4935755bc0488155140206dc0d6839b23962864978846b2b364f94b3c8a771502048c3f389e913560cec9438a82935753f495e92bb27f227241518a7f22de080c4d552f1a9fa0e6c1ce92a125e2118c5418a7f14ce0cecb2f559b828e07340aa8a0106d606dca7e815714f2167c048884305522d8c53f54fd87360e7405380a929f9446e05a911aaadf074c0868190aa130aec58c54fd94ce531688d89c8a93f1d8493487db0dee240cab7415182a204140c8547b890e2052a34d5a11701516689d9372a88353f416e4ead8546323272dc5751605364e19d9600837f06fc02d8d9326e649843188e5b00e600f41338ead04e6183416e4d93837e510402d92372d6e364c0db81b106ee49ac01e93a085b709cc16d53a1825604fa79bd46917053b26a4c96369b274dcca4f8292987f1f5c29f8b26967358bc7e54b338f321e3c3eb47698c1a516212dc715024107060a481c0837f06fc12d929f1799096e0df932904b608a227ac44f1d01113615182991789096e01794df0c4a5314b389441073648cc36586070d9254143b491892e16523c9d08b32837f096ca419687298a1fdca82805b00e600ec006967128820e6c33f81bf1b26191c3eb877309e906fe02d8073007a11340d981bf027d113612d94832d0e1a1c33f94c50fee5414b3894410fae0d2c599844d0c4a1d5a599d1d10ef6508c37396ce84b7096c59b829d253e2d9a593d6b109a5096e03483c3253e30fc12d8b2716652cbe5ab829d16552c9e76487e52d0e1a1c59c948b091215ac2da8919104a3cdc5978b2706f651ea593c4890fca2c9aa3dc8a928f52cbe2b58ec90fca12242da891f114e245449e8b2f0f153cde5ab88a916552cbe2448ec90fca231439f84b5164f2ca455480a7012e5422226c685298a0e6ca1192cb2dc616a2195c6d10c4a48ca12dd29f187e5a1ca62805b00e600fc01e803b001e0034a2083c303b61ff4ae886250c5a1b443438497167248dcacd87db0b82476c2a7832b22a20dcc738825b1b260cdc593948b165e4fc404b842d12b62a8c472844c865706e429b87d702c60cac79b4c3f80b601cc01e803b001a074c9d18c3e96c71ff49374b3396660a745b155d1a6725352593cb49053a2c9aad8c18d02aa191aad0caad2a522e1aabac62d0e72508aaa1d0cd220e13ac7c3553786764fc2587c5530ada159458755218ae20e8c867551d8ade072c95355058c5a1cb4a1154f78a6a1deaa63c56b0aca2e52284c53f0a115316350962ca6df00bc9b754bb85920b4aa47c66b0cda1f5a93ad2752c6a10d47a4548b96b20a745964b2f965e0a745ad4b3996720a745b45487933e0a744cd547baa522a8a1c8c5db072151a635882a9256933061518cc0a8c7098c79b5459a3d217dc3388290a87f0d840ca542f8fde1d5aa07d3732b42503a95ad2b516b12b1614e8ac4a83b06c43e28290a81f459c14754059f723f1c2708f669d6302bc758470f8e061c3c2fb54019f961cfc7e653ff820204fa9eec7c30a394e769ce9674a7af074c0a9813ea73b0a9c1518cbea6ff06c409f536ba6d62e429bcc94f08c94dae1518ca6a6d30a9c1548b5ca6cf0a8459b4f639eba137c7b1535f85320a8c5e353218b32165429985069c6b17b471a4bcd854e0a645e652d7854e289a95ac2a719292f361518bcca53f0d549ec42bd857a4642941d48705a547be1ab91eea4ef3f6c13e8ffa9d5b0e6c0f386311d5a44ea92ac9411f61485692a9214a4eb10c4b1952678d460b1a92ecfcd1f6e0b447b35255884a10b47ac5215a1de10cc7a94ff58f861f3c3684eb188322172756cff50bed3aa630294449d4b1e7cadf4e99847e08c47e54e938ff21cb43ab4e8d815249d49bf96929d0b072c2ab85b483831d9c0e047698fde1da272dc12929ed391639c95369c6b099c8a74dc189de3702718c6770a721082328c65127c1389604384530839382e2f385df0cb1)) (q (ReplayFast.packedGroup 6 0x27d47cb89de8c3b284c04b897a88db11b40e78093137211bc514869513a649c2237c1c50d0e28c20c4c1890a0d11b6235849308fa28a42d78a16838b205c514861d038a11ac2d7846e838b18745128a130ad6205c51487df08da25ec4068093137207144e48a2111aa244c48a88dd127a4c7c3c38a17066e2a0450581b703624ebc4c745af87360e7452641c58efa18740e285230b22284c236897b11aa046c2d748d58c3a51f451245af8c3a28942b587df101a0e641cf8915127a55943c041c58c3a2894509856b0fbe11b44bd880d073a0e7c51092cd0b0a28640e285b5254e245419b893d0f021bbc2d7818705b916be04980210c8d071630e8a250ad61f7c40681c5141616bc48a88d7127a54fc3c3809108da25ec0ab8337021a063240bc61d144a23542a7881691ab1874512846d12f627245108555102f024c4dc86950d62274c0e7849310291876236897b217e288450988170b16286446a86c1142e101430e48d58efa31ca40bc46d12f61df45b18c72888f047c223480d873a0e7c3b18a588de715bc0e587df24d22414928446d873e0e74379877d18e61b0450b846d259a27d404989b90156284c2bb81c7012e11cc21c8833106e237441288d9259e032c865843e8de71df46398a130aee024c4dc839b073a289437987df03961a8454084610142025c24486cb2732541c14c806904aa2682379ca2503961f7c5098577012626e41ce839f142e11bc2da8913122a237449e931f14424b347bd89f488db28845098577012626e422084052366241c471846d263d1b061cd839d0d42125c230461d94260e641ce861d141519062bf82aa8c3b0e8c864452d8fc614b22d3c825123216d2296c0a908fe1a4c153863b24b1024e94f8092888f0e6c1cf851a888b0e741cf89f9259a28ea21ec399073e444488684d921b10aae1ce839f1d3905363499270812b02542ba856f14f902564c685671329024e04986a32185024e4d58a17073a0e7c509809513ea4b34510840501260aac04b897b06a24352049c9ab142e430c0498a25012a27d40a68a13073e0e749668a21080a00841cc80130736027c95c858b18ee06f450c87c90a42287425290c70746282a155c39d1ea50536509839f073a4b34510840508e605341558f51087a282a155c02100262d8c04f414d8122025c4bd81d723e102560498a25218602540a68a31055625ec3fe8367100a262a21ec39907360e747a68f450d960fb47ab42ab94161ff450980210732004c0b28097013e54944b48a18829b02540498a251356285c50990c30042004c1ce876316c625ec04f81c7012e15dc19e84391eaa20cc202888f0d824dd45104095812628944d58a1714260e641cd839d073e05345188095038e25ec85f858b144228645058405074642f41e28a6d1439053650980210732004c1ce858d0afe16244bd809f144228645058097080a0e8c7a240958a9e0dac4d58a1708e602a42d1839b073a0e7c3b1809512f6025c0a4833d2d6610e412b8833106e223c4818811104a4b4c08f80cb14421b04147854d0f92148450e812313be080c7a189a0812b153c1b589ab142e11cc05485a307360e7c85f8a21080a4b4c0a7890712162104471811f088e282c28d83c51439024e4d58a17142611cc1ce839f039e0aac2a7809314424b344fa814d14621f7c3b185b5122a20d449e8095145a10e44bd858514321bdc3c04439812e088204ac0951356285c21c84450b5a284c23990c30036004c1cd843d0cae282c24c89a100e601ac77a443da18602544d58a17087211143db82ab0a9e284c23981cf029a28c43ef85b5122a24f448b88fb073e0e740498a21259a27d421e89df258a3e0221ec72f087910e6155854f1356285c5098473039e053451887df0b6a244c1cf839d0126288496689f50152168cae993fb087228741e28a0a887b1fdc3b187810dde1d4221cc7212aa905361cf839d0126288496689f506d6169c155854f039e26ac50b8a1308e6430c05485a306ee1fc48a0876d12f61f5c2a68097029206b40da814d145a1f94a838817075b01a48e7414dad861cb44ef8a1d0246480c2d840958556153c0e789ab142e284c23980a9012a1eb422488dd122616c204ac9ab142e284c23982ab0a9e02a40e788d5012a10ec2da9507122623748659492812b26ac50b80a9142611cc0e782ab0a9e23540498a21218625b41ce839f012e25ec2c385851ca228c450c875b0fbe16d4489891511ba24f4a4984490c3a1a5c358838f073a0e7c21c878107460eb426f86f70de6176487689270d96190487a40938556153c0e785ad1356285c5098473218602a44b6838f0a46101446a843d0872024c04a8687146216443ef93c70ec2135c48989151afa2374481893d029a524c224852d0f02187434b86d50c022114459880d07920ed246ac8d511b2237448c941708910aae4d58a171426430c0108013073a44dc155809f139228842a9840521ed0aae4d58a1708e61ac413d8399073a1b2c81492a11442154c2028f5521fa0aac7df52a1873a0e7c96689c926ea15144fa897b036e1db49318a3104ae225a89bca1308e60084009839d278a28844e4897b013e54c286ac26304f1430e51489ab142e1a4c23f8a132186289424e87e921aa31cc4d58a17073e450499a8a2113ea14c62a98530a1ab1fa40e78a130d26) (q (ReplayFast.packedGroup 6 0xec4455915b0887508413a8f988767008400988c886870e7c7e3839d1f7a2654a2688af1f560b3c7e641fd88c60794787839f1f8e1114010839900263d9ca0280d9076222d44188d8f01f90796231839f1f8e0e747de8445073200cc21681e51ece501406c8e4b076107961ce84631f7a11142168033073e3f1c22181e5076222ac45a88eb103a0d0c7e481fd289a3edc1658faa868700cc1ce8fbd085a0ec4458892f073e3f1c2f483b31f9a180436a86fd0e763ec41a19400876713f452841e581ee0e742318fbd00f21114216803307363eec1cf8fc7088617bc1c783992412137c7e48fcd24ba0b3c7d581e50db203842d783b3115622d443b8803103a0ae415b805301320b7c7ca8339012644ba2d7c5fd1f961e7c4aa4463888611141cc839d073e3b0c6da84d710a2212c459914d299223542319641101a0e7430285f30bde1e7ca28895518e61cec3fb88b70d62192410d82351401118e46a8db51096453426b85f3004217bc009839b073e027c231846d14ce1e7ca2889550e7616bc27090e3209651dc88645af9ed63e0ca3b8f8e88c70d8446a80390c0a0e7c0c390b722162a44167906104ea384c18b9006888711141ce84431d8636d442888b32992235490a84630b5e061c881842521ed16be1ce92150042004c04f4463873e118c212896d21fd118e1ce839f21e613847c2444387363eec1ce8fbd1f82110c51b839b073a26ac2d7846108c61f140d88fa32332274a4b6c4e11f0d22de87c8817885a3d82222c399205a0e6483d8a35073211142ea836104ee553c4bf45d58732262c85144458bc217bc1cc8d8b18e6428cb66896c861f205c51a8399073622f418785e90686529a187c73b116e11142ea83991f7241ec125898d21460e642228ef3005622dc10d81ed109e222c4c78093061e0b7c897498f916e086c1cc84451de600ac0f6884922a60e7486485d501820a747a481e304e23ffa45bc399088a3bcc2ea88b704663ee245bc9a9102f0e641cd8817294e22f4365839b0732205c45e94a70baa52ac250849b03ba26ac4e9481787321114779839d219217540108013018e03048668f49013e205c4d589bd2b9e0a84a9a8a42902f28dc24c8405217e28ea222c5d5116e111404981c5137a0a849f98a42888b22dc51a88b7088a25fc4c78339102e27e24c7c98f00420e64009839d1371205e45b8445131e0de42ea80210026027c86a95ce888b11141bc88b70baa0e742c39287147628fc3f681d10aa649444898903102e27e499a95ce902f4b4c51b89ab2b9d11164c789a1043622dc52489df13ea111451d833b1392153c40b49f5916e29244ef898f1342086c1bc85d50abe205c19d89f92b9e0e741cf89ab18ee28dc3e484052aaa43cc7de8a39094a3aa240bc399073a0e7c7db90ab216a42dc3028817030e51142708f7893bf263c45b80210732004c1ce897f067e26e6855809f102d26561ce839f1f7a14947e3498f916e263c1b0897e931f0084009839d02ca26e44c7809f132926e60b289a1043622dc2ea802100260e7c04f80c11e1e3d743029445134713847b182d11e0d268645b85d50546268a4cacef9085a3ae24c7c8b71469263619b837b0ff607124c5cd6d12db0dec0e248b787320e6ca76860512da22dc45e94a70baa17a41cf898b1dfe3ba411891291092213c43b892f11160adc770898f073e3bfc2ea830f06f63bc416582cd08da5194781498b87320e6ca76860512da22dc45e94a70baa0fbc11990850d9644a4a55884f0e76222c18848b785be0e6c1cc88bd294e175400d85e9073e2634a76896d0c0a26541f7823321c6416c4c586cb22521b6410c94ab109e024c39d892f210a0dec85396531f060b4445b86fd21d526561cc839b29da18144b6898d05be175400d85e9073e3bfc77086d9132a085c10c821b012644a4774837b060e213c7789653125e3af41688e691e0526561cf8eff01c21b641ce8ef907363bdc0ef85d50bde0e3c4838ecd2252014c424880310f621dc03d807922f60ae47688eb904f60c54a21498d87320e6c4c694ec931f1cec1a1498d807218141cf898d07de3bfc1cd8399117a529c2ea85ef1dd208c4894884f125e263c1678f0309be1bfc3be8954931f17544c683ef1dd208c41cf8eff2ca63af24c6c2df07360e642ea801b0bd20e7c77b90e329da08cc4c58219210a024c1bd90a72ca60b2c7c1498b87360e6445e94a70bc217a4365824b0cb925ee15d82fd05f61f246dc496d805a00e476245d58baa3e8a493c42d1e51175676d839907365894493821b205a00b481b86050ba9249e4d18fa3046e4062483d413043a560a482c605225123561ce839f08561364879480d9ec610b440690fa90871c84391955514a9205eadb8f3e901b0e641ce839f2192137c879461d8f921f043a9446f8c3e57a2236c399073e111e91c90db1f22138488741c5838a28c42368a25088e00840099287013d111e0e28a3108da2894223846f0b1a1872237c09308de274c1cc839d1019111e0e28a3108da28943208a21012611bc4e9839d073e111c79185251e4d20368148a12888f11b45128447012611bc4e98f2a888f071451886411442167c049846f13a628a44dc80a706de153c2c68589142625ec50c848b038e052c0678843103e208422391b7120620d450e91c902ea20240918257066e) (ReplayFast.packedGroup 6 0x4e9c85d42e991d601ec2e9838f0e4e0ba425c8a8d0a56102c2ad880322ea256a155c7212aaa29544218727062109763908843098a29820e2c6650cce153c4af8925127a21943c3923d038a29743208a77224507d61d18409096d071614e89d9135629d42038a64812701440f280fd003617842f48093038a0c4c186948303b21c9416f919912be08643fa87ff127a19643c3824d136507963ec837f23a6071207dc01b00260a7403981c5049a520c0ec94cd295501ee2d0859f097101461b683690619013e0bb81c72bc5002604a854f00060e3c1cc839b073a0e7c7398e6f218243248698fb901f6135c0f280f7001214ac25284ab095a0aac7a4803100f2097413781f500f641ec028804f10a2102440d8099038e2044419902d02e603f619b80fc84bb0c3c2f985e1073217a42ff860321b2436c167945120b237bc542874b20f63f9c17e82e113d501ee01881df04de07d41e793b880130e647dc839f21a60e74864839b218209741558f49006200242e485cd0ba207d4424915911d612e400283d9080e29dc52a400987323ee407d81e505563d24018807b03be0e7c869839d21920e6c8608003071e002407084af20b20b3c86d860303ea21248ad85d9078e104a155c39904ee41ec81680fd2145097604a81e500f60e647dc80fb09ae077c1cf90d3073a43241cd90c100060c3c2f985e1071e17a41e583c5079a12a425382ab0826234c468888d108a17fc30190d921b60b3c6f7945120b241ec7f3873b04b90aae1cc839d21920e3c2e4866904de0aaa0f2c3991f72077c1cf90d3073a43241cd90c100060e3cadd8f7d01b201ec0f280090b9217440fa884911d6118c40141e58be6025407d84d708da0e64a288a850f3e0e7c86985e10bde148c25281e514d21a2c360859083cb0e641ce90c9080a2952004c1df03ca0f241e28009100623d4424839683cb077c20981e511a6233c1e6885311e20e5e70884b880f70e641ce807b2191079600488d3082503ee1cc843d21b607941568fb9012a000c18785f30bc217a41d585ff21b203ec27e8def28a23f9c3a5907b05fa0b844f440fb873e0e6486980e103be56ec7be8397105603ea1cbc39f0732434c07086d9073a43241cd90c1071e23ac1cb83cd100601ee03d83a887570e7c1cc90d303ca038436c8fb903be0e74864839b2182000c1c784432b7607d442488eb1b4a0e5c1e583cd07561762221c399087a436c04a85f309fa41ec16890a3205a2634a28443d873207941568fb9061e17842f4860320f610f40f782392c8a37bc86c443d873e0e6486986d9055a0c3c2f085e91092213c43b892f056e398c17090d91bde3f9a137c1df088507961cc838f00060e6c860839d21920e7c8698fb920b2079486d843d04de3df2221c03100f24c22137c39f0732434c36a8603059641ec13786fd127e214c22181ee84df0e6439d873f21b209bca55443d8daa180c0ef8035126e0364424885311d60e5c25b83cb079a211c1d5c40b100507961cc8fb9059e56ec7be82cd20f6428c21e81e5075510f61cc839f21a60364a0f43ab873217a42ff90d92d5a09be2ea902c83cb2634816409580060c3c00d839900260e741cf826f00e6086c04a90c921a63ee42928445073e0e64869839b2182004c00d830f00e6086c26d84dd21b63df489982cf20b20eac2ff90d904923f9c0f282e110b221f415b43ab873e0e64869801b00260c3c03984db21b613747be82cf20b20384899839d2192149410d83ab00623d240ef839f0732434c1ce90c90a4a0e6c860838f0db207bc424885311d612e41e588470cd209d47ff43ab8036004c187839f0732434c1cd90c100e6086c894884910f623ac0f28fe7049210f430c82cf20b21b6407083ab08c70f3425c43ab83be0e7c1cc90d3073a43241c786d901c217644018669075301e415541e580a6187c10082e1059e416204ac0130006006c1878073043609bc1cc839b073e025490484d909ca139c1d483ab21c6443c7c581e522520fb4424910d10f609247f880530c3e080417082cf20bd0256009801b061e01cc10d826f073a0e7c04a90f31f8e10ac1d840958026000c00d830f00e6086c137839b073a025486e8fbd07da181401c90f922520924428903d1fda22cc029861f1032375413e8f5304ea400204ac09504dd0ec630293f6812b149404a839f07320ec2222c0950a02140c16782d120b2428c6d286d901c223d443f8853057207b418b803105573ffc13a8f48812b0e741cf8a7905564dd44e48545150606b43e085c10129110e118902c87630454281426f80060e641cd8fc921ae439c1f691110732435c01c86050736439c187801b004217bc0098073043609248949097209e3fcc42480530c3e206443d827b2b5a080413782e120c20c9c07e90b686874854b1590c908523d220feca5d0dde261c19b839d073e1e8c532859510ce4b343b189fc83cb0e7c84a40fd86f64f640e24003861e00841cc801307360e741cf844508c63ef47e38fbb03ca3c3c0018fa30856027c7e48165030e09d47b394051f3200dc06c80fd00f619a4415917722a622c4a36825f28f23e5413d8fcb04924902001c46303ca3c3c1ce8fbd088a0e641cf81fd000600dc7b383b31f922654904834311de233422141fd88c60794787844507320e7c0fe83b31f9248244ca839d1f7a)))) (q (q (ReplayFast.packedGroup 6 0x4a7c4db81e9000e25cc0e485d5049e275c3f0833f04f217bc04889cb137e103c9dd89b48bdf07a42f4c279012205e22eac9bf0baa4a7c4db800712e6072404b824f13ae1f841a592b31369093e343824e8bab001c4b9824f0aee1752003c24f0bd22734003854f16c517a6003824f137e15ac2eac68713ad001e1b08007136a093c94f89b7039a17544e687ed137e12242da8915127a1a1ca9b89d68bc31d8c97645d5800626fc94f89b70bea178c2f885eb00222d8c2c5858d0b0227141e089d713965a4419d89bb090a0e8c850909f092e10144e045d38eda1e9a127c24f1939001e0f581e906a2001a127c3630ba6093c2ea45d78ada4a02127c24f13a2086c4b981eb03d248a44da8149253e26dc0e485d30fd60aa4b3688a5114620e449a89bf2b9a025c24593eb1e1a3cbc0b785731b5e1aea127c9d10ba64a7c4db87eb06ce0aa4b3688a51146209c49a85d5253e26dc15481e703d209e404889bf09161aec12780cc8bab4a7c4db89d105521facb3688a3126a079c4cd8c430d76122c4df45d3a53e26dc0f581e9066e48a44da833912e6173608682d28b5f35d4179455b822a0b62207c161081d14be0f581e9069e48a2295c7e72d4114963c587a90f1113760018be489730f1446e88f708961edca7544b78fca5382258c6270492481a257c083234912b636286cd2d5d12ae67e8af30ac633c2254d1872aea4aa2253c6050bfa3e9a236d4530279118e01f8072888b027c8d2803b27b5110e00187730eee5ae221ec97100d625f2208cf3d215e05a47bb440f83d607a43bc8334881b072c2b68489012e541a205d5cd2bed10265e69686880f000c0de80af0166050c069813e87bb059c6e643cfa6d24daa1e6d2b505463cda1e5c7eb26450f26303868a878f4afcb4e43b787ea41d21d9d2b9036e25aa1d5c7ed26210ea677283ed1dd90e7e1f783fb210d0ba639382e8873b1b2c45e43998d2a0e621cdc29d1c910e660fb8284872f0da40a58dca871f0d149ec437d8e4a0c1c3a143138f921e9a188d537247648f20f8c76303a2364a036c1f100d90c3e1b182dc85d3129428742b98fe625a2155c7e329b509fe1a582bb05a5097637795da82e70cf40a480f702e508065db891483fb1a4c83b41f59f36250480840098db200220f2c1d3031a077e0da813e838b0f1496741bb8fd60a7c35f418b89160f7207ed4292cd903ee04b91c281bf10148d940db927a220a04cc1c9029605ca04ac7610fc21e12049d39b279900860dd87d680371814a8640138e5e0bf2004c0e1062e0ae443491d6800f05541964005a14e0fb485c4003873e025400480050006008410d90951f623ce41d996531ee9000e0028fb1061e006c00996d50012001c0198905109221ec009800300360c3c039800507320e6cae1824920323f6c07d917a800f00141cd9084800b000c1cc839b000a001cb084051aa8e0fac1fb90e8800f00240028007012a0c3c1cd839f1f46412c81b86050072008410d824922523f5c424885100a6187c43d88b304020b8480696531ed60b3c1d990531e52137ca134021861e006c0098072800f0e7481e4005812a0e7c07e8051000a00847e38fb7000e1b543d18fcc8043172c0288009012a0e7c01c823122522124428881b116600843d290b50daa1e7c85d40218012000c2f7839b0042429c1f583ed215a255485c40218b96002404a800300420edca1380de8043456c2eb85d1001202542a7800300420e3c009839b073e0e8c04990e303163d7403c840f082202641e4814b0eca14bc0e38803121603e491640938746174401080130956104403c809280a3002404a800307360e741cf90f321ba3ef485583eb07da08c487790f900a217bc4aa405180721df43d190fb09be239a002c0fd012a001406d81c500a21e947db4051801200cc1c781df0c0a08c4894884910a2456c2ec881b116601420e2c009012a079430280390389079601080131f6e062c78741c5812a1e940048003061e006c1c7839b1f6e429c79f81df04620fb489490b9109224442ec82490c3e3f8206dc00501fa002404a8003061e006c1c7839b000e077c3028039046244a4424885122b6176440d88b300a2036c8538f3f07da187c85c8fe10492244206dc0db01bf00842f7839900260e6c06f818b12aa3d3a06fc39d04ee485206dc02100260edc049c18b073e268c7ae4051801202542a7800307360e7c21680790132104420781c708f202e40a583c70d32112c87188df28ba559a003c009000617bc1cd8fbb07d60fb47e089551f95001607e8669000a3edc1398f98800b03f43348005073e42d41399004800b08c400480390b9244a4427888b00a224bc42488eb0cca199c2e681e501fa02542a7800303ea001407080df01b6001c1d1840909621684049837d038a248c4af896311f6221449e88410a221e1c1f686ff288e0c4417b827f1031071639387230621001e0038009046200e42e49129109e222c028884922b6199433381e501fa02542a78db7095a10342d18093055607120fac0090462594c01c85c92252212447580fd012a000c18781f51b6e09740ed813903a611b40fe8f7884bb002400180390b9208c4894884911d607d46db84d709be02542a786670cca213c445807b01260df402881e501fa17cc2f081c50e42555412e82e906221cec391871f13d6) (ReplayFast.packedGroup 6 0x292c51988ab134928e61aa840a946f025c4644a35a656037a516c0070be2079c4cf9671045a0a645164a318be2079cb3889b1045a28b64aa8ed8945325b409e44c38986041c2814a2580c65272510c097232528760b08779069655ca268c1610ef24f54268833086b31fd438d83590f4d286e0e991d90319286639784c4942f02cc0124a13839e5802144c33503860a24925431b8b0a0c6a130c603047209847314a0b9fde3b341fc8fe69403467c96649fd8f9e1f143a849f989e247f24fac57d0b8206bc9c749f18ad651ea4f5d2652c091d361b381948cf3189c0f386090e9a45ccb5786790bed27a631382490cb9279e314968293bf187c029827d07b245848bd400380064f5a3b4c0030ed11c3e001870e93bb000c9bb49cf8006273a328c0030ca127660018e3481a7000c06949d780063422240c0030901274e00195ee93a3000c6a249cd80065b8a1d7c003075d120e00184829397000c53d445b8006116a4e4c0032ced271600193309383000c9f041178006045a0a9c00302a526fe00192d0937b000cb5c49bb80064b2a4dcc0032bc126de001922a936b000c84949b3800645124d6c0032b5d26ae001920e9353000ca4649a3800652824d0c00326c5266e00193e6932b000c9d9499180064b8a4c7c0032721263600191e89317000c9a849878006482a34ec0030d3925fe001914e8303000c0c04961800625824b9c00323810516001814492db000c8a1496b8006451a012c003004917de00185f692d318e49f1493f867e066497285248b5f228444e8885111e16ba26ac6e70a6a1352492c1e70451248e205852f06ce25da485c6d7280d2416205836311e227c2009c1eb03ce004a478c1eb03ce4892473c72d1cf9237e0de810d027d23563e586d0804306e401043118fc20c423c5c1cb0f150f1e15483c68bdf1f842f740df8abe037a468c7e12a6d06ee34a81ba919f0d4c98248c9867e36122e3c7e30b8d1ee60e887b8916f00e46fd48b585525a92458d49b2d8922be0e696bc915702a494b488d81625562441c2a72cf921fe3f692aa83c302cc0f0487d8d46366a434c5ff299d21660e6969c908f1694619412d825a2a620adc15b2d1521163528eb09087000470f4841800239aa415c0011c0d20760008dea90370004744481580023a42406c0011d292026001827b000e490a401c33d15ad1f4e0e592308f53073ca83478b8fbe4d3a3c4c7e72a4d1d962b9933c8e871ca4aaf46578cae39f237fc3610815149e003829d0542289a205c527081517ae2f185eb0cb91bf60a493ea8ccf4a148dc82848cb727cc0a489788c93196c2b786488cb726442aa89928c93158c54745d5913a46dc452836f014e07344b382ef85de06aa2e6c7e12cd900ae01594388b1b1ff4a7745878ffa2012298c0011cb1149e0f585cc863b12249cb85b48637055c0e993ae85db11cc5314223a4be475a0eac1d52659087e00f85f1083e297c2a9856d0ad62a4c4cb8587153d07f6095968c800f07f400385d50b1a088c24e41fd800e0c6c0fe866708fa19220fec1fd043e001c0f381e927ea0a343e281b105da46644cf42ed800e07f49fa87cf271607a40f3828d03621f14176919913b90bb6003831b03fa0bb418e81e903ce0a340de93f50f961f4c3e291850baa0ddc2f1824b232e537c504968111fa5a3450d431da7ea07a40f3828d03624e92176d3f503d2079c14681b10f8a17548cc8a1483fb0c6c0e7859d043e001c2ea81e703d20c74293853103fa4fd414687cf0d1a02849c582ed13cd14c6003821f06360c7429382a903d607a480583171ff1149e3f685d50c92088c4d68527066e0cec19c8a9f132e57dc9fa945714be1a342c385311525149e05481cf0baa079c0f493f5051a1f3c34687cb036e06f49c589ef0a4e0c1c1259197153a537cb468a4111fa2a2a293c7ed06d212d493f88a50a9e239422584490786100c28f854b15162a4c39381230a4d0c76003831b063a07ac0f381e927ea461414687cb2b1e2812324c5d503ce07a48c28a70863b073c2ea81eb05520c7494081fd13fe103c53585570aaa2624aad8a72863b175419b864913fe57dc048933a8637163400385d514de088c54b86930b4607ac0f381e927ea0a3433387cf0f8a1f2c05081b703624e2c19a89ed14060bb48cc8a2285db0db40f581e703d20aa43f581cd20163fe47ea831b063a0bac17691c48447079c0f49184843f001c0f381e9230a001c2ea8223043e199c23e8a70843f001c0f481e7051a06c410d91050cb64ed4111800727ea1f3c9c581e903ce0a34050821f144e27bc15187ed060a3b6403496a0843f087c15292d6843f079c7d08fd5043e405a111c007043616342ea81e714de2a5c15386671db23e847ea910500d2088c32d94832d4a288a360c0a92d41199e2c680070baa124c23f8a6e8ccb074423d8814878f07343f583c68c9307ac0f4832d065e06dc3e58c408c83157440445f38be626244bc8619839a07f22f9c097038e17cc34980a91b06422451745f394e6487c50a45ef867659b22eac0b50d5a31022c6c1e903ce001c14693f503621f148c285c10b1a162464e458d800e079c0f4918527ea1f1414681b10b8216342bf8c9c8b1b001c0f381e9230a4fd43e2828d036216342e095cd0b2e07a43d282788b1b1f14937858d1939093e247965a800f)) (q (ReplayFast.packedGroup 6 0x6062d2818092e716944b949778b4a45ca4bac5a52311202e2d2880a92e3169488b40e38b4a038a3ebc5a50fad070e2d281c292df4edca618ec0924b1f6caa541a982921d8c0d4492383920ce4b5188f8920b27043a94551963e1542193c327057651ca371c6e305fd23c602c824925491bfe2f385df0cb916ae425914d1be91696a2a85a50b5622c474b465b89f2504215bc2e1056d1926313865c8be700c4a0345f18c7218f455c42eb85d62be22f1d18b006e392a2f0c30b187117565c3855516fd173600a80728aa3149c58485551601149e2ab856f1a55143e28785691a25143e580855115f914263958729137511be1b985a50fe61dbc4f343bb87760ee400591ae88b714e4284443f8d0a116c32689ba86071f3c3e286a90d4a0bbe015875285d72b4456c421f931a27720fcc7270a1d00ae38a87070bed007e05780b3131d006601580070816079c00c8355069627cc478829713b50066015840b06aa0d8400c8979000e079c478829712e9006620583612b9a07e4177840b06aa0d8410f802b000e0a6405380230032007c0f38011141e025c1ab925705d507e6205835506c2087c015800705320cdc0fc876325da153c2bb856f060510f634a9344860700ac492843f0be2327452d89550d9216f20fcc02b0606001c14c843f03ce298c04b8f1103f22412181c40b06c25732175cf0b255a3c4210fc1cd038e25e2015c02b0606001c053846f043e102c19b836f03d60d841a5836305de281c4cc81cd029210f454f86a10c92210cb2a8aa10fce59b445281ab120a0bac183900885d7079c17182eb1f9d10f621e8a628607001c14e82ef88160d541b18a2e805711bc0158007053a1bfc10f840b06aa0d2c29389f30d421924b2a8a2b0fb625e40e380230032007c0088a0f04b315dcafe402b88de175420583370046006400f8011005609641b083550696260c50789fb038e1d8c976854f0ade5b4452d4259843e175401586a12caa102c12c8485148a0d841aa834b0fb625f450489f7012e15dcb0642598022178c8a585d508160cdc00f801106c20d541a5809f1e4a025c7e8897912ee07342f0402b800e029c205833703d6008c00c801f03ce00442e6896f14be0d841aa834b0d2a1f744c18a0f13f6071c9468763029235dc12c88a5113a229c41391b7111e259c9e682ef0b42000440e8a53115200ac72282af13c90bbe3b1800706de07ac0f393fb03560bbc18145cd88161734245836106aa0d2c4cb8a27140a025c2bb87e12c1917362f986ff0b9917ce20583370be6001a2eac5d50c931b2c8cb45f386c20d544cb8a27012e1f8495e45d58efa32722e6c0070d2a102c19b86632cde196a237c40b06c20d8c1aa834b12e226c4516899f133a4c04452883906ae2692177c2ef12c510f63f5840b066e001c2458097257910e63968752881f1284233435b839e033a176c0690281087e205836308160d8410f82ed131211cc4c142ed843e0d6c1768a7286b728e410f835b08e611e4519435b800e102c19b8a15053a1734452834b107227fc5258357838e15dc21c43038e42562c4f240fb8ada03ea121c4bb0a35087e121821f0d623272121c40b06ba001c10f82a104861a54205833706b659bc4bc424388160d8c51c8007043e0a840b2840b066e008c00c801f002217cc507840b043e0cdc00382a10d2a59ba10fc40b06061bfc10f82430696280a121c40b04860d5c1aa840b069627ca1abc40b066e001c14e92810ade15b42ab89fb081e14bc54a424388160cdc00389771246103c1a3899912f2192414e9280843f102c1aa8357039e001c053846f062a1bfc10f840b066e079c2ea843d250a229441380d100d228ec51882430d963b6221ec43d12f11756343821e86af0c0c205835706c62a6a1abc30308de29bc37f89931472288c0a480070d36168c20583370b9a0d5c3f0889d0baa4fea237c6ff0606001c205829d13da11bc1aa8a2293db102c32dc35512f111be2058355000e0a7410f8687087b4bfc517435b86ce102a1abc40b066e001c0f581e7144629bc4f687e11c8a59b454388a511ca4b3c1e28a3c843f0c0c205843d132e087c1ad8526843f102c10f8357144d087e54b840b066e087a21ec303152e102c19b843d08de2a7c32d8a27043f087c940465b86ba102a237c40b066e15bc940865a887b11bc205430388161bfc21e8a71087e0c0c237c3550a4d0c0e54f8997081611bc549840f140a1d8c0a483030cb70d545134303932e071c003869b0b46102c19b836f03d6079c3f085cd114a22746e28921023e1c842ea830313dd11be4cb81c708160cdc3b0856314724bb4513443f86c6102a21ec6870dfe10f410d8a390816001c237829d142a0d2c4f9865b0b46001c14e8979038e28bc053840b066e0dbc2fa80230032007c2f881e7002257345078577012e4facaa296b3256620cc41b8839143e09f43ed88dd1022209446c895b1e323c2478b8a2b259e047c065843f0a4a15f44aa83c31fd23aa4377968d23ee3d8a237c6ff087a1bfc2f881e72b9a28ec2378955049911be10d81eb03ce3c947ea900b1f4200c40f6884910f6405c8cb82e129be11bc81a4a3b83ce092a518c007014e26744d88971133e363404b89a4945b001c13d8299290d10f651c840b066e001c516829d14621f842e692bd114a209c454843d012e) (q (ReplayFast.packedGroup 6 0x2e4c5a08b5c9e4f03bc0e14a9f953e2e1a194c2790652191a791cf310866418a790c7f70ea53c665c094e716b13c462a88e6896ab2aac5bb833f16ad0ca619482d2969319fc52a4ac795ca0c24563473582561cd49974ae1a02e40442198f1a8e6b1f4439a4aa795c22a9a59dcb4916760c1c5a94ae195c20cfc19c8b54954f2aec5538aa89abf15cc2bb8d5e9e1f0b041964f0d86761f849734f09a68205da783c7e1281a255a77bd2751ebe440c21990d68ddb2734376453d8a7a165277ad0f11f86433c7ad842d07613bbe4f985449ddb25ac28e4c5b8672316a744c36114f92c5e2d68b171d113b964cc8a069d1324a42b38569161108063ef82010b69109674491e308493b6615693cc9bdf37bca7845a98b521f5a3c5c33d0f153b06351862a9d63079c3e48a8512f11076045841c842b289c10a4e979d2e4062483c9072c4d3a7693a904e8373055c0dc4e979dd208cc7d84e95867e539a748c1c9070930860178976837306e401081551841282608881010049084e0fb821312fb01244be467793ce2d8a22dc7d7141227cc22d86769d13433c8f18f4a8a9706e42a544358aa615b455943f18ad60fc2218c4831a9902ae0559414884f10d421384311e8939de64694d91a2939be15d92c0961f143c6938d150aba2c0a287cb0f0a1d15967378aad0aca2aba737c5692b2d39ae2b08557199939a65cd8561156909064b78240921327bc38f43f18aee2ad2028d54700a243041f890d88e6b2424b5a85f68c671cd431941898b2a06242c84e638d4640ca72cd46916b10a5e5e98b6b052e3072552cab9154a0c1c5544e518bb6179c38f4d2b9a5626e2725ced107f23ffa5b6cb6d0616337a33bc6770ef539164b6802501c604fa71acc79060a364460e4e1f99a258645b54e1386ea17dc542899d2af938465ab94d916e1381e308914a9bf72e04a6c8b589beb1c5c4564defad6e4dea6f5c11528a52d1e5a38b69060e2eb26eacccd19a62ba42b78ccd250231e26e6d611167a40626e5cf2d1e3e0fb47904dc5a0a20fdc8164db98dd20b52255c551095536be90a902c806f00dc7b24da3933a26f26cdca8505fd364e54292c09b1f06f49bf4d8da71245ba6c2c4a1273d178e27585e29afb1f9491093c09aeb0ef40a04d458a261f5a260c4c10b2934ae02081409a2700bc3eb4d098d96529a54dc7e30e8d0cd654d833498eb020c2344c73860e2ec2621c9ef13e6141a620c72d098930fe3e787c50ea526b639c89ac98731dcc3bb89d695331894b5a480b86e61f5c4058a9898673ee41f58fba884b10947aa4c21941e1dea5f2c72b04312c9e0178b26976f27cc8fb48d58f8223525b1ca1507cd2a264be89e48f3b1c9454447938f261e72599c1b10eea458a593ca850fad2c7e15d82888ea300ac3a84ad786ee0a3c148805d15392b4602e821694d300545344aa18bce47da54fcaad112e2d3254ec97d042d2a6e3368a998ee617da534c00b14d116a62d487350bed2a5e0d1840c952b25b49f745b3839e284c3d885b29527572c75c4a91939a5612546c9f3151726648fb479d8f3a1f5a543c4eb09d2435a1f2c9e707c92a1639b87330bed2a0e33b87d695033f2c7dc83ed1f751e6e33885f68f231e443cd87d685df1f3c3e282ee8a2f06c40de877502750bbe35382ee80c7018c28b4a7d83a6063253dc02f038529e64e0875094ef3d84ac88f4894eb418c833842520d129ce63a906c94e33cf406280c11ddd29be0fb8049133a0be450785f694d7418c833842b20dd29a600b89c8830b06dc0d8819082ff06140bf81c294cf0ddc145862714cb19644b9c9c112e5298e16182d494c31e544f74a5f8072181411a83ed1ced2976429801a94b325f410c4a559cfa048430689c094a727140e14a5181ce0092525c96d236929268bc93ec8f9b120c2a44545939a15122a5c7cd0a95291614e8c7e9473320c1838c209203022c04389a491ef1984470d483081122269548d910c46197a36bc0a910791a66b1e83848d2f27342a5415d82ba056401245178a2e4d2a0bdc041026e04e44fb8a39013e05ec4c4463789e622b218cc69505425812179c48f0755037639187e711c220f4964830702461a6434b890111ee2224453894305e6312c9d687470dae037418c86371b45290e1ba8129038529063fc81db0e5e04a46c895dd0ead28fe8f680f294770ddc09581d302a6454409d807113891dd608081111011105620a87752dea11a2136c26d02ba4bda51cc01913ee01044c8809e94631fcc96a4a2f8a2614d429b8a2e88db4d342364a2f8fae2854b25483d8b460db4091883d259128b62ba89249457076c9d04a2780c201740e14a2589de599a511c6012491287e04481c292c31d8c19e88668d9f25841e446c782c20ccc19891672aa64b322d2c71f0b4a1b6c36e86c70d9e1f5a2d2d6650e3d0a262d28288942b169451246798b4a19e24f3c5a513cd12b62d284ac941f1694a474a098b4a30fa503c5a5164d28162d28b32800716940014a038b4a44822cdc5a50b3527fe2d296089213169448449fb8b4a5a020a9c5a502a527de2d2959c93e71694b5849ef8b4a5aba4f6c5a52d0927962d2911c93b7169493549b18b4a5b0a4d2c5a52319267e2d294be933b169498d49998b4a4eaa4c5c5a51315265e2d2931c931316948f5497d8b4a48124bcc5a5227d) (ReplayFast.packedGroup 6 0x1b2c1954eb583b6458a60ecc1d18f20c1c6684a7194e203140638eb49cff3c7481080c31da9287e1b0900680cf25b40334889821a287a2fcca8525510cae12593f30bf21b0c30386c911120cac77345f98d0e0504080811120be043408a824b120e4fcc04886c30c0e1b2413b91bf2466222419585f90c4608ac73f89750ef2529c79e4ee7a94e2cf47735007821a286a50fc09d013625b49004085810a287a7dfc997200d365642585ff1b293b1e1f38b63002a058a1dbd19b1e710ea67638fbe873f0edc1cf83a8a12301141f380150166251442e507f9dd241fc83d503798f20a745e943fd8e560ff27fec453038536e66dc822a98eb01f463a4ebd9d7a13ac7814f0b92823c2a7e7c6b104ee09d47df8d6d230a2cba7dfd0111f9e40747cd84a72a6502360468fbe9fbb40dc7ee827d1ff941fe1f790849dc715ac10043b7a0fe0edc7715089882e0092843cb81170e2ab43c58b4ca0ef021c0e142d7933a27bc16b5037a0fa42747758f151fb91a0e530878d13ce1a0a78ac5fd1e2916c68a485b09fa7426477483fb20f53d564fb809e965f3d545974225844a0e8c2f0495192a240da79ecb6f15562d5c5bb8b2f11912a6657e8c8d067231721d7ca990bee0ebc79e44cd93e613327cbc9ef0bf13b5e3518f969d9709ac4ea423d84d617da115c2d528c20b72112c22b044a08f4765422b9dae08ac7e95075820a0602833cb67053a2cda4cac6a327262652830c065137d26564ca801d1341417e35189d8a0b7320c1858cfaa0a7489c444503d8c16467234fd25520f5036634f80d8a03715fc80d4a27802e289a81bc57d23a140d608d82dca02b5adc80a5033a30e25ea816ca85041e4aa2814c06308d1169e2d3933e9e8b18942344ec58362494a74bce971d8a3a5c11e8f449dcf477c7739016a03f267c2fb4301950a0c0280ad4f107c252a43168300a0131ab4804500d96d6402e2448b7087fb1cb41f343f7ab560ff478083f71de50ff61fe83f921b1402605a8294a00f4c342fb50018c0e489a513c01502c6289a17eca8505f91c06abe915c8df7058c50a45cb8e02172c37d46bd8d7a4684a444f459db608dc7d14ec59e8a3b127a3c69524e135fe2498ba4989f57c41c295191afd03668048c4f067a330a06bc0d701b2417a783ccd318f20cfc5744d25990e18ec6424c6598ca326419c8b089623401c1f34a9b98c2325419d8d34884f1bdc7834425884a109c8008f4690c711fc64547658eca2c4223dcd250c76218c4a58a9a829b11ec0a650098d3e2b92803d1d113cd40163ca878d164d400621b94d69fff19bca424ff3890615327f8c9cd0a913c9e13b82d281d703ac7934fed86c63fae38d82dc9fc71e344be81449a971fe46a54cbf997e3f8a7b5d02d1ed6139c8274f999f3258545c1863917093fa62ca94709f8b38c428146738ce61082541cfe91f811c4638895be8ce719cc54145038a7e140a7a3cf47085e43127d7c23f04623f124fcc9f91f5d3fa64a090cc941f0dd43978a0e9fcf1a2453c4fe58ada2be27cacfc7079132fe31f8f95197d3f8e7ca8b649fc31fbc53c4fd7889e50eca6a4fd5836211a27c4d0af1eb6059c7c44fd18e263f2e3f789049f932704a174fbfa81e3efa78bd459273d10a62148f17085a3faa7c5c2671f153f1e2f285dd0cb93f0e0158c3e986730cc7e04dc59b8a410a7c7d0d91f1e13ac88a4fbf8cf635cca1e412f8a3e14640978dc09f7b13648874fbb867e31127dbcd150926345a74cd15728152c8e88890d707da439a2f8c5f1164618fc55b4c0998123eda3a4ce990e913026153829918113ede9b38ba89f5726341494f9d9f3a250480f4f9996d6334431d8cce9f2f4e4c4d04f958c7a18e45b34f8b841e17da6c5c5ed0bbe362a7c3d1f92c7618ecb1c4817a1f2205c86c486d83c621b4a1047338e661cdc4dd4927a07a249c8164eb1a02a3c6c2169010880f06c4203439783920e5a3b4c0190ed1272e20589ca82a7074c0a9442588d610924eec7c31d610c6624883188d9f19b436746e38dd61b8a293c56d0a4d0df63f3837c8987161426144dd8a5e13724b4c7e312d127669fa89dc939f00644e744778bba27620d3c477034d3e0e2bb8f82936b1ce44da499b8032266a4bfc01912fd1a960e5918e882b1a9420a426d815a09b2446c47f24f51dc6093888c82b71dc40ad46838d0619f400c85f692fb07dc4be43958b424dc207ec1c701f909be1ca826e872f167c1cb46658d2619922aec55d293d0f7601a83dc81e303c4b6548e9867a23a2767c2a71d9d3e1619e93809f070cf4b594f15845e45524cad571132910a67f28fe308523c527c0cc9719321bdc6464d5f962e357c5884f7d84e6498215fc2bf05a51136226948a9ef3464410795529eef3e8c75f902c9ecb345423e8d049ec7074c90d8a4a9ec3026c01244e9a1ae436c2748f7c8bc3178460b830919513d763ba8d8e96bb4d7c7ae8b5c9ebf42cc85084eb1eed3d7614e8b309eaf36dc7f24f5585320a8c5e14f538076027c2e6c00d0b992a7e54f8b809ea30a8c63c4f4d997a1f7c6614f4b8816264453e4d9b9b36079c17d4427884a43c47ad842d219d109621384249e8b08c476d4da38fee07ac3618da29e87083c8b749f9846a424234bc54d13f21a5a4dfd571137d3cf64f9851c9e6f1844a014f2f9abe2c842b88b109683)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ff45e246e796c21b9c2d44faf9b2617e2590c02f13dd27e65908faf13f12c868238fa10472405a54bca971ad50a6614c8bce95470a74551478192fa0862376c7db0f010fc61f886ed1575154601789088a4f149c2a88b031642157c58e4efd839a4f3c0644ebb8c6226ea69ec48908e634f2376c56d174d13062ca84c10dd9030e77e8ebb0185364e5378d929f9f082c53746e78dce26ea7d5c40920853de694182dc9d971a044b94d79a12e3ce421b907a8ea31a043cc8fe68027004c3a84d5d8fa255826a2d42b1f9d149e2938d789833079c6ae4b1f8fe65502354c0191f5518ce3548632952b19b46a24a518eee3b2a23bc01908ed07ae0f58a508f3707a43cd437586ea2c7a2fac5f515291a5e4e6869694cf079c533428986e60a224f5c49113d51d46397875094df07ac53746c78ef21b1a2d2c6090b4914be29789d2872b0db41ca4b438816274a348cf7929e11a3e60c8b428bb31a3c34885d8a1772e7c2ab8ba4a1734914a0e838698130e2c6044a3f947e19c4aa94f898232041c012441188223e2275dc0c7018a3aea83bd37920112cee03481f704a1174e3f9857f0ba5251659d9077128926fe9c9820d0f9e26fa0c0c1f700920602816d21b2b611f463e187d09fbb1a04344902d13a52c56776896b1fb92b365668b15060e2b7262dc129136f2a144db44f189e2316a777c4092a9935e6ad18d7890c7218c64a4cb7ab122b6a56fccb715be2b9a3a6c3bd0e99152e2f3854b1ddd42de64c82a91a692af61548abc9e5701642314211a276446c1084f05942e26a442e4cb78ac215dc65b4edd9d92410a56fc55f15bd35c6a4c8d7088233c142084cc183b64f6a06ac0d519822eaa061cedd01863caa7a5c2051e9542d610289a0a15b5adc2328558a15711c482150a793420862851c02f133d001600290a29817302c234509f98f242761548ccea12700bc4cc507d8dee4112027c097009d41d6147829304ea39a282fca1708cd41168188ea91f4d02360468278a00f09947ad4ffd80b6592a7eec7c3038528be0178a2e9fa745fc13c46f98df207ba541d62b15053f3e00c8e0109013efe1b88377180d3ef6a188eb3a4c23aca1f1d67b016202d41f14eb39d665adc2ed94fe9cff1fcc518876d0366267a6bccd310ac235e2538ca711cfd3eee28b82929e0b05ac0b68f049e071e343ca89fa951700bc5454eff9e06137c77f406780ce00927adc80905193d2e14589a09e7b2eb45d2856f157135c66b8848b223d2cb6759932895472a8c04b8b2c9dfb41147ad80c11df93cee5c280fb166d3cce3cf92129e3b025c55c4c5b93e6316a76ac2eb2045137626e88ce94533b545144f15a4c219ec88d4f1398fa0aa46734f1183d2081c14589729cc339847a585989dd71ad41c8860d092a2fac234409b813602740124765813602743b24d5d8f1a1e543858d5c9dcf07dc024907494532d5c1548b728ecb074c4c88a288ab3461c8c194308a1f143c2ac87649b7b01346de4ed5854e0a8c6424eb3a4c25adc4bf966105191d362c7874c9cd306dc0d8818c961f202414842eb85d62c3c7dd8315067a0baa315cc851a020cfc57a4211a6520844315805d08d1396e2348a17815e285a6eac05d08cd35c6a4c9125199d357e23380af1289280e0758a02886b10d473443138f860c4a319c3db0c6535764be89d29a9b52147fe41c38fa214720c1c18302fa070a6a2c78f0dce53da652c6231409316e90685351a8a316a62ed0d12202137c8844c5b93e647f253fca7f0aea15cc5c34a7f957615c455644db89b629fa587cc5b1911136e58784e509b52c3e7de90da8ecb143c3b28b0e986b346c646833b18b92d86095851d16931f0c5a4432fa3da03cc197832d0dce544231dc63b0d75156658785590ae62c72494cd5f12512d263e487cf0b511dae1b7876a9683025c06647d18f921f3c3e885a8967719bc6a64b11a01244ec88d44db89b6434a51fca3f28352b3e4a2859308492a967838dd487270aec73787c9065d08961c9822514ef00645a447f7868a1fea1c9c2250fee006432586c30cfe26ec32883930ea528e61d1844c87270e4c4f74a1f96e22d2c5bb8897155515364e6854c844b006444482248e6728e467d45e1943e2a92195c5e1168108963438224845b025c554422586561ccc9f98253162230bc567822d044a2a9404b8a76844b0cac12993f30e662c446178acf2aae0892588cacf06563f4a567c32b0e66094c9f98b3d159d1cce00c873325512b3e195825327e608b4358961716d62dd45bb8aab16ae2d543ed809723be3cec7998eb31e264af478a4ac7890a123c5c04a1f958e0c2c1828ace8df72c4400a80170df5265e564830715ed0ea658b8e5b1a6108b6343832b045a287c048801927e6094c33f868504ea46141d485f9168e2a940a08c2f01ee12bc4cb8b4314d7076c3fe85c0932f15dc0e387df09124bec95994dd2a02265c59d814b06f62d821d4c275230a09dc195825327e608b450f86b10752113461a8141095e46945358aa7251e449c9088f10986b427483e8eeb07f63f725b0d28f16c1265e48f88a71232209498089969653329461a83071ab9287e195814104a64fcc1168687234a01f403f942b1652532c0ed933907c6290c45e8a1e965304542cc4a1f967a3f3a4cbcd71165108f64cb823d1f7d22264448a1e8657) (ReplayFast.packedGroup 6 0x5d459786c90d8606046c7916e8303181c3138a0f244d05d62e690e3007a4fcc4e48b2e808300bc33f809f0f921a1c02586cb0d921b0c3038019030205d402094a721c6173401e817b0b1a04dc09c898b27e627240db8f73089a10940c1853c8083181c36186c90d9600bc025867f0082060600c96132c7e0ebc22f4175809605d4020c1bf008105d6017867f013e1a1c02586cb0d921b0c3038019294e438c2e6858d0e6a05d45db8181017e16640dc91bf1212407c77b892921ea440a0dcc5990d96529c05f87c9005e1b2436186070032192c4de89cd13de19cc5678527088e2934acc90f521c10606017867f013e1a1c02586c90d8600640c089bd13de18720c0d1f50c0e489c8df8909088e2d744bf827320e905d636486c30cfe012c36594a7005e027c3e48687188606040dc836103a605d453e418180961b2ca5380190cfe1b2401786c318861a1c04f86070e6a438c2fb862709ae16342e680bf1fd21de47e28c33149a22c40c0821d08523d5a0c0c343210d027e3648607003225d44cf86510cbd012e36594bd28d65242020c02f0d96529c31286c90d86181c00c809f0ce21e6c4f989ef133a010484083e3215a2d24548894e808353cca5382750ab2241c505804100960fe475c8eff08660ec2025ce2f21a6416477990db1e9207b4070804b0c06212413788772192313418a943c813f1b2ca79809f2c26529c0ff890714160104725827d2c26524424280c71de6006c424915303023be204fc6cb294e027c0ff8224813f1b2ca53802f0c4a1b243618607013d07fe75986c90d86181c3128559230e3ef4b47851314de0bfa04fc79b13de267416d404180320fdc36486c329e6584c30394a70c4a433400d884922a623ac0209491005e09d4801827d03c643bc8bf866f0a4617dc4f989ef133a43fc88395431b49010600d884922a63bec025802d005e0064a48804104ea400c13e81e303fe43bc03a8e2d22fe027c4dd8157139a27cc2a44a2389d6288a720c2372ca5186e30d88b710964534424887b0c0a08741fd94d328bd38ce150823a9c3b4ca45d7c2751d651d3612485ab80b2244211dc5ff0476393c1fa85aa8c033d74149459b8a6619ea1b8c5a913cd0b8614e8be68367591c0ca41918fde3f8c7f040ff81fe51d2010c3710d0e0d9c20592870d121a04300879f0f2a1e342508d7106be1be4b568c0313f6188c2cd9005004206cc0248e4103220b3c70e8e3305c22eba37cc70313ad18061b395d88b1f42cc7da90a10c021be2257cfa120923ea437c43718d0e4a1c1b8868904ea0d7cac384a11ae2192414784091c3a12ba1b8c60706e20d9c2c7954886e31d3434392872b0e12846b884af1ce20dc470e474da4b6010c305874c8193073406450f5891e345214ac295223534762d0859f1a3905d601d89da8177068c05d8174a05306f481450f3807a04fa80fc4d723ee136a0a9c13702a519f63f886090f1a19f43618a61203d43c635684650cf60a42840d373227140fe38b861c941f079c9038a0f1f5d16fe2df85c10ffa126a778c4990b0e126a770c1f726e536fe1548dbf10b11016202888c9db70e8c25290d29da30e4c4bd825703ee0a0243ec20310fa04b4599880980e22022009c97b2b261ddc10587c11872004a25cc0a9235a12e440f4ecd99f24d546424a6594ca1fa4a974a6597461f8c5d24529806614a481f45f38be64202049c09326010a7e14f93250375197680883b11f3512be33086890cba188c3f787d70f1a1d4a1d7c12b075d0c5e3038a64830309d4a2b92611df609dc8bf91ed1da23b6c77881811dc20c5c5de827d1d9a3b9c257418181ce38b425794ad030251ac1128d70a1db26646e049f58afa12ec4fa85c10f9254aa875c46108ce06f44a250e9a3ee47f4076813ea1cf01bc8ea4dd5a862375410c4a83999e11fc6624a3991622a0a1b8c37706e228e459750e3801e005c03940b780aa02da86ec0971e9d43563ed87e719313656560829d15b535766ca81ec97b30a745f14a45948a2f6251cca3916b933965b58b4b15563e0c5bb4af995f242ec5744cb7853a2ffc19f8ac29513446c23481b7036206f46728a8895bf0db41b48c128c6718cc4e64a9595be32da285c3db1ab9141e2858a950a0d43468d291a724dd05c60e3809702e10e563b18394a17715dc2af8af099eb2bdc6438cf51192340a7cac76f163d3dc613680249b4b36948be8f70940b131c0124991932204fa2f5c6611f8e17ac30396491f2a2704502508d8bb6435283cc12527fd41ce9a0817084d30d2c13482788d2f1a5c2cb40f1a7ca03c453649e793ce0f9a835d0bb15713dce04590d100411d463cf87509acb3dcc83c84e1211930ee6558c3b060e3592614cc291a320c1c6464c1f98fa307c1838ce8984f340c6448307184d418e835907309be418a86bc1e700ca009286ac1f70092458c8ec89e4a1a3150c21050cfa3e60b22865c7d10a41431e1f18f14a18b5894a0496889df33b440f18ef89b8b37140df8050a1871c5c1f4441d8a76107214ad187052a4024ad44eeda4fa04fc09283e89b7f18e46df4d25997e349207ac1bd01ea285a253c4a71f3e17fc81844bf803a12fc7764f1f84064dca785cf0b1e3d430637b95f4883f2134337942d083d42fe9318ad1051d42f608a810d0b31411e306890897d3324c14e8be89fcf)) (q (ReplayFast.packedGroup 6 0x80c60e81d5198a4cec33286190a9e0cdc0b689ab15d107561028207040628cc35680b503721cb451d84c5154906561aa8d6d06aa333c8e58ccd1ae212840e787e9056a06540488275260e42e45e941958a9e472c666819508222ba41af81d50aa7334c2aa8cca8823153c8e58ccd0ad215bc7358cc719a6332c3fa91c70eda06b48b587a6856b472c66687e9039e0ad448a8919127a24d49c18bd3071647bcb668c5115d23dec6694195832a1044574454d8a9a1f943f38c828a9b33ec3f68c868a97320c2498c848a9315243f587e11a69152664a87dd193114f664a8d33060e30b2294ca0905b9146601d8e3c8a034dcc318939e89a70b64a20941a8983509429985ed1c4a134ca5889988963113ca2b44af8cde14cca609515003a134c50385df0f321b34a0c44ab895615dc2b58af289573f9467e417f8c6616a2030c60718061964652839080bb01041fb404983ee0124a15805d00c205fa230c24d12fa57aa221cad9053a2afa218cbef053a3262214c67b1fa50bfe0de82ff15a110964b590ca883f55a47a28658826304c417d417b805e05ea1fccd871971020e0418fd68763053c9b043af841617e217ec60d0cfa3c0a16dc7fd24990ade00c876484df0d8490d422383a6043409f81d300320d449d1921b013a25b20f6c1ed174e157c5c041ed8aa617520c4ca6f05a9060624184d282eb4cdc4b240ff820605d419c81ed23f203fc632833708161a1cb1d8c790fc618e40c48d970e4a0604377870b0e361e54a288c191afa324c0ed85c30e82126c4a5893506324dcc5e24181866e102c07f8c65020605d419c86872c7607b48fc87e30302062663c84910d021a243d585f91fba07dc7f34181866e03fc632810302ea0ce40f68687031258ec63c849123f218e416e822b29ca0b546f586e515321bac62e81810ba6476c60d910c8313382c3308223045505d619b80ff18ca05d40c491f882eb314462381752c760aa419b82db1b2e09bc15b42db82ea58ec2488c47060e36fa137c73b044609bc4038bbc84df124431c82a9014e46ec59d886e844704a42058c6f0c0e26da081cadb02ea58ec0f691f904de0aa4081846b039a03fc632833708161a24340893b06160c1cb1c8c5b1b2d040e07f8c650d0e2b6cb1d833701fe3194081963905b6088c6948b0285b72b6c15482fd0e260b7439d840b0d121a047f083bd13ae1b4c257410395b603fc63282db06160c1408142db95b658ec16d863d15d10b6e17e885905520b6a17ec49115d10b6e45189350d750ade24896390616216445189352c1509be39d87b70fd61ac413796391f0e0c2c3a3894d10b109be34a8ac10d262bec9b9820315960c1c42c88a1128e1e245744223a3f2074411187b906f60c1c6cb8ae90c72581c6a3869315823c7c57d42379e3e2b02111d1f90552124cb1c830b2cb507b607f8c65066e062620586890d023f420c0c4a102eb03fc3438c6482072c1c50c8d9681ff03fcadc8ada81ff0cfc4ae40f5836206f4879409f80a253541fb4041808200bc36586c90d86181c00c867f087e27cc4f780f501fe2d8404f40ff8a020ef4282409f8d921b2c0208019087e1b0c07a8607013e193407f802f13e62674b6888b10206092c20f854b25463a1a081d4bd0962423c7e0904321fe41747f790cd116e20bc15b40ff81ea00bc36186c90d96010400c843f13e619fc04f864d0c0e06e4125845f00e201bc52684311fe205d207ac6c3005e1b243658041003210fc4ce89f30cfe1a1c04f864d030252140c481750b1a07b420b81b90496117c038846720be25b407a80ff020616620f6c0410d96193400c86c303021b24017843f13de267404f8e81083e092c48082d88373461c9cf8dd4831319fc36186c9005e1b2c0208019087e27cc3038b608303181c3658041005e1b0c3648019087e27bc4ce8181077a0b620c0c6cb0082193436186070d0e00bc3648019087e27cc4f7899d030209dc16a4181803216340c089cd0a9a39540d6815f130d06062ca85910312043c0f24175a12205466af9294813f0b7c020864d043600bc36586c90d86181c00c867f087e2a1459389f3133a27bc17f9497139a460c17e81af281243ac124916911623bec82e91071f8243fc070885680972d2428c4041805e1b2c36486c30c0e006433f809f0f92010431289bb139a27cc8ed9090808305d402083550d96171436193170362119c0ff404182ea0104017867f013e1a1c02586cb0d8600640c081b903da09d411184612db245fc71887792046119c0d882eb013a054482f4223812222c48cf902b20423e847fc903b1d7e10ac1118cfd16ee338464487ed123602a411b87a88447088c6418c7b039e1f7c2d342238676088a0f6c04b005e19fc04f804102ea06040dc86870d9607b40ffc8b1208507b601786cb0d86119c23081b1037a021c4a28e310ef244b476a41b98d0e1b2c361833704e609dc0dc846708c2021c7188e9d1eed06e63ad88b11e4a3e848158ff90c0a01dc0dc8cd3199a547429441b99b5e381474e41818d9616320bad3f303021b2c2c6817500822cbc9cf88b1021a010459786cb0b1a00bc33f809f0d0e1b0c30381ed0c96368c0dc923f04e642fa0f6cb2f244e3eea0dcc7c90d961b2436186070032192c22189bd1b46273417589ef098212ac8574181828205d69f986c30082) (q (ReplayFast.packedGroup 6 0x50f4605478980323d8a0cac1951ea11d96017860900821e7c7528beb0cda25dc030474789ca3e4239ac7172069004e205872f00251c06037813a8d731f84292d3f11006254c07b888f1db20b62196c8a3126a227c49e86b90bf614920bac263065a06dc0ba46eb80de01c40ae46c9840a3d6a363c2bd21ad0d6e15080a706b50a5e14b84a08d8701bc03880248d67189c3804683933e1d5a33ec7eb1d21089e026861f044e4ba233ac1c91b3d19ce2748a8709ce444a332c02f1311197e0178f54850b1a5414241d58c0e075434080210c0e197c13a866502aa40445708eb11e36128433d8437203519961328a67281e4dcc24d8cd48cbf181c80c81551f7e197c2f3862712fd197e34086070816196418b8145187d19463d585f68c9b29a4039464b8bce1eac10b4445825627dc22246338b721e5c2cc461d808229521d8c767076117f62fe95c4852b02d414a44bf801e12fa30cc02f12e118161bc81548bab1f3c81445c3815e5a620acc1591e1d169e4168c4e86ef0ddc7884555993a3baa284c7f10d0514060f48f8a888705843bc89d48823122c2398cdc850f1cac3ab41938ff21d5c6a58be482ab00646038b2f05860a1c6038b2f003205543f886850cfe01040c9829d157e094e1b095db021a074c62d95df2bd6094c7284193850e301c0aa87f117b240dc597804103262f748f087e7067e09541a6c069152d08f600c8c5a82ab0a1c14e8155157e301c5979267087a11ac0c98bdd23c21f9c3438041206e2f8c12a856d012e0cfc03487a9034635aa0aac287053a301c5979267087a11ac0c98bdd03a247843f3801906c21a1c5f18685008240dc126856b0b6a245449e88d11776055411e897d0eb6097410042a580e2094e90d8252834309fc710897b041228220c9c193180e2cbc93387fd087a125c143829d157e4a1c5f181a117760d3477882a48327301c59792670ffa10f424b828703260a743438be2832740dc14381930aee0cfc14e8bd512922f6a15fc06911110a1e6038b2f0822499c15f843d0ffa320c0e791e10d0e32243ed8bc3014e010481b824d091215ac12a81f72a2e16d403486ef122610343d48ee3236e2b6404887b306c20a1a21ec0410da10afe60382bf0d0e322215fc46b082247845e1836f180e1f6c15f8c830326125c81b8c8118f6167c3b0855f0d364c7caa288e3188a09ac3df8c130e4654e452242bf882247843ed846b165e2f0c0538019057e0d844d5810d111207942a78069077b02443d442bf882247843ed8b2f1786029c6038ad9008240dc12a80690819064e60390370ffa064c19b836106960afc56c8c450aee0d5c3b1883912b610448f0892506e631f20c9c2bf180e2cbc1de91e10fb640dc0c981c7087a2b620c9d2670ffa064c0488443188a4eecaff8ad8888709d48f641938ffa064c13c86850cfe010456c82570da209347c18497188a1b1c3bc897c887b04343c14411965e301c1dec01905850afe60387fd057e0dce0ed957686ab1de450e804108c10afe00c8c07165e0afc161c5090cad0afe60387fd03b617042a78a312bfe478414e844317ae2f8c37b81a1127e2eec1838a1d17610ad608682599c2a0afc6c041a1a06e0cec3b191e10fce073414e825917621c941838c4b114a068441c82ad06ae2afc086836105a509663be82b504b22afa15ac7ab100a0a966c095da852f1a8424c426b86da1f6c39287be84a7043c52541f58fc61f7468141b38cea094a0c8c661029b59fcb5640218d0e1a240ca8c79032205340d980210c9203fc1aa9481052d06ce51986890d021a1c0ca8c79032205347e48ccf16d60a946688f990cc20c2c80e4191832a31e43438ccf0552065463c81b315d207243438ccf0fd60e0c451893503ea0644a1a8693056a33120c8c3630c6a065451986870d121a04807826b16d63e640c88e3484d7086c1358f9c856b11ac3438ccf14661a0434686950d662f4c1bb850124c20c5c139902683eb072465d92b70f661a343498bd3119e3314628926104ae35da0d9c19518f21a1c667928706ce12846b882a9204105360ca8c790d0e333c154868703664a1c0a641b384d60cdc0d9821b032a28cc344868101fe0ad416a8fe1057630740fa41b386e606cc1614373832a31e4343909c8587065463c802115d2072431a8687199e0dcc21e8bd28367008410d819514660cdc07f876f1da606cc1258c190c4e0b5416189d28367008405f81b286e7065463c802115d2072431a8687199e28cc340837706aa4d143468693062e3314313937286ab065426e80fe856b2dac60c824c84d71a241b181d483671a241b181b303ab0ee41de8fea83671a1c0d9819518f2333c1548363056a3e740ca8687199e2dac07f84dd17a60754235826a83670d8c08681b2856b065463c8687199e0aa4785426b8122333c5e98695029a065463c82a90fd60cdc13581f712ce46dc49886b90c6a0ad40eb810d20590ad619b8091032a28cc78380ff183209a412a80590a5109ae0ca814d012209ac3f9928701fe1a241b9876f049a59644fd426b866e065463c8cd306763144126827904d60f220eac0a7032a31e415481cd0fd64e0c9fe893903ee209c0688069049505360ca8c79199e0aa40e68ccd1ae212840a68f4717a505360ca8c790552405c66681cd03aa4dcc0a68cc483ab33340ca8c790552) (ReplayFast.packedGroup 6 0x28405c80bd25ba0a4c449889503ee230c442894710720bdc200896902de0abc2f143cd824616841b580451a2206ac6458895230249821d9c7cf0d561ab4aae8c8b0dae323a1aac10f05f3006408682a786aa2222147c2a9253e324caea81752bb61bbc84f82898c7235f20bacc931932311c97f8ada821f043c94f83cc821f4fcc144828f02ea043c39d8045054e0ecc17c849887671a8c926913d20a50be602282a70f5649849b986850a010a9e0ba8b81021e0a3c5b58b590fce4f0448b8947091e1cec0228c2f167e539c25b8635249a1a1c24c8b8724c20cec1318b4c851f05d4022810f0e760a241478c2f05f10a3e02286a327261f0c00c82a7051e00341cfca0902810be63f88b8716b21f0472c8c77169a0cec78c8ac716d50a9e4ca8044851f01143519393003204a40ca817505122e0402286a30c9a2dac01e848f027e06c493192b904ae1a1c54f428980821d220cac129000505d6087873b008a05d4b4d900126e505d60ba8685032a500c02094c2832b01141c6810f0e760a3c61781751ea20654144822922760e7a0cac045071a19fc3428687051e065418a81750ffa1a8c087873b037e438c326803d008208a4903897913ba179c8e8932f06e647dc6c082a6851f05d4087873b00321a1433f8a85051e489c954428f808a006433f86850452083c3284289a272342212ec1db24f906560ba8045071a1a8c00c825d04c64ae414781b7036206f41448194854f111c7564195808a1a8c1c6825d032a0ab41a583b284bb0a8c6234195808a0e34087873b185e1a8c4678263051e07dc0ca90d50c7e0a8c60a916d2bd905d6022838d0d46043c39d8b6b16f209745a68263051e3acc0fb82a7185e2cfc85f87250c5e0d2c0ba82ad05e2221c99788ff25922df2153c0450d464ae40de81b1036e098c14780190513083c144877313750a26107884705f20a2212ecb7916d609745bf82a7008a1ff435180190d0a19fc5428b27139a3d0c107935a854f11e4054838d16b207344d387fd021e1cec6178b3f0d0e2e1c3b1833b084e03745bd89f516f909761c68b59021e1cec3b3825d185e076c2df854f039a1a1c7868b8684bb148c18a80450ffa1a8c00c93930d0e1a1433f8a85164e1dec374864b1b19043e087825d00820f3212ed483170a0a9c1518d3327e6325a0e2cb0718c64bfc69b410f808a043c0e28b851a6e0a9c1518d33192e1a8c975838d071654d42358d2f18c64bfc58341c594ee07120e8c9c11cf9043e343810f038b520c1e6410f9a660a9c5c24045a53e0fe4017844d0032074402281c500821a1c2188255021e0554037824d1b2a0cfc33f86852c3608f4af5943104ba2fa43fe81db2d3616fc52c80050696254212ec33f0ade53a418883071005094e3fe8372838b01140e881c51b2a161c5f482530f8614940aa848f04ba12f43919502821f043c12a835586c201c43c44253808a07146ca858717d2074400c844d0fea094c3908687265e323c391815504ba0d52390c045038a36542c38be903a21c840aa852504bb18d412e8d7c8a4b07146ca844d0d0e1fd400c835484a711343fa82c7087a11ac0e28d9500320f0c25e867f0d0e094a25ec045038a36542c38be9039e07443f2810f03a618d40aa93c1118a245c03488fb27b6458c64792c718290d5633f82538d0a094a0e2cbc506de01140e8844d0fea0b1c0e283c300820d545f487fd06e60ae4b4d843d192210c464596b708d6167c3ed87610d364b3c471826b0f7e59a460a4355838a0f0c0aa8bc5008a074400c87e52782123c48988dd259e322c1aa84bd07b626ea1aac1d10fca05549e0891711f607141e18c8f230e0d5496392a9182907160e28355889a1f0c3e48019008219fc3428a8508c10716020802f03a211343fa82c70d0e10c43ed8155178a029c1b7804506aa2fa43fe8373265e5a6c21e87d71a3a323c645846b0eb61c8c34d92e103890d563ed80192782491c12a8115188e01a403780710696542c1698091058209a401241d18fea579a022c019089a1fd40e88c97191a1a1c64c87db008a0954aef824d00de07c46ca81c70aea0b841aa8337069614946234355805e01bc29482dd02f604dc09c808504f10b8672895eb0f5636020f8c02f06c2576c08681d3138a394412c89e4808b11343fa86870ca601141b095db021a4a0a022c6350fea074464b8c8d0d0e3e0464c8d95038e15d402287c30ffa2fa44b09223188e1c947378c14808b00bc0e88c8d089a1fd41638687193236542ba8c971f022f147cb80450492444c2cb83551fee311c13e88e8808b074464687f50d0e32646ca85751f020114ab641d18d0e10c4170802f0fea579422687e700320b1c3be86f703a22fa43fe804500de010433f8685208e094c6ca81c9067e15d43ce852510050116017844d0fea0b1c3fe843d092e1df40aa82552996496c7cb8045196107463fa95e50dee11343f3801903a254b40f88917128e0df4401806f111209546ca8635067e219c3d8874090070a745de8bb304fe388450447f58032113416183f880270d2c00947b98d4210f2024c22904361ee482087f52062420c21590550092244412047b98f7240c43fac22904363cac12047b99f4e08a410d824100b219bc1d081e70b9a546c8718073090200f4796843720aa53047b796111d851ede08a92188f2f)))) (q (q (ReplayFast.packedGroup 6 0x123c00394d901822224343825515862ffc32992ff245e08f45df814714a109665fc8bfd178e2f9c3f282b5152e2b0c086868706c2096215ac2b515860cfc21ec68717fd0ad619b8687056907c65e38bbf25b20cec9438bfe81fb03f452b8bfa82bb1a843fe843c81fb03f41c68bc681fb2f5c2488bfd0fc6001c1bc82a91b7e0c2c18381db16622ed409487f503e24c2c8b18ac30222040450b8a4301fa082409889b307be0ab415d82cf05961ba45df80930ba62ffa07ec1470222001c07b8ac306f2057424192d917ee03f42b08be683e32ff41bc8bd7092236fc1858b31060e2ed43fa812903b6001c038806f0952200c94382af142e07c40964803892236fc1858b3100de01c41838bb50c722b0c09482a906f2001c09f90791412285c710879d25b211a434692788feb28aca65953929e24644165810d04924b641678a728fe31c64385899a8faf1f749dd47bf8f42102c17e47b182920c8a1e3cbc717f60f1c5f847a981ee28aa23fc0a9111a360c03c930e888b2bec23f8b04805f00bc22244c1805e1302341c02f0d0512be01784ae82ff00bc0bf42fd805e0bf2030c02f00c11e760178900810b00bc0424371805e0dc2025c02f00950c5e01783168f2700bc8754791805e279a3bdc02f21d91dce0178a888bd700bc2f54215805e08523b4c02f208d1d1e0178eca89e300bc2784183805e060a3a0c02f16c11cd60178a028e4300bc6a644cd805e133237dc02f0df5142601785088dd300bc76346e7805e2eda372c02f144d1b5e0178ee48da700bc3c845a9805e16a233bc02f0ced116e017845a8cf300bc7224651805e1e4a325c02f16c50f9601783e48bc700bc54e45a5805e29822c7c02f12e5161e01785a48a7b00bc50a44ad805e12b2292c02f13fd140601789ec89c700bc4f244bd805e276a25bc02f22a111d601789a488cb00bc4ce444d805e2a32218c2a909265362213d38f097656ca1e6c05b12210f06017828b0cf10ece0868a4a866b00ec69542f589ce1d1a172c1db00523ba40a08143299613ec093907b07f60fbc84c940921090b5e08681e4823b4aa4617400f801e047486142a79a4a32fc5ab42a5801a00741fc41c5801a0a920dcc8a1113a221444792b105e9043e33f86850d46006413192b9230a06dc10385f710161b9419a40bd8e161c642fb4045817a043c022815380820952071c01914110116087807100de011400c80e302a602f435183f9003a292a071c0450032043c07180ad017a01040de8071049a081c0db806f054e26ea071c02f021e011405e8041049a081c03886a30032498c0dc87fd03b60fe44dd827301c60b5a0dcc0bd0d0e011408780bd24c609d40208807049a1a8c0e28ff5021e0114103961b00e201bc00c81b90256147c8ed94d521e2119420b8a048373043c022820704360f8c0dc8051109a28e20e2c0bd021e4fcc0208045100e498c00c86710c3a0714b0d821b0d9a0b941f195c30d3d0b9601780450032043c05e92630ce2010412682070d461a1437342c9805e021472241c584ae586c0228c1d04c609cc07f9631038a0b241838c4715b6324c44b8c988593303c5658c2b112e30c20e2c1c51a5d0abe01781d314a50a9e50493ee854b007480341f9805e05040388e4482eb076c4c340bda53e043c022828f01d602f40ba81f906c610047f582d305ba14f468b941b0dc21c64164899b001e02d41e08d0d0936359423c909e83f305d405e929f192a0734022810f01d631841478019153642dc0fc82a5160a0abc686926126e6095c979888f113a255c29e87170282092409042a583a622241b082a483f302f408781750032345c0fc82a7160907e6022810f253e03ac05e8c61216e1d8c54d854902ea32540e6828f185a15d41578d0d24c2095c9798f851126223c47d889d12a6255c3c2853d0dde138c26981f92d9e3482157c045021e4a7c07580bd18c205240ba8c95039a0a3c616844101520abc515909f107a3482157c47125fe34b20bac045021e4a7c07580bd18c20a3c6168c9501ee0404088810d022a0fe407f8b051a2e1a343568d0d0b460abc2a48175216d0abe02286ad0d56043c10d877d06c61a244e78b4305aa46740108a3f0da6126c23c82af20c502f6022810f01d602f2157c3070b1d05d60e483690ec655ac2ba892311f20b94a3340eb80320d2c26e82630d6a0e4413681591d661dc4504802505ba01c428b8768817b0aa494f810f008a02f464b83b3079a03ac0ed82af028103ae017810f253e0aa405e8c97076610041e6909f0922011400c8c930fd205d40e9888906c226ac90d806900de01c439a82d30a9e272473080eb012202843d4440186c657221e6d29f055202f464b83b3213e124402280190d561ab4353802b0936576c16e965906c605d21d9c10f213e311c02280f702020444086811507f203fc56d8c8d0d5a0524645849b08ea596464940bda53e0aa46238045021e0a3c60a80bd06c60f34aed82dd29ca03fc56d80f70202044464681c702920fe490e8c93076600821fcd0b513b10f36022810f0e161c641aacf5d13350a3ea7182030f9e092c149812d101102f694f82a9188e32643b18c150e4a0a3c1aa80ff15b6427c2488149038e076c154929f021e011484f83b3017a323ca6582afa0f201bc03889a0817b18e40a481c70e4a0aa40228123079a) (ReplayFast.packedGroup 6 0x389c25a8eaf0cde19c42638e3b1cce380cb7484af11a5131e71380450cde12d413ec42d1d1d07a60f481e7000e36c413e8dac896b009c6e143d187da3a641e8437d886e3a9a0bfc5a902fe14e44e685350c620df222bc0271d5e389c22b8e72895f214c6f2845b8c0608c4a684457adce370c26f880d09ae01142168e8f095e3a6a212d1ab07a1009e22b8ddf1d5e09dc42182751bfe009ca3584250942385c7158db50c0e21248ad96e91c3645fc2e9941888af09dc01382750b421674a35845b105620744208db51092456cb74881b0cde515c8bf926108ae4f645e5445784ee472c2e9840917920f2422b445b84ee128424d91cb24c210245e4845708b6092c31396ad08731fe421c445b887a128222bc255087b05ec515402784ea3abc21e86cb004e37fc7158425a8d6377c70b8039123a21248ac915b2dd2386c2588e19033f0fb41e8402784ea10f4013849924c251ac02286cd0d961b14048819f0f5e16842ce82770d0a19fc343845723da10946388d6f18024eec14e8b1b2a6a32ba212c0190b521f440bf89cd0c6231d422d8155096a027421284c70a7e396a25ac0bf1179116e63a93172a6a06bc0d88e01234a148422d846888af167c2ce8c05053a474c6594027887a51ac36686cb0d8a006475785a30b3e168424b82770d0a19fc34391cb08ae350c64f874f0b520a74151802717e62e2469d82a5021e434428344578d0e19fc3428277087a125c02286cd04ea02442d1819f0f5e16848f695ff08ae2c2c63393bb1a91115ea1586cd0d8a00642d487d1139a115c318932e88af51ac3658519044910f621e87fd28d6210413a882b1d5e207401c891d1092456cb74881b0f72515a21ed46b108209d44158eaf0b3a09dc343881d0a6200e448e884922b65ba440d945722fe1a848f6804125d6576c56a43d3893238142dc83e4878f189436584a12d5a54149e843b38b46168402683ef07a508762d185a1043a277a1bece390ee50c4e8ed932f03b61fe4b638a2f2cb10b960bd809d0f110b863a88713062650ba15bcc3f0cd61c3c5f542b188ca0b62157c525099a115c24d86a30faa54ec26742478e7e5124a274183839a43920bed11b0f2d042e0e988df03a605f41238183021604fc0da82af00763a22157c247030605f40e9810b027e049400c826f0049060e00c800b002a049c0c18a4a848f0064123800b002a0eca123c17d03a616fc0f88019021604fca1f812500763d82085c019021604dc15741f183a600640de8055015e26420c6c01900e201bc157417d821a480409391d903a60d8415b818c81fb126c9b9953c81bb1cc4906404f809e520c07e81f101ba2d745e38b31009e0c140be8bb511e236420f8c0fd0c6a2f1c0f88bff0fc2073406e8b5d17ae2cc4035804f000e0e1445088a5113e2184413893d048a22ac0fb8bf11b220c0c12386ef0e0e30843ad82b11586088c0e9810d06c241e4a5d42b18fc2013c19f87850a9e15bcb638bf8848f2f1c06e8b5d03e22ffc07e8247009e3c849e895db17f62fe49618ac2848f18d43f081cd17ae0374598806b009e1cec397872d0e962ed45fa8305070a22844528861110a20e412392df055a576c16a82d915860cdc1a580f7207a2efc0a48357056205bc6db85f281fb0374598804f23ba0b843e180fc85c303745ae8b3117ae013c73e8bfb0c7a41420f8c0dd1662013c3f781f1285e477407ec72f01f907c602780dd03431314343872b2c390376027800701ba0b0c5fd40dd809e520c5e381cd28b606845fc87f92d8e153c06e8ac304464a1caff81f117fe46f45fb40dd809e520c5e3800701ba2ffc3a182b5898a1cac4e941a1809e520ca2d8bd709222f1c00396930862246449a81a104462b0c9618bff0fde1c4c344868114f218d435d42138256074c15790f3235106865df804f29062f1c19d92d917fe1c4caed417d809e0c145da872f247e44c473784c5055a2b0c5df809317fd03f6109822881bb487c5f3404f81fa2fc45eb847917fa013c5fc87e5039e16dc48f88a701ba4fcc5e38d6916621a1c5ff817d1586576c086836105c2194c7bc417d800e3a5497f8307177e2ed41a581a081bb2ff45eb82b517f1013e0278bfd01fa0df49f9849a809f03f45fe817d16ba54f416386850ffa013c56192870aa2576a027cbfd01fa2f1c0be8bd717e211e405481db2a7a2f9c2df854f009e03745fa843d012e076c19f928900d246a206ec1cd17e202a45eb8479138e0f1417280dd17690b9680a9084809f0c1c1bd8bb524fa043409480f71586050c034804e82fb2f1c3f381db17e22f5c1e387fd0b822f9c0be8bf5078a0b941838bb524fa043480a812902222b0c32f955085cb02a423c96a104b301a4172417d97ce1f9c0e68bf101522f5c23c812b08da09641c296a1114a01a441393db019e025c561817d2c4a5a2429e8eb684b30c1c12c43c7978e2fc45fd8639034e22d45fa806929950df65f88bd70b8a1634a9e8bc7078e2fec0d3830717ea09666f78bb481e304ac0ed844f08a603c453d40fd97ae2ff407e8bf904b20ad694f8bfb0c721f949e08919126a123ca9e86ba84b303f45fc8bd717fa1f949e0891f114e245c4a3848f27e62f1c12c8bb5060e0df4b2d84b50dde1a1caed8cb684b32fe45eb8bfd27e62f1c12c82b50fca4f0448f88a7178e35a4598806917ce)) (q (ReplayFast.packedGroup 6 0x24000911909e63a6a004c001004e4fa47398001004e00cc27084d91bb23a9c16782d11c6e39748d38e2d01023a3c0048e0c806700cc259807b004e37641678e36806723b443c83b300f2067c0008d9d1bfa1d347554001804e00cc406804d02da030474180011bb2138425981e911da3aac43c807903ce37f2000c027101a05b402580010b76023474d40c1901a00040b6844f04c2012a046c5331c4a1dea025c04d1bb23a9c0008027101a05b4337808d24de012c0198dc30b3e168421b816915fa2c040978afe809700cc02584e71d4d012e0268dd88003000402582471b8500062d1859d0386342c2d08d1f008a296c0bf80e10a9e012c40680270dde00043dd87b50f5e33340e880c108aa0f6c12192cd18be059c2c18d31067a1e144ac89350e1a1c5c6979605137634b20b3c027009603840bf804d1b8616643d18dd902ce3972121c4ef0a6a144c3198d12818303840258027018213bc3cf85988183070c06041d18b3a070c2d18d0b01c22034299844f0181070e0bf80971b8505fe40684a1009616744c985a3161a168458d80e1101a009c350860d0d9a1b2c33f817e81c3012c0198dc30b3a03841be8b0281c3370c04b80450386370c04b80e0838705a471440e1808a01346e7404b809a50fc013879f0c1a0c8c0198dc30b3e16740708d270b2210b4277804b28323a3a025c59d0b3e16846b38a8f004e183440684ad0cfe26ec1ed804a81c3009c191880d0066161407084a10f3e183436686a10082239c2a841af8e5a0c4a026c04d02db00cc6e1827d00ed030653680c0825f27d43e18242809b04bc40680270c1a19bc046804d09ee074400c816d0386012c0d7844f0b8212620b6c0331b8616842ce816d06fa347a0b6c80d1b86168c2d0849724de05b20e8c0270cde56fc38d8026809b009c406866f009a023630687950d9a1a2a026c033101a009c0468451009a0384337860d03a21e843c6840b0b5103862d0859d01c107464068027011a1144337860d0d162554366801903a21da2046d16705a209e2026c66f101a009c306804d092e56fc00c87f30f421e342d285f712fa0232097c80d004e04bc12f84970f3e19bcadf425f804e13f401985a10b3a097c070c0e119d9097e406812f089e009c9278a6c825f009c27e924f05fa097c097871d0db6514217ec2fd0647126440642fd901a098620e8e050b7616e429e83e484bf00cc2d185a11a72341c1d18cd681c316842ce8d1f0746354a026c2cf004d00ce0198e7301c2370c40680270c220ee427c84d7280613fc6ec8d9d1d4e3aac02683f51d1e375c74142478b3e16746938097163900ce0138e730066184433783b91172010400888810e220bf2019c0271ce618446e18033048e206c36587a12c9a2fac3368c2118dd091e01384ff04be373c09982471bb5097e013813304be135c279804d1d3e12cc47788cd2dd209cc707425f915a009a019c0271ce6184427f8dc302660ee431b84d704be0984026842f006509862cf8dd31cae37a41ee8e8a84bf167c6f98ddb1cbe0f7474f4247885e01120f3c62703ce1b2cb0e96ad0cde1be41e442438f82109a11fc6cb0499075e227805b07a505b658580971a0d0386739880d01c2009c2d1859f0b421674308816d047e153c12181d719e2336c6768a3d1bee055c4e889a9031e0f6c7ea41d782da52940eb818f02ae009c308859f0b4233ac1dc863727ba2012121c16d0a9e5294013859f0b42375c12181d7031e055c67586370a35090e6eb816d0a9e529401386110b3e16842ce83b919e2090c676423f804e04cc753416d9b86009c30881330772452c31b801102da37640b48ea682db009c09986110b46167c2d0859d15d62bcc5778af102da0f6c6eb854481c3009c27f8e7280f71b64070807a83d30fb42129478834b19b4610416da7521f0c4fa40c18b42167468f40798b461684a89404d80f2168c2cf842f121a013203bc0451c4d01362cf859d085e15e2019c0451b9d009e75780271c4e00cc03b804d0c1e500c0608d9c809b20340f4860f280636246eb8dbb009a19bc2d185a110ea37ac0068da71b563a0449b8451109245641eb83d91b8e184c365831712a901de0138dc31d1e00cc7578e27254621d4022860f280610bc03b8e651b3213b46d04077808a10bc6f592a309ae01dc74d84ed1d4d01de03c85a30b3e5b8447a88ef1062214c46696e90826172403b8dc90466534203bcea1126e37841398ddc8067203471384b500ee01142168e8f0066391c72e84c71c4e0dec755866f1d5e115c03b84c71c4e08fc39f83d11d06113c20d81210b4616746a08d5129ea3282019ce47098e3aac03b84b51c4e0114216843704e60cdc26384571d5e168c2ce823f0e7e0f440198de91be6379c337844f083604846a0857d1aa100ce39f8045086e00cc3da81a50f5e116c130890b1092213c2e89153125e172c3c38953111e0c8c8f38e0c80ef131c25a84571c4e3abc73c8e3b0bf608fc0b682731bca380c018845b04c201dc42485d10b9e454c12f82a1048d05b67578e27096a38ec2638e7908ae009c2d1859f1ca605b473a8de504f2116c13088490ba21b548ad8e6d0b36399c03c841282db167c2ce877f02da12bc487857a898f389c36584b5098e0114030837d1ce5131e26386cb0c0e1a2c3f784cf8ea6133600c89c0898f) (q (ReplayFast.packedGroup 6 0x2c1443e8ac103ba2c0c3fe81cd0f5600243f38379130601145698103070622748db888f010e07dc1cd8afb092e10fa043c7fd03b604a4047898325520bec09687c90f9e0ab44078b0104a61b9c117807100de3fcc2418087004908be75a94530449082e0478aff001201140d38afb046e124431c81cd06f20114053886f053e07dc19b897b01fd07761bc81dd160a10c4b49833701fe244c4bd8393236e080c12b91c91581077600487e710fa2b0457480a706f2011424793c129b2244c19b80ff236e3b42047d29f15b6082c574808f16064a7c56d804505e5023e94f8adb011e002209ecc3923b900260048b0505322c1c022813d03ba520c0948b191b225a7c56d81f715821a540538667057603fa0eecb0703ba520c56d41dd95960a640048b050926073c2d68b0705ea2bfc091872715d212849e18e8d268e2bec1e1939f239a2b0209ec29900122c142d68b07008a2ab416b8adb05ea2bfc0ee813d15961c9c18288551142227444291b7277e0a6c168413d960e0024582829905ae2b6c24980450252542409e41dd960e002458282990b5a0b5c56d82f515fe2ab40ee82fd159507760048b0515f61a4c14c8493039e01140918727060a21541e581dd114208bc8f242fd82522c1c0048b0505322b6ca84810308610b5ea418b0685a33b845604009960e260c0044299960e03cc581425988f212e20eecb050fd6011457d84450d8103ce07981bba53e2b6a079c1bb01e62ab416b829915f6077412c429983765964220849a837703cc556965908d6295c5748afb00d60e3456d88ab103e209446e88a30376077618282d0837707340548045070a0a643d6927315fd03ceb6387f9008a077456d80f30376295c32b804115d21f240908501026658420ddc1dd15b603cc0ed82fd161228c4189939503750c4e24d965885fb077456d9659062603fc07582fc8627077456d8b050fd6290456580f315fe1c9c0e6836d2d8e153c3fc80450706227444f893d062600dc3c286950d261bbc5608afb02421d4c05a86550e52266a189c1dd15b6073458287eb008a0e0c4518935114a2394b2c846b2d8e153c4c089850f661d743b187610ebe1afc1968ad30c6a11fc42d8afb037602d495c420b808a0de457480f3160e023c1838b031596123c39c8e6f027b040ca6c40f38e5a0b5c0208e7c811f04ac02281db011e295c57d8ae90b7e03cc14c8069027a50cc020968881e70c1c6f78aca811f076c017812b130628aca65803d06260c1c1858acb155a4644a789183041626b49bd811501e653543ce80af02be02140474313960a2ba42488dbe85af2c1417a965905ae0bf60dd849a85eb2c0c17e891f114e07f41e182f515f6260cb67840706f21fac022966d01fe260c18191cd25722b0217ecb03092621fa17ac7eb008a1af216bd65909360b26b6387f903b65b3c0fe86ad09e24e820ddc7f92d8e260c18181bb03fa5b3c2788a2a83772ba45828ac1115e2ab45208acb2cb211ac3f58983008a2bfc3938123059206ecb3642c983b641e43fc8379008a0cdc07f82c900d201bc03886eb2376009450b8a7b0c6a1d5c8ee8e3f0ba90b260ed96c70282050ca198127218906ee45088a5114623ec41389350a2222a41fa81ba84b32ba4b2c846b2d8e2c1442c88a5104e0b24560825911510b265828859114222143fc8aff0d5a02d41648d1313622b2c09196c085930b24168d6a715950b2605a86ad10b2228444288fb2d8e2bfc9df81f720120b2423485390cf50b2657f83c3258d0a660e6804501520a6436091ad0a561eb440f8b0711ba4c9c0fe429988f22ba20efc097030504fe0d681de81a7006409591a923b604fc02d85cd01a506ce3568eb32c5a06ca13ec4d71516111a135c01520c1097e2b58b9a848f12642e6810b017d015602a846884873d9c2758fcc844f04e4164421d891e12242a941e983b6290a0f3d06705460a620c6c18d2615074622a83e08387006434e41ab84f6001c4c64001800209aa0d2c0010ed5067e00091c482ff00048af416d80024fea0b4c001107d059e00081aa81c3000440840c18002258a01cc00112bd00de0008920806b00d401b8f9e806b00e401a8f68811b0d944d54087810e290a041c1d3031e52940db818d23b101ee1b282d7013a04341b2878880ef0d0c022404d89d219cc17a8f8c8097121487a402da62617f2013c04114ed002633f861c8003012c0008ea700121d940134001811a2034000807680130024741880d010601a4013804b005a391c6f882411d3639046ec82cf1c6e006c479807a805b37c401386df0106012c0168069048203047558ea707f613bc026860d28a21cec00d93151092184c8ad879b2dd23832060c04b01063aac1fd89410003000421584b11d1d02360048e828107391c6ce804b1d5637c411c808314ba234a041c001101a00247418083011a3a3a025c0271ce6184400091711ce5002602580091d56067c45f8df110a651bc723408dadd209d47064009804e002436f804100f302343d080790816268a046cc9d072200ca03cc7bf0f1a3082019c9a30c125ab40d285f6801300240198e6d00f236641d988bb119a22fc40988150002009c13a8e231c12089cb748df903ce3a2a03cc0410012009c304800104ea27a47048ded1bf20874711404d80023a9c2608e8e809739cc019c0270c22) (ReplayFast.packedGroup 6 0x54d403d8b67175a4a8c022857102162e9424c83112a422d4ca5c859087cb2eb455c8ba916ce487c5c243e196a639ec5cf43dd989239ec65143d98e0e1c544cd43bbad120eecb1043d79e3e0f5624d9042878f0d8cade8ea30e6e14ba1dcc4a120850ede0229610864f076ca29908d0771003e022800f20850c7e5c08b8703da15bca578008801f003c6f58237008a0edca01934d0bb61844aa682d905ba0cdc156806908d601146c783d1192e07341e388a5113a209c44791ad01a222a468781a317da1ab4534829324c20c9c12b831f18c50f461c693f309410f1e022966d250a1f8469782b91a6d0ede11b8045028213fcaa6825504822e121d4c3a9125108de11b8df50241010e307804284c3113c1308498874f05ec79343a580f20b7219ac0a71a8e5a4c31a833512250e6605381cd0fd659b414f889d0c6a0cd68db839904a10a1634a881f104e46dc49c828526a61afa197c32f0aee15cc655432f95ce15c456e432389223252172c49f21550b46a9c834b206500460058011001a282211ec2d705a1022e3ce8a08804b285c012808b10b908ee2cc87cc8117022c53d422f898a0d8c3118b4283cb53c436393b083c72e8c5b28f9329d1075e69e8f6483132a0c24884791a19061e03d8008812b1f843828094828b00cc0aa405580b6015207ec00d0669034e09580d30a3d031e0a0840b03ca00ec525401f803e363a042c6890416031c07a824d0f4a1e643cf8085031103d630382d0818f1e643c7879f187e26c2042c66b047901d667f82a9190d00ce07a961b0065014e31c90b08067592435186ab08ee0064019814513f900ce35187c523a628a4b2482290f9e4aa40df937300d24e7401994f905522d6c44d8b5e80671a8c3e291d3145259240df8fdf0d464e32014d019008a031c7748029280640647d880c71dd241ec0298f391af210b4219908b211e075c84280330d62010452f909880a741ec029827720da09d47fd90191f62031c7748029006602fca158d450d6219fc020817b00ea146484590990e923dd43348a5f2ca621ac842909520ae18c4aa9405384ee031c1728ee88067031c7748029030e078ca01907b0066126c04280532b86016c227908b085a3ce428c843d230d014e0c38029018e3ba40f1940320f602141d383a5074600cc24d89e9045e3f6c84280530c3e40641c6937301fa2f347d8881924ee09d49ef85891af100ce84780332329078e04280c71dd200a40f1940320f5078e0c380290742078c79c8d79086610b4847908b093616ec2dc866f283211447ff845314624664752878f250e16243d2867b0dae5aa41998c5515da41b419c8c7c83c709d47d89019071a3fec6da8155109209ec930915303c6515c845418789420f1a019c0c71dd200cca5e907a806740640638ee90082061c847823b04363f6c7d888b7109221ec1918019065e4214312845f1ae20104b56872d2afe00cc9e8432f9f6222dc424915907420fac1ea869f02aa11041c6943686473f6c0638ee904f64dcc8bd94df210908ee0df88f7273e19840ead65908e1061e12486272c39031e11d90990082031c03cc0791c161c0c35a40c78476426402083b7018e423c13a83d720f601a40c383d107de092c84286270d9e019419196ac830f426c11d909900820edc13a83d720f63ec40348e97003621444598ea91446135c27296a91eea425c0c3827727b241b419781d505d50f5e11d909900d20f5a1dbc069076d08ee11d80c7211d08ee31a8069005208ec8b88f3904aa0f6211dd07b07f618d403482411f620f747ed8e4f0d3e21248ac83e12116546c842823b1b5239321f0cfb11c9e21248a9863500d20f747ed842d1e7209d480c82551c3a3fec8428e3303c50f767d880692032186c1db946b20f50f6684c83d11dd200a48a583d9001a3ec484584f51d02393c84284411b790f660148085085e425c27d814087af0f5c77480c7818e40621ebc00f211d0f461e883d39bd605021e8cee920f60fec1e8804121310f4601483ef07f64214b28909880671b7c01943c79ae2423a1d9c1ab05210ebe6b094fb194e0c2c5c8820b2d590df66ad84891a2d03be19b80ef05a504be2be812e86cb17942ee82d08663095c7c1432d853a59b214bd0a305a108de3058043a80635d2007c60b22960a5c1dc86cb046e010cb268c6f09424f44397800e8087182c8a58011052e268c1dc86cb046e003402189d30c4e188c9c686d30c8e3e5425042978c160ee43658237229600442f385ed1c161ca435a858f27a20a5a191c4a109364f443fc92610e5e1e0212fc47315d6336451b8ce0822f3b9c08b829283db07b45bf825f17410c16a638ba70ae22e3a17ec2fd15f2158c2b08cd285fb332c85d8cf685eb121480542f3a59a144c3ac42d78c0e0952168c0410cb10a6e0a48167112a0c9210bc6e5042d03d632680f505250a6611a8d5c846f01e438486b4845f18941e38ffd2d5a308436e8078841700642ed85e5075d0776aa98d9a8377025c02241698746553a096c5771e124c02081c0512c36437a047c04104a1021e9a4816880130024042c045203100260dd8009130601143f3830706162b2c556812903ba2c0c0ed8ae904162c1443e8ac1010e39bc15d87c9244a07dc104808f236e2274b36833707260cc404286eb14123ad2047c39b14ae2bea043cae90416))))) (q (q (q (ReplayFast.packedGroup 6 0xcd61958327008216b41988069009e57ac0538e512bb62b342068c28864f30ec0e794fb064e013ca9e869513e230a2193d4fb183e123c2d6832705520ee2193c32b0b5a0cc461d8c1f091e01bc00c8ca9182e0e64392863906da4e146be89130dde00dc3468693054a326c7be852886230cac0a994fb0622092c12a820701e90c46027953d06690a169e18c1e811f013c053832b18520c9c594848907e2023ca7d953d0fd20a1418843f18032025c4448acc811f0cac047943100822a4c60f432798520caca6580cf29f601040478c1f230e0c9c45e40cf82162b3404b81c7009e029c195945b0916033c14287e30fd632a21f2c2a90fd60cac04883e5009e029c614848b07db0a1497e43e580322224566832b0d62145c12a8c2901d6487c61d836307c31fc4705822a87bb31b41838c1087331d843b183dc85430a8405381c726020cfc4528399104e4db21efc34b14c50f6e47c91b124790ea61d48ae2877b348c6da93ed1efd0ea655e8ac486b30aa414e8bc0830329ec849818082eb44d40ba43058c4a03d217ac1db14610aee2bb8a2083db157c82741ad8e362c7a0b5cb171e5e0ea206ac0970fad014e029807b00a60354085830481ab035402981ad03d9035608580538576014c1f8854f01aa2aec2af816b1565035615d80530aee158406a8ba08577014c53f8aaf0aee2e5206ac05307e2153c06a816ba70e2aa40e6852307b65b1c0ed8253015a2adc154811524fa1784af888a1128e171c55540d580a60fc41c680530aee0fc429183bd0a9e2da4b6381db04a60454056927d175603545a3867d1142251c2e38b7680a70d8c1f083df06b20f942a784350ae62e3c3b6819702d602b43438b7105ea19842508053174505ae3b6854f032e05ac5a78d73057604543478f7486b30f941ef83e1086a15cc1ac8b8e87cb0f7c55a83e18a9e484a1efc5650ada16b424483df0d0e2aac2f886612be50f7e00c93d30f9e1cac0e543db956204bc55943bd974204bc5cc41e9a3aa3b140f443ada546436a063c10d03a6031a1c5c0a1077a39a21adc57703320cfc9a1434d89c6439c10c43318fda3d32079c10b01e507c60f88ec48637002c4df431189260d6a17dc1270e010a5600586c884d71cac3414119890a1042076c0ed0231074631481d08473002c1354023804612fa10fc0451ced08760228dfa842b011455241f585462a8a0f3c3790b4d02ee0e380ba83c337141fb41cb8d121d1a0dac019043d063e15d82fa830f08e46d98868830b2b1c80641578c6225f4366846682331454550968e820f2c8424a405f8b5a35c434385ad030e153c247848919a615bc2b38009198e11ac45880191ae206d40ab86a10086041c08c805f03964e7c23381b1016606140c78481044a054c10a411988d622c400c8d71036a010c08381570d42046423381b10166063c0c2809a8233176c00c81b50086461c1ef82250986055c721811900764a4208cd0891e09041e35081070232285c82f96df03960f7c20b8f88830b06c40c2827726f9072ea119187044906d60ab86a103c212eca5985470f92105c1f98f8907b627343068504835b0d8418d4187843a123c2448ccb0aae061a0b8d39f227641da09dca2b144a13bc6f184cb21d103ee5b98aab16d607d40c58b2a815b03ec5d2838d015a4e7409d8b67015a2ea43f580fb174a06d49438ab9039205c41c188a5170a06b42a78a20835b05c407d8ba5036a4a1c55c81ad16ea072c5c9857307464a8c852417181f62e940da928715721fcc0d680ad0cc22dd45b389af06722d4c3b78b8502e21e9c34086890e161c6c45685f7172611bc2b9902e82e306d407d8ba5250e2ae45b3833916a62e143b78b750276153c2c4857f17262e7c0a58f1d03ce05c407b82951042235c94d4295a5fa033459b806923b23eca0f3c13b01f62e940da928715722d9c19c8b53170a153c2c48b930afe2e7c78e8b75074602b45d48833106e237441288d9080a4bf4066843b171a2cdc034840304c6532c14a41ad815a03ec5d283630359072e07d82b9174906d605680fb174a06b608583e4827702b45d4849116e902b607d8ba5015a042c55c40ad96ce1a1c5d68b8502761a8c0d681b5015a02c40de80fb174a26bc188898f243106d695c829106622d4a0d6c57702ca3c743f088c92c1a0f8209dc687175a2e140b28f1d16ce0cfc3f08b37257a12145ba40fb84de2ae407d8b53029206b45d6833d0fbe0fb207dcb8502762cdc0d68bad04de2ae407d80a717524e649f981e6827706b45d687df04de16b479e8ab9135e0e2c1318b6707ca0cfc9309263171a06c40de80b1015a11f49408311131e04ec1a68b84835b09bc55c85ad0d0e2ea453281cb06a635fc1fa83fb279252dc0a381ad036a2e7c8358e85122a246441a8825170a2d041d6817087f71a1c5d4826f1e762ae21facc092739072e5c2826f15720fd45c9856916a61a1c5d481cb1196245441a8f1d26060fea1facb5307ea0fee1c48b6687eb09bc55c81490b5a1a1c5328ba906722e14243856d0fa603dc7f643ef829635aa1f6cd6b17090d663b6858306b109be0e98361021a031e13780c687d71f7cb01431186222ae45ba80b5171a11e40db8b930d0e011453f8bad1e3a547c9f988db11b22d9c41d89590fc20cfc1ab878716a61d6c7d9431196ea02d45c684791726) (ReplayFast.packedGroup 6 0x2040438b51029200bc5d18a650f162eac1c48f9301dd00be0438b51005e2e5c04080ad0e46023c5c88165071a3e4c05c94f9025203145ce819b01ee4862062c0c501020e340568b650fce05940438f9316a2071c0478b9105ea2eac2ba81970351031604080ad011e2e4437b8bab05ea0204056808f17220e3405c94f902ca021c7c981db16a200bc5cb8723173a066c07b927c81730204056838d16ca1f9c0b280871f262d440178b970e46023c5c881c7070256044528bab118e0bd43208b9c810f00bc5cb808f1722021c5d580b917461bcc06740b9810e2eac0178b97010202b4391808f1722076c1c68b652b020cfca7c855d025239bc0c78b9d0f9218bc0b08374810f0e2404083c729f200a2040c02f172e023c5c88081174615a404380b90fee1f1c5b28b45247a245c47d82e9173a39ec2048edc81732d440a48087011e2e440408ba30ad205943c58bab0e260e245b28f930fda48d41ed8459018a03dc048836314e24d347af4087894202060178b972d4e2d1409181db20f20e345b287f92cb202e45d5833f011e2e445b9846b2d8e059400c8b832546126c04381690606068ca1580fd1342020205ccb97011e2e445b981db14622e0c9518b9d055e3b6a043cb83012e2d941b4854f038e0594047877d0fc20cfc2cb92bb010e05242048e7b16a100be05c81db005e037e39680d2805f02e41c681db0256023c00c802f29f228ac9bd87ab0e7230f48c1823902221dd40c0402f81be02e41c68b65005e2eac0478b910aea0cfc0cc88a5107205dc0cbc0971705037e3d480b8805f02e40ed8b83012e0594017838d06c63cfc7c981971e5102e606f8bab07122d940478b91174615a40e38165247a247c4538c41017253e40f3819703c502e606f8bab17460e245b2808f172215a491e891f114e245441a891311ba223c3f68165078e46445a88f93055a48d40a49303065a1ec479a880f081235ac05c80c50f66095c436926108922e2a0cbc4dd0811037e5d181c70f162d440478b912a722d1406f84a32d9e02b4895838f29f1037e352891312062c94067cb9d071e023c5c8856916ca0cfc0cb9216811f037c0ec80cf1746023c5d5823d0f162d441a2838681bf08f40478bab16ca0cfc0678ba30ade037c3529529242e53e4204924716a20d2c1318392847b09bc55b40df811e2eac0678ba3039e2e0c764805307d6245448f8835114e09bc55b835716a2520c5b280df26022e740cbce7b0811056e07b82ec811f033c5d1828316ca1fb4047833706ce0d4c0ad8ab6811f033c5d1828316ca1fb411e808f032e1db43b7807b173a3e4c5c183ef156d0a0e1ae87fb011d08f604780190bd61d420adcb51029203be6b58b82811f2e0c0678ba316e629949e08919104a3b24029838916ca01ec55b8097011e4bf47c984dd1669033e067810b05722adc1c680df173a15f45d5838d01be03bc5ce40df97062d945d5833f02ca052c04093eb1066223c48180df171602d435692612572095c97a40ef97060e345b2833f01de056c5a88e7b081240920adc0970fc2071c9dd40ef9706025c5b2833f0fc2071c1a58b5106ae06a441986ef111e4f34156855a819f014c5c1408f8fda16b40e483791d924a042da8409122a137441a8b830dfa2d42040c40916ca2e0c3f0805308b901fe5bd830b1a3100de040807f01de2ca40858acd038e0cac6148097011e53ec06780eb18921f5c61d8363006e145c1f08254806f03bc594808f29f6042c56681c71852025c040807f0656033c0758c490fae30ec1b18ca90fc6305c1b6872500d201bc60f863902b61adc49c8931104e00dc06587670142328c3f885d282b70d8c00c868d0d260a9464d852918324dca067c08f29f630a4040807f195203bc594810b159a071c027953d019e029c34a806913d6307a047c0ef1652042c5668c29012e023c02780a701de2ca43fe832b0082020403f8c1706da32a4392810b159a071cb4d81530d0e326c230806918761a6c3ad80cb0fb620a4060408f81de2ca43fe832b02162b346148097010201fc65481c70d0e043c61d832f2b3e3122040cc29090a307a03fc07f01de2ca40858acd038e006419582a9053a0dfc1bd94fb009e01040a9824d0d0e1ff4933969b1852577c037820718761da4426810f1342025c4dd857702f21ae40ad8c6880ff01fc034832b04960954313823c80ff307c0778b2902162b34195807f010201040a9824d2d365adc9a68c29012e372a040c07f29f603bc594810b159a071c614921f168230ec40f8825236e228c159928b07ba0d8ca7d801906561dbc0758ed3009e023c36180a70d2a0a0c12b815880ff03bc594810b159a0244066882511464c0461d83630d0e53ec1f2817b017e380416e82d300fe020438590ce8367153c19b928081df0c4419585ad003201bc60f80ef06c61a1ca7d81b3050a0a9429486ef0fe202d417282a91952305c3928288850b03bc34394fb183e123c03481cf009e54f4053869501a227ac4128ca912320a120d9c32b01de307c2d687c50f961a2414b83bf0f961f14343846103661ab424f805081df0cac60f848f00e201bc03485ad00320cc419383350d460a944b680e301de0d840c689ab0a9e0e2a077c32b00de0cd419386a3054a038c03883f90082093410385ad066201a400c8acd137630a42fa80ef152d)) (q (ReplayFast.packedGroup 6 0x3d2026d01f09b603a40264119894204620c4c72f22b9024e054830b0a55004e94f8012809f01a475a40138312358c027826f1626329c19f8013005e024c6b0830b079e1f6c0c78c6b0696403a0c7d301113e24f47bd404f84de013c58941898126004c1c48ca7079e35840c48ce704de2c4c009802f061619d4452882700d62d04007418988d6066c6948d5a8127003c673826f1626024c6ad856d0912004c0178189038e01ac2d88b408127004c0178ce700d60624b6396590a9e11ac0a38d63001e09bc58980971682208441288351146024a0a3c1a11a9d024e1378b13038e08849808c6b2b1a329a027c577001d004e0098ca7009e0e246b1404f8026329c0ce826f16260e349ec8d5b068e4bfc635401384de2c4c0148093002635540fe8c411ac60cfc3f08147112a2294196804f1d66095c13192f318d5051e6208d632d9e128c1378b1310ca231c5928d59035e09bc5898d5b06fa4bea009c3790026356c3f68147009e54f40c788a510ca4f04673418f8052024c1378b1300320cb498083391ac631ac38981970d020f7c4eb41478026356c286802901265a7c61b8ce707c623f46c28d3e802700a4049836904de2c4c0e38a41186e048c0c78743028e059c45280130362195412d40138052024c1bc826f162654f40099301045e358a0a3c029012609bc5898019028e05240a58c6b1ab2294473d89d7002506c63a18354818f0cdc06341a99412363a0ced29d06f9066e244800e83331f7c2b5831c831f029c02780a91a7e4d5c635826f1626063c653838d0712356c3c58d62831f06740d180a7009e02a469f935718d64dcc0fb926104ae09bc58982050d5a0a940a280a105be006419c818f01260f6450482d909a6100415696cf1ac64f2c6aa95a51125063e00c81b912ae312c6b181cb1ac1004e10d80190e76520c0cb8ca72a7a358c0e6818f00261f8463583850676229444e883903320d840d48b12833341c47d68d230bfe212c8a686430c2e18540b64013831e0de4a9e8019032e358c39d804f014e086c009834b186e088c589833f20e23eb469185ff109606648a68fd903f6190a0c7c01904de024c5898197031e358a0cbc36305c1063e02780a706f254f4049818f186e0734980833f032e22946358827069606641288069269a0344b188ce683334c0444e91b7009e30dc0fb9431050207f412b8d550886048c1cb8d58831f0de4b4f8d910332013ca9e81b0812709bc5898379075e53ec403812906f2013ca9e819b1ac606c4912818f055a024a0d8cd63260222748db88a51072029c0fb828104ae070c1a581b08387358c98088a510720e4c0d8cc6b03530d5c007419b8f56082c00c89d28127024c63541998e5e50ba0cbd301113a07241b4809302920b8c0704189a9060f3a0c2caf70a9a2a5c67d416995b22bcc244927e828b081c9b941199ae2410a07ec119031103ce3629042810f1b34821407f80b61e42025c10d03a60bec50d80711395003e66380f30096345c248814500fe086c0228087009e0f5c614800f0cb9021e03f808700960514079810b0012345c68c8639191a073424880450d2a0a8414f83cb1a3603fc1e38c2881e7012c68b8491028a3234043807f149e076c0798313046e1d0c83c8303008e013c15082b51a35011e15283f90d86044407e8046828b0e34043c04b1a2e345424680868097012c03f8a4f0585012e34393f3191a01040228d1b02d2002498088a510ca012c0a28009008a4fcc6469301114a2194025882727e632340e68041008a5a6c68291ad00d20eea025cd1500964bea0b4cd1927e63234022810d02163454025824f043e30a413f8c34828b11e4b4d8d0480ff2dec663806b00fe05140138d15198e011468b848d07710516663807f16f60114b2c948301e632340e381451a2e126c31e88af0fd6013c9b981f70d325a9cb274145804e01fe5bd80451a3205140b49043198e01ac0c28d15092e341405493f3191a01fc29541858fca073c2db891f114e35a49f98c8c82d305a46828479198d05a60b4814514ae11ac3dc81d6828b05147db814508d653bc0b4c185032e05160a28168832f06147db880102d106163fe8d150ffe323403f8d19008a093c66341699a2e323403f8d190fce01140e68385114624d45bd863b0922331a0a2c04520860e3425040cfa7e61a1433f80cf2c3616340f081450452398c02c80b913f201cc45880111b1e119a0a2c58d2c3606145b5904302aa05140df86a3273e21342d58342819f1a146ba93f30d0a19fc343822502d21b440a080b91d8a0fdc0868467019e055414892b904ae09046724169844a070c3d58ec081df098c97c926109321b42067c7fd03fd0316a1191d50c9502e6994913b230e1a448c1408f808201da03cc04100f101de00c80770c0e188415b956880ef020403c8607003201dc34087f3062e241473f862300c21b4c2e085bd085206c420f849a80ef02e40408079011e181ca5e83c907221ad4a0c836527a2541406281b108d2126c03b8daf0312410a062d3d12a0a10e400c96792cae126c23481b71b1e007c34b40b982160206040808f84ee05ec1d240818032020405c865500f20314250808f297a0d0a062c66f1f96506205cc4a1011e52f40308ef6811f35c4043c045077102063308fc70792587403c87ef0e561d4a017c23d02ca) (q (ReplayFast.packedGroup 6 0x20659e802880eb00e40778041019e11ac351868700323b5c9c98111032a363c93192b904ae1d2450f4039803200e4040929f02aa28a404e8c13019601d43f180eb188a3d7417c81d7038e052408b8c830a9603a497f820519120d8c12787f101ea08ac16e95df04aa0b1407186191e9609e208bc1551eba03ac62281db20f2045c103820502360a9436181fe82371f3c34686ad18f606e4aae80a919120e5463f4117838a1b0c12540e984720932065c26f253e00e408b8c45013a304c0aa808103ae071c0a480e901963acc93081fd18f631fc05486931a9e32243ee839481974a7c51481550196081c074826700320a02074c039253e075c08b8c45019628a40aa82490caa145c0d8899b1906152c07485ed25fe49841bb8c88822f4a7c0aa80eb1451032e94f8a29049a4a7c11a8a28813b4a7c0aa8a29040608d4403408180724a7c642403980320de43028a29039a0aa404e81cb02b2020468087e10ec605d40488117112a223c4488827113a255c0a2803904ae33740548159039a0da400c828f1846583c12181d515ea0afc065403999ba02a40e6836926ba05e4b07803903aa1a34065829100d2145a08bc2a906f228a430280190236045c35386ab033a4d747e1960e833b270c145819c82f33acc9ae8c232c1e1c9c1364117803218141bc82a902ea02740e581590102340408b814f9eba0a4208bc76304ae09c4979832115ea0ab408b82d2828b4dcc35681451e3e498410282a52c1e099c1388a0900560b7208dc379013a072c15480811a021d8c0ac860502360c9412b926119ba02a43028379145202740e582a902b20204680876302360c9412b935d24c23acc9e582ad039a1f841c088a506d2059c0d68cef03fa09841698a2b06c233e42388e9503ad046e1548379013a072c0ac814902362bd467c8361292a1284834411b855202046808379013a072c0ac8149029e2bd467983610b021e0c022906f023615c4789417586f208f40eb81bb05520204680809d03961f840ac81cd1452181400c8179256633cc2ba856f1e2633e40ba8372848705243b192f305362254091883919de4ef40b787a919f108f61bc8283145106b6154837914521814091828f184502061bc807b03ae06ec1bc809d039601ec0eb814906c60aa40ac808104f2008412b81ad19e615849b292ae835b0aa41bc807b03ae02740e5814902b20d8c04080211e620dfc6b58cf90eda15fc0d68f410ae63c4a040c379055228a4302823d19e602041bc807b03ae28a43028243049d02061b184010e26353c2e9827524c2020211ec37906c60aa404e81cb02b218142918021175e51ac8bf823d1e2a0dfc24d8a74847b0de404e81cb00f6075c0a482a902b228a43028021175e35ac78a824f04860c4c67c415986760ce4680807b15e9027615483791452181400c823d09ba18aca31809d02b10a0e1b0804a850300ac090426d83fa33ba130c37900ea004407b8a290c0a00640ac81cb039a0aa4b07810d03ae0ce40a48c4b114a20e40dd816e82b3098c1a58159052a3dc2127c36305aa0b4c3ba87f084870de403a82a90c0a28a41478c230e4a583c0e6829d05460ab426e83630396052419c8c4b114222742d78885111e048c1788f350eaa095c7599064847b0aa4302823d1cf633ca11ec34b0a460de412181d7055218149ab8cdd04c60734136824f066606dc14894a30479093e131876f1a021f842f44243855218149ab8cdd06a231dca5c826d0eee108c679823d808a126c07e90a8839731141548c56833b01dc12640ef8d0e4a7c0aa86a30082006407782db054a09541268059030b038c103810881df4a7c0aa81850d4601041a580ee830b061494f815500821a8c00c82a506c20954126805901c6081c29482d30dc226ea0c2c041253e055440382eb033a4934b5f87d9047a0954022824300d212ac0c28169839605a2121c041008a22c4930827304aa09d4b0d8f22847b010494f8155249a1f64b5f880704aa085403484ab030a05a401481cb952e1cca0b4cad915920c1c0b4419d80824a7c0aa880708d6009c01487330262309c97f819c8263311462c83071819042636689bb095a0ac2082c67f0d0a366c7e7830081d308e412481410103010424f847104420e840088081032208e4a41815501d23b9c0828f4b2b8d03a602086cf01020644327801901d255e40e540e980f20104303821b27be50645f58b0f1c0203a408486af026108e6020823580ee092a119c235047208f41198ede847b3af477942358472023c7c782351dbd075623581d48473090c7dc422f84c222f2111c00916b2087419f8b86844337ac866421f8e961c1c1e082ff076507ae08881ea83ff19e4008814080bf017c1d541fb824208a41468eef0159079e1ac8bb88107043404141e3ab8601dc83f41d795ea0aa456c41c385821dbc76986c280cf00640058015002e01bc76280668373126c6944139827200f400c879d08a619e20dac3a321b21cfc1d641a1812e06764cb8ad88263164c2508d710a1e136c77a4033807a0e24098803302620684090403380e601643308229015a55340198408826300f40398059209a438c27f82cf02621c4c38c870b0712198411481b5005e220c6e64163a1c612f42e6816283371fac05383ec832f02a434991a32531063e67d8c8718b248d457b40f58c4e) (ReplayFast.packedGroup 6 0x7e00f803180023212016c1cf002e02440cc8c1c803f09bc56c802d188a0d2c00f8c270cc63072016c01715be304c64387250fc61a5400d8ad9029200b43b18021191100b605380c1033e21cc1738966803f2cf4013801e8043062c010401f8d0e053412a401d967a005c183801d066e007c564833f0672309c60686872c1e009c0cd84dd1761009e00c86eb038647ea00fc0c7003b0c1c4f089e30fce0734612801707064aec45281a3014602944328839104e0334034916500da007443f8732803b042caab8ac9006e03e40b74005967a005c085804b010606cc399400180321a1c020800108d602c446a80cf003a22c43508467000a02cc0f895df080e007c11d401d800211ac2c6401b838e073456c4005800211ac05886a102a22932000c68700021a84058800508d202cc057801903510016000801b004e586c05886cb003a00640028453092e1a8411f8059027204240ab82f9005a2c8c293850302d500b629c8594803b000400d80272c360064002821b092e1b2c35086b1002e08fc02c8139021200d4309801d09ae3dac17c8598804f054c002401d894e4114322892b125a22cc42983b503e63e7a002c02904de007400d80b1000200b49f990e32c36125c3658d45004e58447a78045006208b4029952306f62c8c00293211b82166416680d709ae29245404031ac2208c45404027803a0004337801b005a1a149f980190c3a1734b0d84970d9a1b2c35086b1002e2cf410a84ab0bf202745938e13004e38c430984a700923e940c38f6c803b19bc00d86cd01620064000802d0d421a142e6842127e61874b0d806908a6125c3658475027204347ff85430a82058402c8b27045202b400e8aa7197a00a41118b2302d100b61e9822500361b2c05888bd0482009e000801b002e19bc00c861d08a6125c36686cb0d422ddc5b58b71015a073c2b5954d0dde041c100875b02ad006e020801b0162040a00ec053063d006e00b90428003000400d8017010e03cc82186cb02a6090400b867f0d0e006430e80ad2a9a555c3b4401b80021a146ba800101620e7402e400da1ba1782000c0b90d96586c05886b10126086c0068017004e0004808901d1f36404c016801a800302e424c838d01260034074801d002e1b2c126805904361b34362961b00d219fc3428687000200c461387810eb61de408582fd034233d40668821127a1bb439f907c80630064082813704fd00060fb80010062029c0548bd48003005c63d8c8719122f0c62287db0ec6392434d80ab10e200043918c13136a31fa018c017039a034440f8825236e228c01885ef17c63924670403198a60e6c5dd401d801a005c05c86cb012609340fb8499071a1b340348687198a334c63c80a9039a034440f8825236e228c1cd85ef17a6043c628400d81721b2cb0d80b1076e02e4365961b0162570cb0880b909321b3490880b901260064365824d01d2016424c85bb001a038c05b81f8801b02e4049867f003201f434286c50d9a1b2c12680b12c362a04074803b1e9e00c402c86b1001a007406590a70f02184c7028299102d00ee03e80b90d96024c126805909320e3436686c52c3619fc3428687016200640138277007610f408580cb017e380485382a512fa29ac00284d501b20dec5008ca115ca330c5e78a35196901f605c86cb0126093402c81f70436126436686c52c3619fc34280b10032045c13b803b02f6076c08580cb017e197c70090a700fa047c4be8a8114d600143ad854f06f60ef41d3884f055a1cd4445889905ba0c5418683410dde1c9417b80db0dd9045e05c86cb0126093402c86cd0d8a00640748117069609a40718109065225f208bc0e90e761b2c126805909320e3436686c52c3619fc34286870032032c10c87810bce47441298d81036a00da074c6cb049a01643628019054a0612065c20b1f5d024e05c8499071a1b14365961b0162091c08580932b8658445408f4f04620114116837b000a09cc0a781f48127173474080b9048e586c00b8927002e19fc00c861d017212641c6806916d63314668809318f102e6b0d80b12086005c020805081630104058824d008202c433f8685003218c403291872d6e26ec350825500e202e43a084c9214d02e609a86e3230502c600c867f0c3a02c434280410172032c36286cd045202b408b805b209a06fc2e683cd06e200f4aa686dd1b1e1aa419440cb8082033a058c0410196033c02080e90162461a077c1f10425032e02080cb01de03d68c3824c81df032c2358337008203bc02d918708c606fc2e683cd246e08a49f984f52d36249c10e40ef8d0a09cc59680f4819703bc02080e90163032c8c180b081df010408b805b01de0ff473e41178d0a19fc05c80f580860892077c6cd0d8a006482681bf007a28ac077860d0a122c8438f867f0a161262077c6cd0d8a010400c954d05b202b42328ebb045103a6020824c8197145402086310d0a02c433f81dc816309341398fbc8103014400b4075803a00344ec4039807204cc09040398c1613ec0a094bd0cb6048200bc03927e600e40aa80ef0032005c8b79185037a02c412b826300ea0204114800319c90206020803880eb1a1c01c4017807203bc00c808100ea007400b90e3073d020601c81550d4603bc01380190ffa19fc3428081013b083c6c9407582aa00e401380ef00ea)))) (q (q (ReplayFast.packedGroup 6 0x577c4038129000218343078d71023212841638051013e545c1f391ff057a076401240ad800202b2059c2e508e2127411083a1013102c600096b70ab2554c2508844815f180400cc6ab003102b603b8190813b04840288f37013902960008118814700046c240a1a53e0004204401180022384051926126e6028405280111e2d0296133820f0055004600880a326e60294055c001094102963fc92111a9653bc8ee8237042225e4117801681470284008885b23ba028c3fc8d4b04d62b5c133802a8147000424e801110b6028c0df8ec52d6e0a4a051c011046e0202050c011024100b616a81eb05b90046000802d0142004407380a32c3e2c3a051c02d01420b2c167800104ca098c0f5831b0dfe08aa050c00100ee0502016c0a105b21824383802d03561802050c0010022181cb2486490c9a3eea04ed0df002d026e45e80168133529c00b401980320bba018c0190061025600c86c2808f0064023409380320602048c01903c9022e00c808a804b0064012408d803204f2043c0190dd5020e00c8b1480fb00647e4407b80323fca036c01920bd017e00c8a1680570064015405d80320c0a029c01913ad013e00c8482809700644dc40498032261a020c45f01e900b60168627043d00b60c486b2803b005c6698cd1199243046634005800a520c00980052cb211ac0858af5002e321400e8d01009e4c0402588a4803b004c0858af5038e0014b2c846b2d8e005c2bf81b9199e33cc04b814b188233bc00e8a411846048c0d290c717bd00760a38004802735c40164005800a2bd4009801d1909004e1c68049002633fc0028af519f20e2468086f712c20e3c62b400599fe042c002804127b233e400b805c80830124009810b19f20cdc2d98052800b0014680835f0082000a002c049002633fc0858cf9002e159c00283371426485c3b18c850692315a002c04127b2001202ecc8500be3b32029c07b1a01012602484a1009233e400b94952085012602482b91a0101261c68c8500ba2bd40248cf3002e158c029405d802e4a1c680858b009233cc0f68cce80a7072419f91bc8093333c029857d2d8e53d408580491909014e67c94950059007600e8cce809f0cdc3fd862a80970aec6674049803a2bd201ac019026e00d2020c1d3021a49f201ac03d044d00c603881db00de19e2017c58d0b2900b600b83b8803b0de40b28017003a33e46b885d70ada0ce4315891b18ae0f1c001401dab4e025c1bc8165002e007401783390c56315c1e380030306029c016402f803a569c04b8017257a4aec016cbdf015200b466e401d86f20074014402d86f2001c04b95a70392005c01681a306b6340415c80130ae658349ab8c56805b025c00b802d1dfa01a49b994cb230d00b600b939f199e11ac0ef402182162aac0e687e70e760de400b80290002009c003802f16561a54016802116ee2d549808575012a0a7c44e8b6f0e7a05b450e803480430de439d8029000e2cac000802f02162aac3f38020805b0de439d80071656000401780270e7e1bdc14f8b77078e40e200dc7631459001e001801b03d20104001801b0002198401686ad166604a4985827b000e49849b99393257225bc12b826704ca083c7648a1f017a2824187402d8002005c172401b80820004001801700d21734024820d01c600b400d810b05c9006e0008031190e2d5c6428c7b003614b2018c0010006005c01395a7039a00c413f803506720e0c4528827235a2db2016c0410b9a000c024820d01c6097402085cd0006012410680e3000209ec0038017009654e4027805326b200b41538c87190a31f4b4b86ef0dee0c3c644402d80064d6401380ef0059014e02080030092012c106827b000e03bc02780032a7200048c184a300a6321456c8c81188a152c0e04053809e005c013803500620ce42eb8e1e809f416c5b8404b8d5a02d400080030952103a024c00325521f3c3004041851e000a016c03500620ce400b802d0616384201acb4b06163162018caab06162bda016c017031e33a2013c01d003f00046b8401d9af600740018d7b0216009c00f846b0a9e5aea013c0090916000457a401f8216076c2358017003e0bac7838a1d2bae0b443c9825e803f07343f380170706229441c88270176007c04b802701ee0972013c09911f2332c50e8c50803f05dc06480f7009d00766688d0302162bdc235921f08e633fc0ae8cde8007007c0018c1d09160004b0740038006007c00e807b132d00760188165005a000c00f8b3d002e30740d086872c1e569cb06813109ba009c0cd801c80630d8c001402d8006007c59e854f005a02344cb402d983a000c2b685730e660ae401b4003803e309c001801d014e005c002899726022294413833f183a0684096815b019100766398be0800b007c0858733003a00142448c1c803b2cf40e9810d05f6006400e8031031900760858733014200b2001c019167a007408681d305f6000c00e801f0002583c08587330926001459e81d3021a0bec00c8031824a026a00ec01f0002583c01a801f0002583c00e8af7243e307200ec01f003a068460e401f803e00c201ac48b1839007e59e801f17861ac40758035184e09bc00d8ad90262035460e4035800200d4642403b8afe0d3c26840358d62007c5e18b3d002e307424583d5016a1ab400c836326e60a943f882050a51) (q (ReplayFast.packedGroup 6 0x1b9410b91d10bc5006e0118c8f013a076c022801b0fe60ae45188d29001e324415796228037012404e810b003615f46488067005e125c23580691915019e024809d003615f426b8c79192e00d45ac863f021600ec03581db0cc23c040b1803f1671012604e803516b231e402296c7192e18fc53580488037003c0118c8f18f2325c391803516b218fc01d8c47013a042c0048c991f021f6c523801a807731e404e810b006a2d6401d807d152a019cb638c970c7e5b1c53586612221019e63c809d00ce11ac2c6832280cf00ec03e809d0216076c2cb811524fa3054648803516b231e40358009038e01a46458a57192a019c6ab8c2f178a04fc81f8fb280fb00ec648809d03b6008c64780450fe60ae400784a500fa0abc825407d800231e400f8c97007600d45ac806b013a042c00481c7192a0c8c296807d19160f1c0b8403b8046027404382b90075021e0008c9518f202740858009038e00d45ac85491d9e39ec5e2406998f2008c64783c50152011401a8b5900d602740858009038e46b440f88dd08961ef441188c3029603840918c1524da5a9c31f8c9680cf31e401a8b590c7a1ac4035809d021600240e38023191e0114033801f2d4e596464c8549182a126c7678123178a4dcc13181f70142217c122406798f200d45ac863d0d620114024c66120a100d6011809d009231e40ed8045006a00041919043093628c49ca40358046323c04e804918f24a1c00481c70fe600d464b8723008a2f141b780a70002325404c83230c721a54155886f02fe27ac37781f70eb601a41b187a700f20942024c001009209bc0044049992a326401a8c9718f20c8c02486ef0dea3e043788c95008a00d464b8023191e31e419187db0e46019cb02893102da311c1a594e480cf011410d8a0d1422176442481ef1f4501260228035192e008c64781a7191625a41558943178a223c9ab92612666311a01acc79013a1fe4011804503b65b1c01c8049018a00d43b88001062602d435682a50062431201ac09d0ff200d4024c64f050d00d604e80232d4e5b1c01c81db008a03141a68067049a023c8624023813a008cb53804918f2008c39c809d008a325c9bd92a929c600d40fb96b7178a295c053886f192901260118739013a076c0694035800200d2011c09d0216008c0008c9480471ac40118035864631e2011c09d006a1fcc0118c910afe4842011c009029600d40e38023178a029c60a836d008a007c64b87e318f218e418c886f126624e44a3816705ce538201ac09d006a1fe402480870e5a55ec04e40878b2e4842024c1af013900d60118bc50d62152460a809d192e1c9401a8c91025e3e0463c86392b6a0c6201acc150e4a1ac42a48c9900462f1434a836d008a1d840bf863918f1008e04f809d0002325402487c30f8a1fe464b8c79064618e40858009006a008c15283f9012a044c6604035813a1fe43f98c99008a003c7c08575006a410a024c0871922012404e8001192a011463c83230146029464b87e30c72065c9088c8b0a9e4d5c9308c4701fe095c1d840a5800231e41918045208602ac24d4087813a021caff8008810f027c04e94ef025e00040d7849b192e1ab405a80f1014a446a024c0010092218c02283d48093028c0048403013a027c35680b5223602ac64b81db014a021c1528048810f027404f81db096e48442cb80ad010e532a056c09d03b6027c39a824e814b0274908854f03b604bc17980a51462003c62388391932256c00d40ab85920272052c09d03b628c464c812b038e12dc9b7816102be025462381731981028e085809c8143052c60a836d1206038494980a908062c44645409f813a027c09587b6813f305404e81db013e037c64b409f96b2027c04e810b0012071c09581db001e0114392830918f211b431f80a114ae16345358c8b08d646b441188c3128e0ffcab1874507863264377932f14da28c406e823281432d6463c809d021600240e38045192a0264767852d08f62f147708c8a813f01ac63c409d808a029204ccc950a921f8c00f8c96802b23041ff400b801600540ed804a811b00042aa401b867a006a013c379004d020e00095c0810300046e8407d80023eaa03cc00100c101960008d8a808700041c840358ff216e48898587222100b600086b480270284b4440118026004400fc6890fde1a0403e8079099d004605580a5002e004c008801f015e00d4b5b80ad0492027200fc01f0026029400882f90156520c0008bcb17a20ea497f81e70f8e0234016807910b6010a016c013014a00440009483003e2f2c5e882f907524bfc0f3808d1da60d2c2b780ab05ba00b485e806f2856030a021c01118421c5c12695df25de50c40404035802601740528011015e3d7493080a3054a01941ec82730059004e00080130cc2000408c84a10086005a009c0130002020c2ed860d0c0e183c16b824d2bd604642508059002e014404f8fbd016a09cc01a82dc81070004041824d0232128404c40838026000408c84a1002e0264aef914b00a25adc8c380650c6250c47de8091214e0a94338879b0992020a04cc001060a01dc0a08deb013102b600080b30281024635695948027000400980ad00020244250804380860782048c001094202dc056824d0412082caef8807229601441fb83e72aea46440588090816f02b412682090416) (ReplayFast.packedGroup 5 0x52007c0430431000600b80010916410a006c01d1d261fe4004859723ba1d5c03f84150999002e01380288013000c799830e800b08dc00c80468003000400240078282000e6f58115000e532c0ed814323aa07a400496c714d6484cb5d9387005200dc001800b117a192c0768e5109b5002e7058587009900260008007022a076c088804b0012003400581e90202003ca778d290f8a01e402190a704a2004a007c007022a076c088804b001200342a781e923aa050c6f594cb01ee042c2dc801b003e0e2451892db004222f404d80032d52003c6748c7d15da338c33a81c9012e052c839402183a219dc03186510ede36e200fc49b0036001c08a81db0222012c004800d0216002c6f594cb0b2e007c0e89187049a004e0ed80070222012c6f5810b045201d400980fa803f105c0f4810b117a170c88d8091049a08a407d401b800e04540ed811100960024030800d9d8a532c0ed810b0ff2596400d8121187e4f4439480010936170c23485970832014c0a3400983b6001c088804b02160454a6580090ff2596400d87130b2e003400ec0010935003602e85c280130454041400783b6042c01e8001000e199423a811520f23d74045805f093616fc18981b90b8a53bc2cb87c30f8201ec004944b1ca25572004c49b01fa01dca8b91ff2085001e0008137007a076c085800729de484424d8009001a00cc08a807300b241340db80770b2e058429d817d00aa216c04081fa801b001c90894ef0002126c0db8077021600c40af808924c204542cb80850f1e1182004c00707a253ba003c0e5036e000403b813702f600f40ed810b0f861f143f988010ff2002400e846b003e4cbc234879d0272025402c92a9022a37ac0068007023a078a006c029001a000a00fc115007a016c0ed81370fe61f0c0db8043005a0314049851c803b01b402d802480131fe440087f30f8605ec01e800100ee076c085849b01fa16fc7ac9433083a04542cb804f0012016c02c8cad00a24aa40d0400990021fcc3e1803d009e15f429b805b00ae59642c6804501fa58fc003c00f0216002400a8cd3000a00746688003000e0c2c01082a117a5006e06286250c5a1d5a00ac045013a008c647803516b2042c0ed8009038e31e4035803b188e0dac024801b0ff2007cb53965919323054235876302461c9c017857d001e09646458a57192a152431e8ecf02fe2f1434680b5089a00ac1e180150a2100ae05a80392236170c20a85390e42344c13581270e5200ac071827c805f027400d965908d65a9c63c801f0ff200ec0858009038e076c01a8b590046324437d80691916295c64a85491d9e2f1488d867b2012))) (q (ReplayFast.packedGroup 2 0x24515800f21c601941f48d8f0119003e02d804307cd00360ed810b2cb25b1ca3f825b024204ec006400580220e34047806f049a002c0028a2b0082093403781db0012000400e8013024a003c05a936f218d004e037809100e2010c853400583b641e4002819280170974008400180a2005c00090430016) (q (ReplayFast.packedGroup 1 0x6000803f0022076ca018e070bbe3bb2000c0110012023c1c6810b145600147a9800d0016003c000801d00260b7416982790c1a1b84021879a8027) (ReplayFast.packedGroup 0 0x22001c00080030021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34718 : (runProg 6 (evenMask 217) (s34718,get4 s34718 0) p34718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h8 h44 h72 h76 h82 h86 h88 h90 h92 h100 h102 h108 h118
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34718 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3300 127),(R (R Z7463 u44 44) u108 108),(R u1 Z4 1)⟩,⟨Z941,Z4488,Z941,Z941⟩,⟨(R Z1844 u44 44),Z5495,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2549 49),Z6310,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3572,(R Z7651 u92 92),(R u65 Z226 65)⟩,⟨Z1150,Z4668,Z1150,Z1150⟩,⟨Z2041,(R Z5712 u100 100),Z2041,Z2041⟩,⟨(R u118 (R u86 Z2788 86) 118),(R (R Z6582 u44 44) u108 108),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3724,Z7820,(R u90 (R u76 Z488 76) 90)⟩,⟨(R Z1392 u92 92),(R Z5160 u102 102),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2183 u108 108),(R Z5787 u100 100),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2991 u26 26),(R (R Z6875 u44 44) u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z708,(R Z4153 u102 102),Z708,Z708⟩,⟨Z1629,(R Z5281 u102 102),Z1629,Z1629⟩,⟨Z2378,Z5911,Z2378,Z2378⟩,⟨(R Z3198 u54 54),Z7139,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3393,(R Z7515 u88 88),(R u65 Z30 65)⟩,⟨Z973,Z4536,Z973,Z973⟩,⟨(R Z1922 u102 102),(R Z5613 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2621 113),(R Z6378 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z300,Z3616,Z7690,Z300⟩,⟨(R u8 Z1192 8),Z4730,(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z5730,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z2840 127),Z6662,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z525 15),Z3765,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1469,Z5189,Z1469,Z1469⟩,⟨Z2241,(R Z5804 u102 102),Z2241,Z2241⟩,⟨Z3018,(R Z6950 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z731 15),Z4212,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,Z5306,Z1712,Z1712⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6015,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u118 Z3221 118),(R (R Z7208 u82 82) u88 88),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3463,(R Z7543 u88 88),(R u65 Z66 65)⟩,⟨Z989,(R Z4578 u100 100),Z989,Z989⟩,⟨Z1977,Z5643,Z1977,Z1977⟩,⟨Z2668,(R Z6466 u92 92),Z2668,Z2668⟩⟩,⟨⟨(R u8 Z365 8),Z3652,(R (R Z7736 u44 44) u108 108),(R u8 Z365 8)⟩,⟨(R u90 Z1267 90),(R Z5093 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2115,Z5751,Z2115,Z2115⟩,⟨(R Z2885 u54 54),(R (R Z6750 u82 82) u88 88),(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z3854,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5240,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2339,Z5821,Z2339,Z2339⟩,⟨(R Z3092 u44 44),Z6988,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z754 79),Z4338,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1763 u102 102),Z5451,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2503 u108 108),(R (R Z6082 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3248 127),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3510,(R (R Z7623 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),(R Z4616 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2024,(R Z5677 u102 102),Z2024,Z2024⟩,⟨(R Z2698 u100 100),Z6530,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u1 Z426 1),Z3683,Z7778,(R u1 Z426 1)⟩,⟨Z1343,Z5144,Z1343,Z1343⟩,⟨Z2145,(R Z5767 u100 100),Z2145,Z2145⟩,⟨(R u113 Z2947 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z660 79),Z3881,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5263,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2357,Z5850,Z2357,Z2357⟩,⟨(R u63 Z3127 63),(R (R Z7028 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4429 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5471 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2528 113),(R Z6191 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),(R (R Z7348 u44 44) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,(R (R Z7489 u88 88) u92 92),(R u1 Z18 1)⟩,⟨Z951,(R Z4514 u100 100),Z951,Z951⟩,⟨Z1879,Z5506,Z1879,Z1879⟩,⟨(R u113 Z2569 113),Z6327,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3579,(R Z7660 u92 92),(R u65 Z237 65)⟩,⟨Z1167,Z4680,Z1167,Z1167⟩,⟨(R u8 Z2045 8),(R Z5716 u100 100),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6603,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨(R u90 Z495 90),Z3739,Z7831,(R u90 Z495 90)⟩,⟨Z1403,(R Z5164 u102 102),Z1403,Z1403⟩,⟨Z2187,(R Z5791 u102 102),Z2187,Z2187⟩,⟨Z2997,(R Z6901 u82 82),Z2997,Z2997⟩⟩,⟨⟨Z716,Z4158,Z716,Z716⟩,⟨(R Z1655 u92 92),Z5287,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2386,Z5955,Z2386,Z2386⟩,⟨(R Z3202 u54 54),Z7154,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3399,(R Z7523 u88 88),(R u1 Z36 1)⟩,⟨Z977,Z4544,Z977,Z977⟩,⟨Z1928,(R Z5618 u102 102),Z1928,Z1928⟩,⟨(R u113 Z2632 113),(R Z6387 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3620,Z7705,(R u15 (R u8 Z309 8) 15)⟩,⟨(R u8 Z1202 8),Z5062,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨Z2087,Z5736,Z2087,Z2087⟩,⟨(R u127 Z2849 127),(R (R Z6678 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3794,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1491,Z5211,Z1491,Z1491⟩,⟨Z2304,(R Z5808 u102 102),Z2304,Z2304⟩,⟨(R u127 Z3045 127),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4220 u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1726,Z5310,Z1726,Z1726⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6034 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3232 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z88,Z3488,(R Z7551 u88 88),Z88⟩,⟨Z1006,(R Z4588 u100 100),Z1006,Z1006⟩,⟨Z2001,Z5656,Z2001,Z2001⟩,⟨Z2673,(R (R (R Z6476 u44 44) u92 92) u108 108),Z2673,Z2673⟩⟩,⟨⟨(R u8 Z374 8),Z3661,(R (R Z7743 u44 44) u108 108),(R u8 Z374 8)⟩,⟨Z1287,(R Z5117 u100 100),Z1287,Z1287⟩,⟨Z2125,(R (R Z5755 u100 100) u102 102),Z2125,Z2125⟩,⟨(R u118 Z2896 118),(R Z6767 u92 92),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u15 Z621 15),Z3861,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1529,Z5247,Z1529,Z1529⟩,⟨Z2344,Z5827,Z2344,Z2344⟩,⟨(R Z3097 u44 44),(R (R Z6996 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z761 15),Z4344,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1772,Z5458,Z1772,Z1772⟩,⟨(R u49 Z2510 49),(R Z6103 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z141,Z3521,(R Z7636 u92 92),Z141⟩,⟨(R u86 Z1057 86),Z4628,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2029,Z5688,Z2029,Z2029⟩,⟨(R u49 Z2719 49),Z6542,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3691,(R (R Z7788 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1351,(R (R Z5148 u100 100) u102 102),Z1351,Z1351⟩,⟨Z2155,(R Z5772 u100 100),Z2155,Z2155⟩,⟨(R u113 Z2956 113),(R (R (R Z6824 u44 44) u92 92) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z689,Z3885,Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5267,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2361,Z5855,Z2361,Z2361⟩,⟨(R u127 Z3151 127),(R Z7085 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4444,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R Z5477 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2532 113),(R Z6203 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),Z7367,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R (R Z7502 u88 88) u92 92),(R u65 Z22 65)⟩,⟨Z964,(R Z4519 u102 102),Z964,Z964⟩,⟨Z1896,Z5591,Z1896,Z1896⟩,⟨(R u113 Z2575 113),Z6346,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z247,Z3591,(R Z7670 u92 92),Z247⟩,⟨(R Z1179 u88 88),Z4696,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u8 Z2049 8),(R Z5720 u102 102),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u63 Z2811 63),Z6631,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z3756,(R (R Z7843 u44 44) u108 108),(R u90 (R u76 Z499 76) 90)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5174,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R Z2214 u44 44),(R Z5796 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3003,(R Z6918 u88 88),Z3003,Z3003⟩⟩,⟨⟨Z720,Z4170,Z720,Z720⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5295,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2395 u102 102),Z5990,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u118 Z3212 118),(R (R Z7166 u44 44) u108 108),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3420,(R Z7528 u88 88),(R u1 Z41 1)⟩,⟨Z981,Z4552,Z981,Z981⟩,⟨Z1935,(R Z5624 u102 102),Z1935,Z1935⟩,⟨(R u113 Z2636 113),Z6414,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3637,Z7715,(R u79 Z343 79)⟩,⟨Z1248,Z5067,Z1248,Z1248⟩,⟨Z2104,Z5740,Z2104,Z2104⟩,⟨Z2859,Z6706,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z555 79),Z3826,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1496,Z5215,Z1496,Z1496⟩,⟨Z2319,(R Z5813 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3056 127),(R Z6971 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4250,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1734,(R Z5433 u100 100),Z1734,Z1734⟩,⟨(R Z2476 u44 44),Z6043,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3237 63),(R (R (R (R Z7233 u44 44) u82 82) u92 92) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,(R (R (R Z7558 u44 44) u88 88) u108 108),(R u1 Z103 1)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z4596 u102 102),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2006,(R (R Z5663 u100 100) u102 102),Z2006,Z2006⟩,⟨Z2684,Z6494,Z2684,Z2684⟩⟩,⟨⟨(R u8 Z378 8),Z3668,Z7751,(R u8 Z378 8)⟩,⟨(R u90 Z1333 90),(R Z5128 u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2133,(R (R Z5759 u100 100) u102 102),Z2133,Z2133⟩,⟨(R Z2910 u88 88),(R (R Z6788 u44 44) u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z645 79),Z3868,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u86 Z1534 86),Z5255,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2349,Z5833,Z2349,Z2349⟩,⟨(R Z3119 u92 92),Z7009,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z768 15),Z4358,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1786,Z5463,Z1786,Z1786⟩,⟨(R u49 Z2518 49),Z6134,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),(R Z7309 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3540,(R Z7640 u92 92),(R u76 Z181 76)⟩,⟨(R u86 Z1110 86),Z4638,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2033,Z5694,Z2033,Z2033⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z6550 u44 44) u108 108),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3703,Z7799,(R u65 Z450 65)⟩,⟨Z1363,(R Z5152 u100 100),Z1363,Z1363⟩,⟨Z2169,(R Z5779 u100 100),Z2169,Z2169⟩,⟨Z2966,(R (R Z6834 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨Z693,Z4122,Z693,Z693⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5273 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2365,Z5860,Z2365,Z2365⟩,⟨(R u127 Z3162 127),(R (R Z7102 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z887 u22 22),Z4466,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1824,Z5481,Z1824,Z1824⟩,⟨(R u113 Z2536 113),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R (R Z7383 u44 44) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,(R (R (R (R Z7507 u44 44) u88 88) u92 92) u108 108),(R u65 Z26 65)⟩,⟨Z969,Z4528,Z969,Z969⟩,⟨Z1913,Z5604,Z1913,Z1913⟩,⟨(R u49 Z2597 49),(R Z6367 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3602,(R (R (R Z7679 u44 44) u92 92) u108 108),(R Z272 u22 22)⟩,⟨(R u8 Z1188 8),Z4714,(R u8 Z1188 8),(R u8 Z1188 8)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R Z5724 u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u63 Z2823 63),(R (R Z6654 u44 44) u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z503,Z3761,Z503,Z503⟩,⟨Z1453,Z5178,Z1453,Z1453⟩,⟨(R Z2236 u108 108),(R Z5800 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u90 Z3009 90),Z6928,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z726 15),Z4186,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5302,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2400 u102 102),Z6007,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u118 Z3217 118),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,(R Z7535 u88 88),(R u1 Z45 1)⟩,⟨Z985,(R Z4568 u100 100),Z985,Z985⟩,⟨(R Z1945 u54 54),Z5636,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2664,(R Z6454 u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u8 Z356 8),Z3644,(R (R Z7724 u44 44) u108 108),(R u8 Z356 8)⟩,⟨(R Z1260 u26 26),Z5071,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2109,Z5747,Z2109,Z2109⟩,⟨(R Z2881 u54 54),(R (R Z6726 u44 44) u108 108),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u76 Z602 76),Z3831,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1503,Z5221,Z1503,Z1503⟩,⟨Z2329,Z5817,Z2329,Z2329⟩,⟨(R u127 Z3063 127),(R (R (R Z6977 u44 44) u92 92) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4328,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5443,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2494,Z6066,Z2494,Z2494⟩,⟨(R u63 Z3242 63),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3503,(R (R Z7592 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1037,(R Z4604 u102 102),Z1037,Z1037⟩,⟨Z2015,(R Z5670 u100 100),Z2015,Z2015⟩,⟨(R Z2694 u100 100),Z6507,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z415 1),Z3675,(R (R Z7760 u44 44) u108 108),(R u1 Z415 1)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5138 u100 100),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2141,(R Z5763 u100 100),Z2141,Z2141⟩,⟨(R u49 Z2932 49),(R Z6799 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z656 79),Z3877,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1539 90),(R Z5259 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2353,Z5844,Z2353,Z2353⟩,⟨(R (R Z3123 u92 92) u108 108),(R (R Z7017 u44 44) u108 108),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4368,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1791,(R Z5467 u100 100),Z1791,Z1791⟩,⟨(R u49 Z2524 49),(R (R Z6151 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,(R Z7332 u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3555,(R Z7645 u92 92),(R u1 Z201 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4656,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u8 Z2037 8),(R (R Z5708 u100 100) u102 102),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2744 113),Z6559,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z466,Z3718,(R (R Z7809 u44 44) u108 108),Z466⟩,⟨Z1382,(R Z5156 u100 100),Z1382,Z1382⟩,⟨Z2179,(R Z5783 u100 100),Z2179,Z2179⟩,⟨(R Z2987 u26 26),(R (R Z6858 u44 44) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z697,Z4146,Z697,Z697⟩,⟨Z1606,(R Z5277 u102 102),Z1606,Z1606⟩,⟨Z2370,Z5865,Z2370,Z2370⟩,⟨(R u127 Z3166 127),(R (R Z7123 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z922,(R Z4476 u100 100),Z922,Z922⟩,⟨Z1831,Z5490,Z1831,Z1831⟩,⟨Z2541,Z6271,Z2541,Z2541⟩,⟨(R u127 Z3296 127),(R Z7404 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R (R Z7469 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z948,Z4498,Z948,Z948⟩,⟨Z1871,Z5496,Z1871,Z1871⟩,⟨(R u49 Z2550 49),Z6311,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3574,(R Z7653 u92 92),(R u65 Z227 65)⟩,⟨Z1153,Z4672,Z1153,Z1153⟩,⟨Z2042,(R Z5713 u100 100),Z2042,Z2042⟩,⟨(R u118 Z2790 118),(R (R Z6583 u44 44) u108 108),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u76 Z489 76),Z3733,(R (R Z7823 u44 44) u108 108),(R u76 Z489 76)⟩,⟨Z1393,(R Z5161 u102 102),Z1393,Z1393⟩,⟨(R Z2184 u108 108),(R Z5788 u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2992,(R (R Z6877 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z710,(R Z4154 u102 102),Z710,Z710⟩,⟨Z1630,(R Z5282 u102 102),Z1630,Z1630⟩,⟨Z2380,(R (R Z5935 u44 44) u108 108),Z2380,Z2380⟩,⟨(R Z3199 u54 54),(R (R Z7140 u44 44) u108 108),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3394,(R (R (R Z7517 u44 44) u88 88) u108 108),(R u65 Z31 65)⟩,⟨Z974,Z4538,Z974,Z974⟩,⟨Z1923,(R Z5614 u100 100),Z1923,Z1923⟩,⟨(R u113 Z2622 113),(R Z6379 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3617,(R (R Z7692 u44 44) u108 108),(R u15 (R u8 Z302 8) 15)⟩,⟨(R u8 Z1199 8),Z5058,(R u8 Z1199 8),(R u8 Z1199 8)⟩,⟨Z2083,Z5733,Z2083,Z2083⟩,⟨(R u127 Z2841 127),Z6670,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3773,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,Z5190,Z1470,Z1470⟩,⟨Z2295,(R Z5805 u102 102),Z2295,Z2295⟩,⟨(R u63 Z3024 63),(R Z6951 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4216 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1723,Z5307,Z1723,Z1723⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6026,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3222,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,(R (R (R Z7547 u44 44) u88 88) u108 108),(R u65 Z68 65)⟩,⟨Z990,(R Z4580 u100 100),Z990,Z990⟩,⟨Z1978,Z5648,Z1978,Z1978⟩,⟨Z2669,(R (R (R Z6473 u44 44) u92 92) u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u8 Z366 8),Z3654,Z7737,(R u8 Z366 8)⟩,⟨(R u90 Z1268 90),Z5095,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2116,Z5752,Z2116,Z2116⟩,⟨(R u118 Z2886 118),(R (R Z6752 u82 82) u92 92),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z3858,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5243,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2341,Z5823,Z2341,Z2341⟩,⟨(R Z3094 u44 44),Z6992,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z757 79),Z4340,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R Z5454 u100 100),Z1765,Z1765⟩,⟨Z2504,(R (R Z6083 u44 44) u108 108),Z2504,Z2504⟩,⟨(R u127 Z3249 127),(R Z7274 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3512,(R Z7633 u92 92),(R u65 Z129 65)⟩,⟨(R u86 Z1051 86),(R Z4618 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2025,(R Z5678 u102 102),Z2025,Z2025⟩,⟨(R Z2699 u100 100),Z6534,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z434 65),Z3684,(R (R Z7782 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1344,Z5145,Z1344,Z1344⟩,⟨Z2146,(R Z5769 u100 100),Z2146,Z2146⟩,⟨(R u113 Z2952 113),(R Z6819 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z669,Z3882,Z669,Z669⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5264,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2358,Z5851,Z2358,Z2358⟩,⟨(R u63 Z3128 63),(R (R Z7030 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4431 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1813 u100 100),(R Z5472 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2529 113),(R Z6194 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),Z7354,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3324,(R Z7494 u88 88),(R u65 Z19 65)⟩,⟨Z952,(R Z4516 u100 100),Z952,Z952⟩,⟨Z1891,Z5507,Z1891,Z1891⟩,⟨(R u113 Z2570 113),(R (R Z6330 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3585,(R (R (R Z7662 u44 44) u92 92) u108 108),(R u65 Z238 65)⟩,⟨Z1168,Z4682,Z1168,Z1168⟩,⟨(R u8 Z2046 8),(R Z5717 u102 102),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6607,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u76 Z496 76),Z3741,(R (R Z7833 u44 44) u108 108),(R u76 Z496 76)⟩,⟨Z1412,Z5166,Z1412,Z1412⟩,⟨(R Z2188 u108 108),(R Z5792 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u90 Z2998 90),(R (R Z6903 u82 82) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z717,Z4160,Z717,Z717⟩,⟨(R Z1656 u88 88),Z5289,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2387,Z5970,Z2387,Z2387⟩,⟨(R Z3203 u54 54),(R (R Z7158 u44 44) u108 108),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,(R Z7524 u88 88),(R u1 Z38 1)⟩,⟨Z978,Z4546,Z978,Z978⟩,⟨Z1929,(R Z5621 u102 102),Z1929,Z1929⟩,⟨(R u113 Z2633 113),(R Z6391 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3632,(R (R Z7707 u44 44) u108 108),(R u15 Z320 15)⟩,⟨(R Z1204 u22 22),(R Z5063 u100 100),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2089,Z5737,Z2089,Z2089⟩,⟨(R u127 Z2850 127),(R (R Z6679 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3799,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1493,(R Z5212 u100 100),Z1493,Z1493⟩,⟨Z2313,(R Z5810 u102 102),Z2313,Z2313⟩,⟨(R u127 Z3049 127),(R Z6955 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4228,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1727,Z5311,Z1727,Z1727⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6035 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u1 Z91 1)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z4590 u102 102),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2002,Z5659,Z2002,Z2002⟩,⟨Z2678,(R Z6478 u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u8 Z375 8),Z3663,Z7744,(R u8 Z375 8)⟩,⟨(R u90 Z1320 90),(R Z5118 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2128,(R (R Z5756 u100 100) u102 102),Z2128,Z2128⟩,⟨(R u118 Z2897 118),Z6769,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u15 Z622 15),Z3862,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5248 u100 100),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2345,Z5828,Z2345,Z2345⟩,⟨Z3099,Z6997,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z762 15),Z4350,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1773,Z5460,Z1773,Z1773⟩,⟨(R u49 Z2511 49),Z6110,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3522,(R Z7637 u92 92),(R u8 Z160 8)⟩,⟨(R u86 Z1058 86),Z4630,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2030,Z5690,Z2030,Z2030⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6543,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3697,(R (R Z7790 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1355,(R Z5149 u100 100),Z1355,Z1355⟩,⟨Z2156,(R Z5774 u100 100),Z2156,Z2156⟩,⟨(R u113 Z2958 113),(R Z6825 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z690,Z3886,Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5268 u100 100) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2362,Z5856,Z2362,Z2362⟩,⟨(R u127 Z3152 127),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4448,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1819,(R Z5478 u102 102),Z1819,Z1819⟩,⟨(R u113 Z2533 113),(R Z6207 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),Z7370,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R (R Z7503 u88 88) u92 92),(R u65 Z23 65)⟩,⟨Z965,(R Z4520 u102 102),Z965,Z965⟩,⟨Z1897,(R Z5598 u100 100),Z1897,Z1897⟩,⟨Z2594,(R (R Z6354 u88 88) u92 92),Z2594,Z2594⟩⟩,⟨⟨(R u8 Z251 8),Z3593,(R Z7672 u92 92),(R u8 Z251 8)⟩,⟨(R Z1180 u88 88),Z4698,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u8 Z2050 8),(R Z5721 u102 102),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u63 Z2814 63),(R (R Z6634 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u76 Z500 76),Z3758,(R (R Z7845 u44 44) u108 108),(R u76 Z500 76)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5175,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2229,(R Z5797 u102 102),Z2229,Z2229⟩,⟨(R u90 Z3004 90),(R Z6920 u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z721,Z4174,Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5296,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2396 u102 102),Z5994,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3213,(R (R Z7176 u82 82) u92 92),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,(R Z7530 u88 88),(R u1 Z42 1)⟩,⟨Z982,(R (R Z4554 u100 100) u102 102),Z982,Z982⟩,⟨Z1937,Z5626,Z1937,Z1937⟩,⟨Z2645,Z6422,Z2645,Z2645⟩⟩,⟨⟨(R u79 Z344 79),Z3639,Z7717,(R u79 Z344 79)⟩,⟨(R Z1256 u26 26),Z5068,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2105,Z5743,Z2105,Z2105⟩,⟨Z2865,(R Z6719 u92 92),Z2865,Z2865⟩⟩,⟨⟨(R u79 Z556 79),Z3828,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1497,Z5218,Z1497,Z1497⟩,⟨Z2326,(R Z5814 u102 102),Z2326,Z2326⟩,⟨(R u127 Z3057 127),(R Z6972 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4252,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1735,(R Z5434 u102 102),Z1735,Z1735⟩,⟨(R Z2477 u44 44),Z6050,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3238 63),(R (R Z7235 u82 82) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u1 Z104 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4598 u102 102),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2007,(R Z5664 u100 100),Z2007,Z2007⟩,⟨Z2686,Z6495,Z2686,Z2686⟩⟩,⟨⟨(R u8 Z379 8),Z3670,(R (R Z7754 u44 44) u108 108),(R u8 Z379 8)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5129 u102 102),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2134,(R (R Z5760 u100 100) u102 102),Z2134,Z2134⟩,⟨Z2912,(R (R Z6794 u88 88) u92 92),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z646 79),Z3873,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1535 86),Z5256,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2350,Z5839,Z2350,Z2350⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z7011 u44 44) u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4360,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1787,(R (R Z5464 u100 100) u102 102),Z1787,Z1787⟩,⟨(R u49 Z2520 49),Z6139,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3260 127),(R Z7310 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3543,(R Z7642 u92 92),(R (R Z190 u72 72) u100 100)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z4646,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u8 Z2034 8),Z5698,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2738 113),(R (R Z6551 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3704,(R (R Z7803 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1364,(R Z5153 u100 100),Z1364,Z1364⟩,⟨Z2170,(R Z5780 u100 100),Z2170,Z2170⟩,⟨Z2971,(R (R Z6843 u44 44) u108 108),Z2971,Z2971⟩⟩,⟨⟨Z694,Z4130,Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5274 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2366,Z5861,Z2366,Z2366⟩,⟨(R u127 Z3163 127),(R Z7111 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z888 u26 26),Z4470,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1825,Z5483,Z1825,Z1825⟩,⟨(R u113 Z2537 113),(R Z6219 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),(R (R Z7388 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,(R (R Z7508 u88 88) u92 92),(R u65 Z27 65)⟩,⟨Z970,Z4530,Z970,Z970⟩,⟨(R Z1918 u102 102),Z5605,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2598 49),(R Z6371 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3613,(R (R (R Z7681 u44 44) u92 92) u108 108),(R u86 Z281 86)⟩,⟨Z1189,Z4718,Z1189,Z1189⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5725,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u63 Z2826 63),(R (R Z6655 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u90 Z504 90),Z3762,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1464,Z5179,Z1464,Z1464⟩,⟨(R Z2237 u108 108),(R Z5801 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u90 Z3010 90),(R (R Z6947 u88 88) u92 92),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z727 15),Z4194,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5303,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2401,(R (R Z6010 u44 44) u108 108),Z2401,Z2401⟩,⟨(R u118 Z3218 118),(R (R (R Z7203 u82 82) u88 88) u92 92),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3458,(R Z7539 u88 88),(R u65 Z62 65)⟩,⟨Z986,(R Z4572 u100 100),Z986,Z986⟩,⟨Z1946,Z5637,Z1946,Z1946⟩,⟨Z2665,(R Z6455 u92 92),Z2665,Z2665⟩⟩,⟨⟨(R u8 Z357 8),Z3645,(R (R Z7726 u44 44) u108 108),(R u8 Z357 8)⟩,⟨(R u90 Z1262 90),Z5072,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2110,Z5748,Z2110,Z2110⟩,⟨(R Z2882 u54 54),Z6727,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z3832,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨Z1504,Z5235,Z1504,Z1504⟩,⟨Z2330,Z5818,Z2330,Z2330⟩,⟨Z3071,(R Z6979 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z750 79),(R Z4330 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5444 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2495,Z6067,Z2495,Z2495⟩,⟨(R u63 Z3244 63),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R (R Z7600 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R Z1044 u22 22),(R Z4606 u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2016,(R Z5671 u100 100),Z2016,Z2016⟩,⟨Z2695,(R (R Z6514 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z421 1),Z3679,(R (R Z7762 u44 44) u108 108),(R u1 Z421 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5139 u102 102),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2142,(R Z5764 u100 100),Z2142,Z2142⟩,⟨(R u113 Z2940 113),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z657 79),Z3878,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1540 86),Z5260,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2354,Z5847,Z2354,Z2354⟩,⟨Z3124,Z7018,Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4422,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1808,(R Z5468 u100 100),Z1808,Z1808⟩,⟨(R u113 Z2525 113),Z6155,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7338 u44 44) u92 92) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3557,(R (R (R Z7647 u44 44) u92 92) u108 108),(R u1 Z213 1)⟩,⟨Z1129,Z4658,Z1129,Z1129⟩,⟨Z2038,(R Z5709 u100 100),Z2038,Z2038⟩,⟨(R u113 Z2745 113),Z6566,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3719,(R (R Z7811 u44 44) u108 108),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1388 u92 92),(R Z5157 u102 102),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2180,(R Z5784 u100 100),Z2180,Z2180⟩,⟨(R Z2988 u26 26),(R (R Z6864 u44 44) u108 108),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z702,Z4148,Z702,Z702⟩,⟨Z1617,(R Z5278 u102 102),Z1617,Z1617⟩,⟨Z2371,Z5866,Z2371,Z2371⟩,⟨Z3175,Z7128,Z3175,Z3175⟩⟩,⟨⟨Z935,(R Z4478 u102 102),Z935,Z935⟩,⟨Z1834,Z5491,Z1834,Z1834⟩,⟨(R u49 Z2543 49),(R (R Z6274 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3297 127),(R (R (R Z7429 u44 44) u92 92) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3318,(R (R Z7474 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z949,Z4502,Z949,Z949⟩,⟨Z1873,Z5499,Z1873,Z1873⟩,⟨(R u49 Z2551 49),Z6314,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3575,(R (R (R Z7655 u44 44) u92 92) u108 108),(R u65 Z232 65)⟩,⟨Z1154,Z4676,Z1154,Z1154⟩,⟨(R u8 Z2043 8),(R Z5714 u100 100),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6586,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R u90 Z491 90),Z3735,(R (R Z7824 u44 44) u108 108),(R u90 Z491 90)⟩,⟨Z1399,(R Z5162 u102 102),Z1399,Z1399⟩,⟨(R Z2185 u108 108),(R Z5789 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2994,Z6894,Z2994,Z2994⟩⟩,⟨⟨Z712,(R Z4155 u102 102),Z712,Z712⟩,⟨Z1631,(R Z5283 u102 102),Z1631,Z1631⟩,⟨Z2381,Z5939,Z2381,Z2381⟩,⟨Z3200,(R (R Z7147 u44 44) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3395,(R Z7518 u88 88),(R u65 Z34 65)⟩,⟨Z975,Z4540,Z975,Z975⟩,⟨Z1925,(R Z5615 u100 100),Z1925,Z1925⟩,⟨(R u113 Z2623 113),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3618,Z7693,(R u15 (R u8 Z305 8) 15)⟩,⟨Z1200,Z5060,Z1200,Z1200⟩,⟨Z2084,Z5734,Z2084,Z2084⟩,⟨(R u127 Z2846 127),(R (R Z6674 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3774,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1471,Z5192,Z1471,Z1471⟩,⟨Z2300,(R Z5806 u102 102),Z2300,Z2300⟩,⟨(R u63 Z3025 63),(R Z6952 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4218 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1724,Z5308,Z1724,Z1724⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6030,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u118 Z3223 118),(R (R Z7211 u82 82) u88 88),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,(R Z7548 u88 88),(R u65 Z70 65)⟩,⟨Z995,(R Z4582 u100 100),Z995,Z995⟩,⟨Z1989,(R Z5653 u100 100),Z1989,Z1989⟩,⟨Z2670,(R (R (R Z6474 u44 44) u92 92) u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u8 Z369 8),Z3656,Z7741,(R u8 Z369 8)⟩,⟨(R u90 Z1271 90),Z5099,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2121,(R (R Z5753 u100 100) u102 102),Z2121,Z2121⟩,⟨(R u118 Z2888 118),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z3859,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨(R u90 Z1527 90),Z5244,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2342,Z5825,Z2342,Z2342⟩,⟨(R Z3095 u44 44),Z6993,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z758,Z4342,Z758,Z758⟩,⟨Z1770,(R Z5455 u102 102),Z1770,Z1770⟩,⟨(R Z2505 u108 108),Z6090,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3250 127),(R Z7275 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3517,(R Z7634 u92 92),(R u65 Z130 65)⟩,⟨(R u86 Z1052 86),(R Z4620 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2027,(R Z5679 u102 102),Z2027,Z2027⟩,⟨(R u49 Z2712 49),Z6538,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3686,Z7783,(R u65 Z437 65)⟩,⟨Z1345,Z5146,Z1345,Z1345⟩,⟨Z2153,(R Z5770 u100 100),Z2153,Z2153⟩,⟨(R u113 Z2953 113),(R Z6820 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z671,Z3883,Z671,Z671⟩,⟨(R u90 Z1545 90),Z5265,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2359,Z5852,Z2359,Z2359⟩,⟨(R u63 Z3136 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4434 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1814 u100 100),(R Z5473 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2530 113),(R Z6195 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),Z7355,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u65 Z20 65)⟩,⟨Z960,(R Z4517 u102 102),Z960,Z960⟩,⟨Z1893,(R Z5588 u100 100),Z1893,Z1893⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z6331 u44 44) u108 108),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3587,(R Z7667 u92 92),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),Z4692,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2047,(R Z5718 u102 102),Z2047,Z2047⟩,⟨Z2806,(R (R Z6610 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z3742,(R (R Z7834 u44 44) u108 108),(R u90 (R u76 Z497 76) 90)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5168,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2189,(R Z5793 u102 102),Z2189,Z2189⟩,⟨(R u90 Z3001 90),(R Z6906 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z718,Z4164,Z718,Z718⟩,⟨(R (R Z1657 u88 88) u92 92),Z5290,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2390,Z5978,Z2390,Z2390⟩,⟨(R u118 Z3208 118),(R (R Z7163 u44 44) u108 108),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u1 Z39 1)⟩,⟨Z979,Z4548,Z979,Z979⟩,⟨Z1931,(R Z5622 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2634 113),(R Z6398 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3633,(R (R Z7713 u44 44) u108 108),(R u79 Z340 79)⟩,⟨Z1235,(R Z5064 u102 102),Z1235,Z1235⟩,⟨Z2090,Z5738,Z2090,Z2090⟩,⟨(R u127 Z2852 127),(R (R Z6686 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3800,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1494,(R Z5213 u102 102),Z1494,Z1494⟩,⟨Z2316,(R Z5811 u102 102),Z2316,Z2316⟩,⟨(R u127 Z3050 127),(R Z6956 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4242,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1729,Z5312,Z1729,Z1729⟩,⟨Z2454,Z6039,Z2454,Z2454⟩,⟨(R u63 Z3234 63),(R (R Z7227 u82 82) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R Z7554 u88 88),(R u1 Z92 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4592 u102 102),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2003,Z5660,Z2003,Z2003⟩,⟨Z2680,(R Z6482 u92 92),Z2680,Z2680⟩⟩,⟨⟨(R u8 Z376 8),Z3665,(R (R Z7749 u44 44) u108 108),(R u8 Z376 8)⟩,⟨(R u90 Z1321 90),Z5120,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2130,(R (R Z5757 u100 100) u102 102),Z2130,Z2130⟩,⟨(R u118 Z2899 118),(R (R Z6774 u44 44) u108 108),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u15 Z631 15),Z3864,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u90 Z1532 90),(R Z5249 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2347,Z5830,Z2347,Z2347⟩,⟨Z3108,Z7001,Z3108,Z3108⟩⟩,⟨⟨(R u15 (R u8 Z766 8) 15),Z4354,(R u15 (R u8 Z766 8) 15),(R u15 (R u8 Z766 8) 15)⟩,⟨Z1774,Z5461,Z1774,Z1774⟩,⟨(R u49 Z2514 49),(R Z6114 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3524,(R (R (R Z7638 u44 44) u92 92) u108 108),(R Z165 u12 12)⟩,⟨Z1063,Z4632,Z1063,Z1063⟩,⟨Z2031,Z5691,Z2031,Z2031⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6547,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3699,Z7797,(R u65 Z447 65)⟩,⟨Z1356,(R Z5150 u100 100),Z1356,Z1356⟩,⟨Z2167,(R Z5775 u100 100),Z2167,Z2167⟩,⟨Z2961,(R Z6826 u92 92),Z2961,Z2961⟩⟩,⟨⟨Z691,Z3930,Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5269 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2363,Z5858,Z2363,Z2363⟩,⟨(R u127 Z3153 127),(R Z7091 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4454,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1821,(R Z5479 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2534 113),(R Z6211 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R (R Z7372 u44 44) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3335,(R (R Z7504 u88 88) u92 92),(R u65 Z24 65)⟩,⟨Z966,Z4522,Z966,Z966⟩,⟨Z1911,(R Z5599 u102 102),Z1911,Z1911⟩,⟨(R u49 Z2595 49),(R Z6362 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u8 Z260 8),Z3595,(R (R (R Z7673 u44 44) u92 92) u108 108),(R u8 Z260 8)⟩,⟨Z1181,Z4706,Z1181,Z1181⟩,⟨Z2051,(R Z5722 u102 102),Z2051,Z2051⟩,⟨(R u63 Z2815 63),(R (R Z6635 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z3759,(R (R Z7847 u44 44) u108 108),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1447,Z5176,Z1447,Z1447⟩,⟨Z2230,(R Z5798 u102 102),Z2230,Z2230⟩,⟨(R u90 Z3006 90),Z6922,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z722,Z4176,Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5297,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2398 u102 102),Z5998,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u118 Z3214 118),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3452,(R Z7532 u88 88),(R u1 Z43 1)⟩,⟨Z983,(R (R Z4556 u100 100) u102 102),Z983,Z983⟩,⟨Z1939,Z5634,Z1939,Z1939⟩,⟨Z2647,(R (R Z6430 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z346 79),Z3641,(R (R Z7718 u44 44) u108 108),(R u79 Z346 79)⟩,⟨(R Z1257 u26 26),Z5069,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2107,Z5745,Z2107,Z2107⟩,⟨Z2878,Z6720,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z557 79),Z3829,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1499,Z5219,Z1499,Z1499⟩,⟨Z2327,(R Z5815 u102 102),Z2327,Z2327⟩,⟨(R u127 Z3061 127),(R Z6974 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4322,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1736,Z5436,Z1736,Z1736⟩,⟨Z2478,(R Z6054 u92 92),Z2478,Z2478⟩,⟨(R u63 Z3239 63),(R Z7241 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R Z7561 u88 88),(R u65 Z115 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z4600 u102 102),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2009,(R Z5665 u100 100),Z2009,Z2009⟩,⟨Z2688,Z6498,Z2688,Z2688⟩⟩,⟨⟨Z406,Z3671,Z7755,Z406⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5134,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2135,(R Z5761 u100 100),Z2135,Z2135⟩,⟨(R u49 Z2920 49),(R Z6795 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z647 79),Z3874,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5257,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2351,Z5840,Z2351,Z2351⟩,⟨(R (R Z3121 u92 92) u108 108),Z7012,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z787 79),Z4364,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1788,(R Z5465 u100 100),Z1788,Z1788⟩,⟨(R u49 Z2521 49),Z6147,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3261 127),(R Z7313 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z194,Z3547,(R Z7643 u92 92),Z194⟩,⟨(R u118 (R u86 Z1112 86) 118),Z4648,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2035,Z5704,Z2035,Z2035⟩,⟨(R u113 Z2739 113),Z6555,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z455,Z3706,Z7805,Z455⟩,⟨Z1366,(R Z5154 u100 100),Z1366,Z1366⟩,⟨Z2171,(R Z5781 u100 100),Z2171,Z2171⟩,⟨Z2976,Z6849,Z2976,Z2976⟩⟩,⟨⟨Z695,Z4138,Z695,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5275 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2367,Z5863,Z2367,Z2367⟩,⟨(R u127 Z3164 127),(R (R (R Z7113 u44 44) u92 92) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z4472,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1828,Z5488,Z1828,Z1828⟩,⟨(R u113 Z2538 113),(R Z6222 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3294 127),(R (R Z7389 u44 44) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3380,(R (R Z7509 u88 88) u92 92),(R u65 Z28 65)⟩,⟨Z971,Z4532,Z971,Z971⟩,⟨(R Z1919 u102 102),(R (R Z5608 u100 100) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2606 49),(R Z6374 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3614,(R Z7682 u92 92),(R u86 Z290 86)⟩,⟨(R u8 Z1190 8),Z4722,(R u8 Z1190 8),(R u8 Z1190 8)⟩,⟨(R (R Z2080 u72 72) u102 102),Z5726,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z2834 127),Z6658,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u90 Z505 90),Z3763,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1465,Z5183,Z1465,Z1465⟩,⟨(R Z2238 u108 108),(R Z5802 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u90 Z3011 90),(R Z6948 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z728 15),Z4206,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5304,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6011 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3219,(R (R Z7204 u82 82) u88 88),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,(R (R (R Z7541 u44 44) u88 88) u108 108),(R u65 Z63 65)⟩,⟨Z987,(R Z4574 u100 100),Z987,Z987⟩,⟨(R Z1948 u54 54),Z5638,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2666,(R Z6458 u92 92),Z2666,Z2666⟩⟩,⟨⟨(R u8 Z359 8),Z3649,Z7733,(R u8 Z359 8)⟩,⟨(R u90 Z1264 90),Z5091,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2112,Z5749,Z2112,Z2112⟩,⟨(R Z2883 u54 54),(R (R Z6743 u44 44) u108 108),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3847,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1510,(R Z5237 u100 100),Z1510,Z1510⟩,⟨Z2331,Z5819,Z2331,Z2331⟩,⟨Z3080,Z6985,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z751 79),(R Z4332 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5445 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2501 u108 108),Z6070,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3245 63),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,(R (R Z7613 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R Z1045 u22 22),(R Z4608 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2019,(R Z5673 u102 102),Z2019,Z2019⟩,⟨(R Z2696 u100 100),(R (R Z6515 u44 44) u108 108),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z423 1),Z3680,(R (R Z7771 u44 44) u108 108),(R u1 Z423 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5141,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2143,(R Z5765 u100 100),Z2143,Z2143⟩,⟨(R u113 Z2943 113),(R Z6802 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z658 79),Z3879,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1541 86),Z5261,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2355,Z5848,Z2355,Z2355⟩,⟨(R u63 Z3125 63),(R (R Z7022 u44 44) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4426,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1809,(R Z5469 u100 100),Z1809,Z1809⟩,⟨(R u113 Z2526 113),(R Z6175 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z7339 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3559,(R Z7648 u92 92),(R u65 Z221 65)⟩,⟨Z1130,Z4660,Z1130,Z1130⟩,⟨(R u8 Z2039 8),(R Z5710 u100 100),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u118 Z2781 118),Z6570,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R Z484 u26 26),Z3721,Z7812,(R Z484 u26 26)⟩,⟨(R Z1389 u92 92),(R Z5158 u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2181,(R Z5785 u100 100),Z2181,Z2181⟩,⟨(R Z2989 u26 26),Z6865,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z704,(R Z4150 u100 100),Z704,Z704⟩,⟨Z1623,(R Z5279 u102 102),Z1623,Z1623⟩,⟨Z2375,Z5867,Z2375,Z2375⟩,⟨Z3177,(R (R Z7132 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨Z939,(R Z4480 u102 102),Z939,Z939⟩,⟨Z1837,Z5492,Z1837,Z1837⟩,⟨(R u49 Z2544 49),(R (R Z6275 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3298 127),(R Z7430 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3319,(R (R Z7479 u44 44) u108 108),(R u1 Z12 1)⟩,⟨Z950,Z4510,Z950,Z950⟩,⟨Z1874,Z5503,Z1874,Z1874⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6323,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3578,(R Z7657 u92 92),(R u65 Z233 65)⟩,⟨Z1155,Z4678,Z1155,Z1155⟩,⟨Z2044,(R Z5715 u100 100),Z2044,Z2044⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6598,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨Z492,Z3738,(R (R Z7826 u44 44) u108 108),Z492⟩,⟨Z1401,(R Z5163 u102 102),Z1401,Z1401⟩,⟨(R Z2186 u108 108),(R Z5790 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u90 Z2995 90),(R (R Z6896 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z715,(R Z4156 u102 102),Z715,Z715⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5284 u102 102),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2384,Z5954,Z2384,Z2384⟩,⟨(R Z3201 u54 54),(R (R Z7153 u44 44) u108 108),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨Z35,Z3397,(R Z7519 u88 88),Z35⟩,⟨Z976,Z4542,Z976,Z976⟩,⟨Z1926,(R Z5616 u100 100),Z1926,Z1926⟩,⟨(R u113 Z2624 113),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3619,(R (R Z7700 u44 44) u108 108),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u8 Z1201 8),Z5061,(R u8 Z1201 8),(R u8 Z1201 8)⟩,⟨Z2086,Z5735,Z2086,Z2086⟩,⟨(R u127 Z2847 127),(R (R Z6675 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3793,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1478,Z5210,Z1478,Z1478⟩,⟨Z2303,(R Z5807 u102 102),Z2303,Z2303⟩,⟨(R u63 Z3037 63),(R Z6953 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4219 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1725,Z5309,Z1725,Z1725⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6031,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3226,(R (R Z7212 u82 82) u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3467,(R Z7549 u88 88),(R Z87 u82 82)⟩,⟨Z996,(R Z4586 u100 100),Z996,Z996⟩,⟨Z1999,(R Z5654 u102 102),Z1999,Z1999⟩,⟨Z2671,(R (R (R Z6475 u44 44) u92 92) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u8 Z372 8),Z3658,Z7742,(R u8 Z372 8)⟩,⟨Z1273,Z5116,Z1273,Z1273⟩,⟨Z2122,(R (R Z5754 u100 100) u102 102),Z2122,Z2122⟩,⟨Z2891,(R Z6761 u82 82),Z2891,Z2891⟩⟩,⟨⟨Z618,Z3860,Z618,Z618⟩,⟨(R u86 Z1528 86),Z5246,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2343,Z5826,Z2343,Z2343⟩,⟨(R Z3096 u44 44),Z6994,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 (R u8 Z760 8) 15),Z4343,(R u15 (R u8 Z760 8) 15),(R u15 (R u8 Z760 8) 15)⟩,⟨Z1771,Z5457,Z1771,Z1771⟩,⟨(R u49 Z2509 49),Z6091,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z139,Z3519,(R Z7635 u92 92),Z139⟩,⟨(R u86 Z1053 86),Z4624,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2028,Z5681,Z2028,Z2028⟩,⟨(R u49 Z2717 49),Z6539,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3690,(R (R Z7787 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1349,Z5147,Z1349,Z1349⟩,⟨Z2154,(R Z5771 u100 100),Z2154,Z2154⟩,⟨(R u113 Z2955 113),(R Z6822 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z688,Z3884,Z688,Z688⟩,⟨(R u86 Z1546 86),Z5266,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2360,Z5853,Z2360,Z2360⟩,⟨(R u63 Z3140 63),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4438,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1815 u100 100),(R Z5474 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2531 113),(R Z6199 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R (R Z7357 u44 44) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,(R (R Z7501 u88 88) u92 92),(R u65 Z21 65)⟩,⟨Z961,(R Z4518 u102 102),Z961,Z961⟩,⟨Z1894,(R Z5589 u102 102),Z1894,Z1894⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6335,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨Z244,Z3589,(R (R (R Z7668 u44 44) u92 92) u108 108),Z244⟩,⟨(R Z1177 u88 88),Z4694,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u8 Z2048 8),(R Z5719 u102 102),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u63 Z2808 63),(R (R Z6611 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u76 Z498 76),Z3749,(R (R Z7836 u44 44) u108 108),(R u76 Z498 76)⟩,⟨(R Z1416 u26 26),Z5173,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2212 u44 44),(R Z5794 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3002,(R (R (R Z6912 u44 44) u82 82) u108 108),Z3002,Z3002⟩⟩,⟨⟨Z719,Z4168,Z719,Z719⟩,⟨Z1659,Z5294,Z1659,Z1659⟩,⟨Z2393,(R Z5982 u92 92),Z2393,Z2393⟩,⟨(R u118 Z3211 118),(R (R Z7164 u44 44) u108 108),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3418,(R Z7527 u88 88),(R u1 Z40 1)⟩,⟨Z980,Z4550,Z980,Z980⟩,⟨Z1933,(R Z5623 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2635 113),(R Z6402 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3635,Z7714,(R u79 Z341 79)⟩,⟨Z1247,Z5066,Z1247,Z1247⟩,⟨Z2093,Z5739,Z2093,Z2093⟩,⟨Z2855,(R (R Z6687 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z551 79),Z3823,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1495,Z5214,Z1495,Z1495⟩,⟨Z2318,(R Z5812 u102 102),Z2318,Z2318⟩,⟨(R u127 Z3051 127),Z6960,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4246,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1733,Z5432,Z1733,Z1733⟩,⟨(R Z2475 u44 44),Z6042,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3235 63),(R (R Z7231 u82 82) u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3493,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u1 Z101 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4594 u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2004,Z5661,Z2004,Z2004⟩,⟨Z2682,(R Z6490 u92 92),Z2682,Z2682⟩⟩,⟨⟨(R u8 Z377 8),Z3666,Z7750,(R u8 Z377 8)⟩,⟨(R u90 Z1324 90),Z5125,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2131,(R (R Z5758 u100 100) u102 102),Z2131,Z2131⟩,⟨Z2902,Z6776,Z2902,Z2902⟩⟩,⟨⟨(R u15 Z634 15),Z3866,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1533 90),Z5254,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2348,Z5831,Z2348,Z2348⟩,⟨(R Z3118 u108 108),(R (R Z7004 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 (R u8 Z767 8) 15),Z4356,(R u15 (R u8 Z767 8) 15),(R u15 (R u8 Z767 8) 15)⟩,⟨Z1775,Z5462,Z1775,Z1775⟩,⟨(R u49 Z2515 49),(R Z6115 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),(R (R Z7308 u88 88) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3536,(R Z7639 u92 92),(R u76 Z175 76)⟩,⟨Z1075,Z4634,Z1075,Z1075⟩,⟨Z2032,Z5693,Z2032,Z2032⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z6549 u44 44) u108 108),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3701,(R (R Z7798 u44 44) u108 108),(R u65 Z449 65)⟩,⟨Z1361,(R Z5151 u100 100),Z1361,Z1361⟩,⟨Z2168,(R Z5776 u100 100),Z2168,Z2168⟩,⟨Z2965,Z6832,Z2965,Z2965⟩⟩,⟨⟨Z692,(R Z3939 u102 102),Z692,Z692⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5272 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2364,Z5859,Z2364,Z2364⟩,⟨(R u127 Z3154 127),(R Z7092 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4458,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1822,(R Z5480 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2535 113),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R (R Z7378 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R (R Z7505 u88 88) u92 92),(R u65 Z25 65)⟩,⟨Z967,Z4524,Z967,Z967⟩,⟨Z1912,Z5601,Z1912,Z1912⟩,⟨(R u49 Z2596 49),(R Z6363 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3596,(R (R (R Z7678 u44 44) u92 92) u108 108),(R u8 Z262 8)⟩,⟨Z1187,Z4710,Z1187,Z1187⟩,⟨Z2064,(R Z5723 u102 102),Z2064,Z2064⟩,⟨(R u63 Z2820 63),(R (R Z6636 u44 44) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u90 Z502 90),Z3760,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1452,Z5177,Z1452,Z1452⟩,⟨Z2235,(R Z5799 u102 102),Z2235,Z2235⟩,⟨(R u90 Z3007 90),Z6925,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z723,Z4178,Z723,Z723⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5300,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2399 u102 102),Z6006,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3215,(R Z7185 u82 82),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,(R (R (R Z7534 u44 44) u88 88) u108 108),(R u1 Z44 1)⟩,⟨Z984,(R Z4560 u100 100),Z984,Z984⟩,⟨Z1942,Z5635,Z1942,Z1942⟩,⟨Z2661,(R (R Z6431 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R Z349 u72 72),Z3642,(R (R Z7723 u44 44) u108 108),(R Z349 u72 72)⟩,⟨(R Z1259 u26 26),Z5070,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2108,Z5746,Z2108,Z2108⟩,⟨(R Z2880 u54 54),Z6721,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u76 Z593 76),Z3830,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1500,Z5220,Z1500,Z1500⟩,⟨Z2328,(R Z5816 u102 102),Z2328,Z2328⟩,⟨(R u127 Z3062 127),(R Z6975 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4326,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1737,Z5440,Z1737,Z1737⟩,⟨(R Z2479 u44 44),Z6062,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3241 63),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R (R (R Z7573 u44 44) u92 92) u108 108),(R u65 Z116 65)⟩,⟨Z1023,(R Z4602 u102 102),Z1023,Z1023⟩,⟨Z2013,(R Z5669 u100 100),Z2013,Z2013⟩,⟨Z2691,Z6503,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z414 1),Z3672,(R (R Z7759 u44 44) u108 108),(R u1 Z414 1)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5136,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2136,(R Z5762 u100 100),Z2136,Z2136⟩,⟨(R u49 Z2921 49),(R Z6796 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z648 79),Z3875,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1538 90),(R Z5258 u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2352,Z5843,Z2352,Z2352⟩,⟨(R (R Z3122 u92 92) u108 108),Z7013,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z788 79),Z4366,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1789,(R Z5466 u100 100),Z1789,Z1789⟩,⟨(R u49 Z2522 49),(R (R Z6150 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3263 127),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3553,(R Z7644 u92 92),(R u1 Z200 1)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z4652,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2036,Z5707,Z2036,Z2036⟩,⟨(R u113 Z2743 113),Z6558,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z459,Z3716,(R (R Z7808 u44 44) u108 108),Z459⟩,⟨Z1367,(R Z5155 u100 100),Z1367,Z1367⟩,⟨Z2172,(R Z5782 u100 100),Z2172,Z2172⟩,⟨Z2977,(R (R Z6851 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨Z696,Z4142,Z696,Z696⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5276 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2368,Z5864,Z2368,Z2368⟩,⟨(R u127 Z3165 127),Z7121,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z917,(R Z4474 u100 100),Z917,Z917⟩,⟨Z1830,Z5489,Z1830,Z1830⟩,⟨(R u113 Z2540 113),Z6255,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),(R (R Z7391 u44 44) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3392,(R Z7512 u88 88),(R u65 Z29 65)⟩,⟨Z972,Z4534,Z972,Z972⟩,⟨(R Z1920 u102 102),(R Z5610 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2610 49),(R Z6375 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3615,Z7689,(R (R Z295 u72 72) u102 102)⟩,⟨Z1191,Z4726,Z1191,Z1191⟩,⟨(R (R Z2081 u72 72) u100 100),Z5727,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u127 Z2837 127),Z6659,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z512,Z3764,Z512,Z512⟩,⟨Z1468,Z5186,Z1468,Z1468⟩,⟨(R Z2240 u108 108),(R Z5803 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3012,(R Z6949 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z730 15),Z4210,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5305,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6014,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u118 Z3220 118),(R (R Z7205 u82 82) u88 88),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3462,(R Z7542 u88 88),(R u65 Z65 65)⟩,⟨Z988,(R Z4576 u100 100),Z988,Z988⟩,⟨(R Z1950 u54 54),Z5639,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2667,(R Z6462 u92 92),Z2667,Z2667⟩⟩,⟨⟨(R u8 Z360 8),Z3651,Z7735,(R u8 Z360 8)⟩,⟨(R u90 Z1265 90),(R Z5092 u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2113,Z5750,Z2113,Z2113⟩,⟨Z2884,(R Z6748 u82 82),Z2884,Z2884⟩⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z3849,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z1516,(R Z5238 u102 102),Z1516,Z1516⟩,⟨Z2338,Z5820,Z2338,Z2338⟩,⟨Z3086,(R (R Z6987 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z752 79),(R Z4334 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1762 u100 100),Z5447,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2502 u108 108),Z6078,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3247 63),(R Z7268 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3508,(R (R Z7618 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),(R Z4610 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2022,(R Z5676 u102 102),Z2022,Z2022⟩,⟨(R Z2697 u100 100),Z6519,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u1 Z424 1),Z3682,(R (R Z7777 u44 44) u108 108),(R u1 Z424 1)⟩,⟨Z1341,Z5143,Z1341,Z1341⟩,⟨Z2144,(R Z5766 u100 100),Z2144,Z2144⟩,⟨(R u113 Z2946 113),(R Z6803 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z659 79),Z3880,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1542,Z5262,Z1542,Z1542⟩,⟨Z2356,Z5849,Z2356,Z2356⟩,⟨(R u63 Z3126 63),(R (R Z7027 u44 44) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4428,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1810,(R Z5470 u100 100),Z1810,Z1810⟩,⟨(R u113 Z2527 113),(R (R Z6179 u82 82) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R Z7340 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3561,(R Z7649 u92 92),(R u65 Z225 65)⟩,⟨Z1135,Z4664,Z1135,Z1135⟩,⟨(R u8 Z2040 8),(R Z5711 u100 100),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6578,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u76 Z486 76),Z3722,(R (R Z7818 u44 44) u108 108),(R u76 Z486 76)⟩,⟨(R Z1390 u92 92),(R Z5159 u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2182,(R Z5786 u100 100),Z2182,Z2182⟩,⟨(R Z2990 u26 26),(R (R Z6869 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z706,(R Z4152 u100 100),Z706,Z706⟩,⟨Z1624,(R Z5280 u102 102),Z1624,Z1624⟩,⟨Z2377,Z5869,Z2377,Z2377⟩,⟨Z3196,Z7134,Z3196,Z3196⟩⟩,⟨⟨Z940,Z4482,Z940,Z940⟩,⟨(R Z1843 u44 44),Z5493,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2545 49),(R Z6295 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3299 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34718 ok34718)
