import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s22588 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855301925681393827856) (lf 57349) (lf 57349)) (node (lf 131403384971407) (lf 9150593969139103825978) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718605909) (lf 1004413780731969604) (lf 68725718605909) (lf 68725718605909)) (node (lf 3309863) (lf 7969885250431186681906) (lf 3309863) (lf 3309863))) (node (node (lf 9887652990688889487364) (lf 8855274910680699322396) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9224227823600260169882) (lf 9150666037728258162766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 81365202731016) (lf 1892455) (lf 1892455)) (lf 3178861)) (node (node (lf 118757994446996) (lf 963875879145439276) (lf 118757994446996) (lf 118757994446996)) (node (lf 8486466157489704943750) (lf 122605478772748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577896691) (lf 1062939679260966924) (lf 16577896691) (lf 16577896691)) (lf 123151745122339)) (node (node (lf 303139) (lf 1008908577555300404) (lf 303139) (lf 303139)) (node (lf 51133264076883) (lf 972882533879054372) (lf 51133264076883) (lf 51133264076883)) (node (lf 2105583) (lf 1099008061383475220) (lf 2105583) (lf 2105583)) (lf 1008926176385433690))) (node (node (node (lf 1335435) (lf 927820696397660176) (lf 1335435) (lf 1335435)) (node (lf 92487031319405306755432466) (lf 105561438453824) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1843423) (lf 1004423676470984774) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 1062950674377801784) (lf 3547567) (lf 3547567))) (node (node (lf 1140973577) (lf 1080949679992766492) (lf 1140973577) (lf 1140973577)) (node (lf 8389140509) (lf 8855446079352376918102) (lf 8389140509) (lf 8389140509)) (node (lf 1621361844068098148) (lf 945846087204503560) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3375485)) (node (node (lf 14698373275) (lf 117653516222508) (lf 14698373275) (lf 14698373275)) (node (lf 14698537163) (lf 122609640030220) (lf 14698537163) (lf 14698537163)) (node (lf 2023543) (lf 882806686598234124) (lf 2023543) (lf 2023543)) (lf 837769590745808950)) (node (node (lf 125355399856260) (lf 131954818023476) (lf 125355399856260) (lf 125355399856260)) (node (lf 47834326425623) (lf 1004418176765280294) (lf 47834326425623) (lf 47834326425623)) (node (lf 8658034801) (lf 7969822192339821985828) (lf 8658034801) (lf 8658034801)) (lf 8043483056850111528976))) (node (node (node (lf 13221798021) (lf 1008885489690476560) (lf 13221798021) (lf 13221798021)) (node (lf 3557072917) (lf 113263120449614) (lf 3557072917) (lf 3557072917)) (node (lf 942183) (lf 122609103339594) (lf 942183) (lf 942183)) (node (lf 3342667) (lf 1098993771355979850) (lf 3342667) (lf 3342667))) (node (node (lf 14161436819) (lf 819750793317302316) (lf 14161436819) (lf 14161436819)) (node (lf 17248559265) (lf 12817891336) (lf 17248559265) (lf 17248559265)) (node (lf 68727060930667) (lf 909828284765110280) (lf 68727060930667) (lf 68727060930667)) (lf 878301992559493136)) (node (node (lf 221207) (lf 1117024657037197356) (lf 221207) (lf 221207)) (node (lf 7449731147) (lf 1004396185324437524) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 1062968266563715084) (lf 2039929) (lf 2039929)) (lf 107215269625920)) (node (node (lf 12349391012) (lf 1008926169741606964) (lf 12349391012) (lf 12349391012)) (node (lf 53332287348821) (lf 105014769811498) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227907) (lf 1098999266364063780) (lf 3227907) (lf 3227907)) (lf 1116971880478507024))) (node (node (node (lf 145136138895364) (lf 6862972507520915324956) (lf 145136138895364) (lf 145136138895364)) (node (lf 66524816023605) (lf 123158725099616) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990819) (lf 1062968272133914712) (lf 1990819) (lf 1990819)) (lf 3440987)) (node (node (lf 1237139) (lf 864791188308672556) (lf 1237139) (lf 1237139)) (node (lf 15369576645) (lf 122608834625544) (lf 15369576645) (lf 15369576645)) (node (lf 16175194343) (lf 738671705165299724) (lf 16175194343) (lf 16175194343)) (lf 109964250284060)) (node (node (lf 1826959) (lf 8265006131814288850990) (lf 1826959) (lf 1826959)) (node (lf 184724396556304) (lf 860278799299035172) (lf 184724396556304) (lf 184724396556304)) (node (lf 8389615707) (lf 1098976175545794580) (lf 8389615707) (lf 8389615707)) (lf 1080977167783411747)) (node (node (lf 3020251149) (lf 927841584434233398) (lf 3020251149) (lf 3020251149)) (node (lf 104576584825608357357961290) (lf 122607492726834) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326221) (lf 8707691958588081111082) (lf 3326221) (lf 3326221)) (lf 79173159125008)))) (node (node (node (node (lf 90119) (lf 109960827142160) (lf 90119) (lf 90119)) (node (lf 1974447) (lf 927851487286640704) (lf 1974447) (lf 1974447)) (node (lf 53332555767837) (lf 107764958167108) (lf 53332555767837) (lf 53332555767837)) (node (lf 3309867) (lf 134152364818482) (lf 3309867) (lf 3309867))) (node (node (lf 3154255887) (lf 864776895999770652) (lf 3154255887) (lf 3154255887)) (node (lf 8389140539) (lf 1008923970718318676) (lf 8389140539) (lf 8389140539)) (node (lf 6912794663) (lf 107756703023112) (lf 6912794663) (lf 6912794663)) (lf 3342701)) (node (node (lf 118759605141652) (lf 105561438289964) (lf 118759605141652) (lf 118759605141652)) (node (lf 13490503876) (lf 105014769303564) (lf 13490503876) (lf 13490503876)) (node (lf 16577880275) (lf 1062940778772611084) (lf 16577880275) (lf 16577880275)) (lf 819750800632234030)) (node (node (lf 1351843) (lf 105558753935412) (lf 1351843) (lf 1351843)) (node (lf 51132995624981) (lf 105014367158308) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056431) (lf 8707610890496253411364) (lf 2056431) (lf 2056431)) (lf 1080987068958376032))) (node (node (node (lf 872488965) (lf 1080943082922999824) (lf 872488965) (lf 872488965)) (node (lf 1089971177395601554) (lf 963875881695756352) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1843297) (lf 1062972120894373958) (lf 1843297) (lf 1843297)) (node (lf 3260741) (lf 1098989372906750020) (lf 3260741) (lf 3260741))) (node (node (lf 1204243) (lf 8265105201110486532124) (lf 1204243) (lf 1204243)) (node (lf 8388976669) (lf 9150593986731289870426) (lf 8388976669) (lf 8388976669)) (node (lf 7181262891) (lf 134151424737288) (lf 7181262891) (lf 7181262891)) (lf 3506557)) (node (node (lf 51129237020685) (lf 136347495596076) (lf 51129237020685) (lf 51129237020685)) (node (lf 8634058124478159274122) (lf 122610311200780) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147447) (lf 101162049536012) (lf 8121147447) (lf 8121147447)) (lf 864793393975787578)) (node (node (lf 10847144907794593103878) (lf 1008919572671742004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 103367511432038939215052822) (lf 1062972118746890278) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8657838145) (lf 1098986072224333860) (lf 8657838145) (lf 8657838145)) (lf 783705503087034384))) (node (node (node (lf 1543577607) (lf 85765396987932) (lf 1543577607) (lf 1543577607)) (node (lf 101717107957927) (lf 131954818023508) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892581) (lf 972892981051457618) (lf 1892581) (lf 1892581)) (node (lf 3162451) (lf 1098999269451071570) (lf 3162451) (lf 3162451))) (node (node (lf 46732801187861) (lf 1080959575597105196) (lf 46732801187861) (lf 46732801187861)) (node (lf 614467) (lf 105014366601224) (lf 614467) (lf 614467)) (node (lf 13429734148749317144620) (lf 134152767078408) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 927831143100301328)) (node (node (lf 1319063) (lf 864786790262145070) (lf 1319063) (lf 1319063)) (node (lf 131405532717199) (lf 1004411578487455764) (lf 131405532717199) (lf 131405532717199)) (node (lf 13872496543862660726840) (lf 16375414796) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 119860190797914)) (node (node (lf 58827831877675) (lf 1117015860944044084) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709622509769) (lf 134153237774378) (lf 123709622509769) (lf 123709622509769)) (node (lf 3318163) (lf 765703203097755686) (lf 3318163) (lf 3318163)) (lf 783705508321542160))) (node (node (node (lf 2885787659) (lf 837755296490618908) (lf 2885787659) (lf 2885787659)) (node (lf 16711622839) (lf 963883575726997582) (lf 16711622839) (lf 16711622839)) (node (lf 7047258181) (lf 134154915668056) (lf 7047258181) (lf 7047258181)) (lf 3408225)) (node (node (lf 14429642899) (lf 1080963973643681836) (lf 14429642899) (lf 14429642899)) (node (lf 12027736546106338197510) (lf 118760074313736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911055) (lf 81370839941132) (lf 16040911055) (lf 16040911055)) (lf 107212853706780)) (node (node (lf 6509830173) (lf 9150666020136072118318) (lf 6509830173) (lf 6509830173)) (node (lf 63228026216531) (lf 860285396368900132) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315707) (lf 8707691946493453205524) (lf 16846315707) (lf 16846315707)) (lf 113262784905294)) (node (node (lf 7315234853) (lf 9150548930943806783542) (lf 7315234853) (lf 7315234853)) (node (lf 121510733439179) (lf 882810542673657912) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293461) (lf 8707755008982864412714) (lf 3293461) (lf 3293461)) (lf 7896026197850478526480)))) (node (node (node (node (lf 1138821) (lf 1117002668415320080) (lf 1138821) (lf 1138821)) (node (lf 1974417) (lf 1117002671636545600) (lf 1974417) (lf 1974417)) (node (lf 14832853149) (lf 1062957271447494724) (lf 14832853149) (lf 14832853149)) (node (lf 3522863) (lf 7969903268128231079992) (lf 3522863) (lf 3522863))) (node (node (lf 13892722831) (lf 1080973872201596956) (lf 13892722831) (lf 13892722831)) (node (lf 3959791645) (lf 119855089664084) (lf 3959791645) (lf 3959791645)) (node (lf 16577781927) (lf 738671705165299720) (lf 16577781927) (lf 16577781927)) (lf 3252619)) (node (node (lf 10537361555) (lf 131954818023468) (lf 10537361555) (lf 10537361555)) (node (lf 1663051) (lf 122607894986764) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 882798990016725004) (lf 16309182643) (lf 16309182643)) (lf 107214061338670)) (node (node (lf 1351717) (lf 1080969471201902644) (lf 1351717) (lf 1351717)) (node (lf 48933972254741) (lf 1062972118612672548) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023647) (lf 7305676355290286866468) (lf 2023647) (lf 2023647)) (lf 136352529088632))) (node (node (node (lf 1409392645) (lf 8265105194513416765456) (lf 1409392645) (lf 1409392645)) (node (lf 31339638579237) (lf 9150593972437638709312) (lf 31339638579237) (lf 31339638579237)) (node (lf 1153045214564942040) (lf 945866985240674378) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211591) (lf 1062957271447568452) (lf 3211591) (lf 3211591))) (node (node (lf 10134659219) (lf 981870488995971100) (lf 10134659219) (lf 10134659219)) (node (lf 516143) (lf 1080987064193646688) (lf 516143) (lf 516143)) (node (lf 15906726059) (lf 93465468026888) (lf 15906726059) (lf 15906726059)) (lf 3441023)) (node (node (lf 121506840682645) (lf 1117010363385823276) (lf 121506840682645) (lf 121506840682645)) (node (lf 15906611397) (lf 129749620613132) (lf 15906611397) (lf 15906611397)) (node (lf 16712130775) (lf 134153572483084) (lf 16712130775) (lf 16712130775)) (lf 1008913531397734458)) (node (node (lf 15503581351) (lf 117653516222516) (lf 15503581351) (lf 15503581351)) (node (lf 135804116164807) (lf 1004403883382341674) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248952545) (lf 1098987171735978020) (lf 17248952545) (lf 17248952545)) (lf 864770297587662864))) (node (node (node (lf 11208351879) (lf 927827290380140572) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651925158) (lf 1008923977697722454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876131) (lf 1062964968028889170) (lf 1876131) (lf 1876131)) (node (lf 3424597) (lf 1099008065946878040) (lf 3424597) (lf 3424597))) (node (node (lf 10182981059645083369476) (lf 13422198828) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1663171) (lf 122606955347976) (lf 1663171) (lf 1663171)) (node (lf 16175177963) (lf 134153975185416) (lf 16175177963) (lf 16175177963)) (lf 1008895936393117712)) (node (node (lf 1269911) (lf 8855256906177794457646) (lf 1269911) (lf 1269911)) (node (lf 1071978770998050958) (lf 990896931314827284) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 141303956283577) (lf 7231862348601457147924) (lf 141303956283577) (lf 141303956283577)) (lf 136352865214584)) (node (node (lf 837765199679471754) (lf 136347764326452) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16711885015) (lf 1004410480989077554) (lf 16711885015) (lf 16711885015)) (node (lf 3211529) (lf 1098979475288686630) (lf 3211529) (lf 3211529)) (lf 109960826880016))) (node (node (node (lf 11476787339) (lf 963856087936040988) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 1117005965339295822) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 1062972122370768988) (lf 6778560549) (lf 6778560549)) (lf 3162467)) (node (node (lf 12416376981) (lf 109963645501484) (lf 12416376981) (lf 12416376981)) (node (lf 113812943986823) (lf 12818645000) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584211053) (lf 801730896981164044) (lf 7584211053) (lf 7584211053)) (lf 102265520603180)) (node (node (lf 1319069) (lf 109963377033268) (lf 1319069) (lf 1319069)) (node (lf 102158438020455122562727954) (lf 882810541331480612) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615725) (lf 1098987170662236180) (lf 8389615725) (lf 8389615725)) (lf 123158389325908)) (node (node (lf 11142328850567594852366) (lf 1116992771468492854) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8191345281055680184474) (lf 1004418177973239864) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178789) (lf 990885383489945642) (lf 3178789) (lf 3178789)) (lf 9150422809263519252496)))) (node (node (node (node (lf 1138823) (lf 8043708236831480463376) (lf 1138823) (lf 1138823)) (node (lf 30240126951443) (lf 8855365002464456196160) (lf 30240126951443) (lf 30240126951443)) (node (lf 794719) (lf 134155385471044) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 972878681561825336) (lf 3350935) (lf 3350935))) (node (node (lf 13892706439) (lf 8855364982673246896156) (lf 13892706439) (lf 13892706439)) (node (lf 4362510365) (lf 136347764326484) (lf 4362510365) (lf 4362510365)) (node (lf 13282196226605860044900) (lf 765702099425329160) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3506553)) (node (node (lf 12550627475) (lf 1008919572671741996) (lf 12550627475) (lf 12550627475)) (node (lf 12175328519692063694914) (lf 122608834625548) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16645005554) (lf 1062942977795899404) (lf 16645005554) (lf 16645005554)) (lf 123156241842228)) (node (node (lf 10773348927599370608674) (lf 13422460980) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12544200349672429617172) (lf 1004403883113906214) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 9445859000902036996286) (lf 1098971778572959780) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 7084252365015470014480))) (node (node (node (lf 4630683653) (lf 8265123208911926280208) (lf 4630683653) (lf 4630683653)) (node (lf 29140480991253) (lf 963883583377424462) (lf 29140480991253) (lf 29140480991253)) (node (lf 1153045214564909216) (lf 990902981514461258) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162443) (lf 1098989373040967750) (lf 3162443) (lf 3162443))) (node (node (lf 12013723795) (lf 9150666010240467468316) (lf 12013723795) (lf 12013723795)) (node (lf 1564847) (lf 105015306608690) (lf 1564847) (lf 1564847)) (node (lf 16846250155) (lf 972875381952888840) (lf 16846250155) (lf 16846250155)) (lf 79169333854224)) (node (node (lf 120957017759898) (lf 119855089664044) (lf 120957017759898) (lf 120957017759898)) (node (lf 15839494346) (lf 16376389644) (lf 15839494346) (lf 15839494346)) (node (lf 16577781975) (lf 111057654333452) (lf 16577781975) (lf 16577781975)) (lf 927848738507571264)) (node (node (lf 1368229) (lf 8322187316) (lf 1368229) (lf 1368229)) (node (lf 9076798002144061571222) (lf 909832139498405930) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 1098993768805842980) (lf 3162371) (lf 3162371)) (lf 963849490866208784))) (node (node (node (lf 13356032135) (lf 1008892084880769052) (lf 13356032135) (lf 13356032135)) (node (lf 1515577) (lf 1080983770759037018) (lf 1515577) (lf 1515577)) (node (lf 1990891) (lf 134155385585746) (lf 1990891) (lf 1990891)) (lf 3424599)) (node (node (lf 10537312389) (lf 131948911951916) (lf 10537312389) (lf 10537312389)) (node (lf 1459212463387459588) (lf 122607894986760) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7584211023) (lf 134155183292424) (lf 7584211023) (lf 7584211023)) (lf 107212853051420)) (node (node (lf 1237135) (lf 8264979110216524578862) (lf 1237135) (lf 1237135)) (node (lf 6510206993) (lf 1062930883168428052) (lf 6510206993) (lf 6510206993)) (node (lf 1121531563521802424) (lf 1098969578475929620) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 963883583041880142)) (node (node (lf 8633913991695749628042) (lf 8855301946572114755638) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1117015867454570696) (lf 972882534818578482) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3178765) (lf 8707664936990316838954) (lf 3178765) (lf 3178765)) (lf 981863889644191760))) (node (node (node (lf 13624500363) (lf 1116978477548339228) (lf 13624500363) (lf 13624500363)) (node (lf 855786745484361882) (lf 8265123242996786741326) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443547845) (lf 16376127592) (lf 16443547845) (lf 16443547845)) (lf 3178857)) (node (node (lf 14563942549) (lf 102262903357484) (lf 14563942549) (lf 14563942549)) (node (lf 8486466157489772093634) (lf 16376127496) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 17248952557) (lf 945846087204503564) (lf 17248952557) (lf 17248952557)) (lf 13423370284)) (node (node (lf 1319057) (lf 1080963973643681844) (lf 1319057) (lf 1319057)) (node (lf 981902380672499858) (lf 909832139095752740) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1007727) (lf 8117540251321749930004) (lf 1007727) (lf 1007727)) (lf 1008923977362178134)) (node (node (lf 11745452175) (lf 1008916280176803898) (lf 11745452175) (lf 11745452175)) (node (lf 1810525) (lf 891820491177246788) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 1099008062859870250) (lf 3309861) (lf 3309861)) (lf 864770298930003984))))) (node (node (node (node (node (lf 90117) (lf 9150449830861283524624) (lf 90117) (lf 90117)) (node (lf 8781505959233624260750) (lf 1008908579434659898) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398294557) (lf 1004418178778546244) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326247) (lf 1098997068280299570) (lf 3326247) (lf 3326247))) (node (node (lf 9887652997286160605194) (lf 9150422815860589019164) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4362559541) (lf 1080977168588996686) (lf 4362559541) (lf 4362559541)) (node (lf 7986815079) (lf 90162369495048) (lf 7986815079) (lf 7986815079)) (lf 3195245)) (node (node (lf 972878685320429716) (lf 1008911876090232876) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 119310502125765) (lf 105014366601228) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846332147) (lf 134151424737292) (lf 16846332147) (lf 16846332147)) (lf 136352529055788)) (node (node (lf 319523) (lf 102262903357492) (lf 319523) (lf 319523)) (node (lf 48933972369477) (lf 1004421475165995044) (lf 48933972369477) (lf 48933972369477)) (node (lf 2105567) (lf 6272640672762163413028) (lf 2105567) (lf 2105567)) (lf 1080983770423492698))) (node (node (node (lf 1597587) (lf 963849490866536464) (lf 1597587) (lf 1597587)) (node (lf 133603213631667) (lf 8043744292016778559552) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827035) (lf 108864469794886) (lf 1827035) (lf 1827035)) (node (lf 3178821) (lf 134152767471672) (lf 3178821) (lf 3178821))) (node (node (lf 1140957193) (lf 1116978477548601372) (lf 1140957193) (lf 1140957193)) (node (lf 3557138461) (lf 9150593984532266614870) (lf 3557138461) (lf 3557138461)) (node (lf 1925227) (lf 972867685371379720) (lf 1925227) (lf 1925227)) (lf 3391869)) (node (node (lf 1286173) (lf 119852807913516) (lf 1286173) (lf 1286173)) (node (lf 15772278987) (lf 118760074313740) (lf 15772278987) (lf 15772278987)) (node (lf 8121147507) (lf 891813885987192844) (lf 8121147507) (lf 8121147507)) (lf 107214598209590)) (node (node (lf 1368103) (lf 136352864600116) (lf 1368103) (lf 1368103)) (node (lf 103367511432038939215151174) (lf 1004421475300212774) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8658034785) (lf 1098979475154468900) (lf 8658034785) (lf 8658034785)) (lf 8264843985735028801552))) (node (node (node (lf 107763146588293) (lf 9150666003643397701648) (lf 107763146588293) (lf 107763146588293)) (node (lf 31339772796967) (lf 117661166649428) (lf 31339772796967) (lf 31339772796967)) (node (lf 843811) (lf 1062960569982378058) (lf 843811) (lf 843811)) (node (lf 3211601) (lf 1062960569982451786) (lf 3211601) (lf 3211601))) (node (node (lf 7748434236364146507923) (lf 837765192095219756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1153027620231119008) (lf 14965374984) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 68727060930661) (lf 972878680487821320) (lf 68727060930661) (lf 68727060930661)) (lf 878304191582781456)) (node (node (lf 188431) (lf 131949717749804) (lf 188431) (lf 188431)) (node (lf 61028197556295) (lf 1004403881905946644) (lf 61028197556295) (lf 61028197556295)) (node (lf 66527500640313) (lf 134154914824204) (lf 66527500640313) (lf 66527500640313)) (lf 113263121031246)) (node (node (lf 1400875) (lf 1080983764853276724) (lf 1400875) (lf 1400875)) (node (lf 66526426882133) (lf 122606955855914) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 1062939679261524004) (lf 3252619) (lf 3252619)) (lf 79173159059472))) (node (node (node (lf 145136608681990) (lf 8264925057125391384604) (lf 145136608681990) (lf 145136608681990)) (node (lf 12953526455) (lf 1117024662405972080) (lf 12953526455) (lf 12953526455)) (node (lf 8929278100447367282850) (lf 1062968266563772504) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490139)) (node (node (lf 1237127) (lf 109963377033260) (lf 1237127) (lf 1237127)) (node (lf 13490495621) (lf 111063492804616) (lf 13490495621) (lf 13490495621)) (node (lf 16175194319) (lf 828743699054886924) (lf 16175194319) (lf 16175194319)) (lf 981891931620196380)) (node (node (lf 8191210140627507527822) (lf 8855401021365870575662) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728595) (lf 1004393987374891044) (lf 1728595) (lf 1728595)) (node (lf 8389615675) (lf 7231952420594004721684) (lf 8389615675) (lf 8389615675)) (lf 1080977171206242382)) (node (node (lf 7315234859) (lf 1008906378532257846) (lf 7315234859) (lf 7315234859)) (node (lf 104575551798932480008470554) (lf 1062972119552196658) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3178773) (lf 882798992432857130) (lf 3178773) (lf 3178773)) (lf 7084369458605781860368)))) (node (node (node (node (lf 155655) (lf 963880281084444688) (lf 155655) (lf 155655)) (node (lf 16174817455) (lf 109964048367680) (lf 16174817455) (lf 16174817455)) (node (lf 68725987057693) (lf 107759119622212) (lf 68725987057693) (lf 68725987057693)) (node (lf 3359023) (lf 7969876246530466807864) (lf 3359023) (lf 3359023))) (node (node (lf 5301985295) (lf 864776898684125212) (lf 5301985295) (lf 5301985295)) (node (lf 3959857197) (lf 1008926169741606996) (lf 3959857197) (lf 3959857197)) (node (lf 16040911047) (lf 6979420168) (lf 16040911047) (lf 16040911047)) (lf 3285391)) (node (node (lf 3959660571) (lf 113263120072748) (lf 3959660571) (lf 3959660571)) (node (lf 118760746303684) (lf 122606955347980) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577880243) (lf 134151558971404) (lf 16577880243) (lf 16577880243)) (lf 837765199141748782)) (node (node (lf 1368227) (lf 963875879145439284) (lf 1368227) (lf 1368227)) (node (lf 46734814781461) (lf 90166933577764) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056415) (lf 1098969579549671460) (lf 2056415) (lf 2056415)) (lf 1117015865977405536))) (node (node (node (lf 1409359877) (lf 1116971880478834704) (lf 1409359877) (lf 1409359877)) (node (lf 1089973376418857106) (lf 8265123235300205346880) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510321753) (lf 134153706717247) (lf 6510321753) (lf 6510321753)) (node (lf 3293509) (lf 1098993770953326660) (lf 3293509) (lf 3293509))) (node (node (lf 3422724115) (lf 8855401011470265925660) (lf 3422724115) (lf 3422724115)) (node (lf 532543) (lf 1008926171620704346) (lf 532543) (lf 532543)) (node (lf 16040960235) (lf 828753594659684360) (lf 16040960235) (lf 16040960235)) (lf 3359103)) (node (node (lf 6241361941) (lf 8322187308) (lf 6241361941) (lf 6241361941)) (node (lf 14832722117) (lf 12818645004) (lf 14832722117) (lf 14832722117)) (node (lf 7986667575) (lf 134152767078412) (lf 7986667575) (lf 7986667575)) (lf 109964250529850)) (node (node (lf 10847144912192639614982) (lf 1080977167783411764) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311441748167) (lf 134153237741606) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249018097) (lf 7453376408669798318116) (lf 17249018097) (lf 17249018097)) (lf 79168327221264))) (node (node (node (lf 2617319431) (lf 819740897712635932) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669491) (lf 136352864600148) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925349) (lf 1004421478253002834) (lf 1925349) (lf 1925349)) (node (lf 3277139) (lf 134154512302162) (lf 3277139) (lf 3277139))) (node (node (lf 10182836931262867980292) (lf 100059182432300) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 680003) (lf 122606552645640) (lf 680003) (lf 680003)) (node (lf 13429788193594314407980) (lf 134153572483080) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 107212048072720)) (node (node (lf 1319055) (lf 1008901980485484590) (lf 1319055) (lf 1319055)) (node (lf 131405532684431) (lf 1004413777510744084) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905775554777) (lf 134156257165324) (lf 136905775554777) (lf 136905775554777)) (lf 123158725419104)) (node (node (lf 58827831894059) (lf 123153624596532) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101272279) (lf 134155385258026) (lf 15101272279) (lf 15101272279)) (node (lf 3326211) (lf 8707628905994274553894) (lf 3326211) (lf 3326211)) (lf 819734300642934800))) (node (node (node (lf 5033271307) (lf 864776894657495068) (lf 5033271307) (lf 5033271307)) (node (lf 1581241) (lf 981897974504915022) (lf 1581241) (lf 1581241)) (node (lf 7047258149) (lf 134155385634904) (lf 7047258149) (lf 7047258149)) (lf 3440993)) (node (node (lf 12282159239) (lf 1116992771199516716) (lf 12282159239) (lf 12282159239)) (node (lf 12027736550504384708614) (lf 122610042732552) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040714415) (lf 134150350864396) (lf 16040714415) (lf 16040714415)) (lf 95668450738220)) (node (node (lf 4362346513) (lf 1080959576402952238) (lf 4362346513) (lf 4362346513)) (node (lf 50033618214931) (lf 1004400584444756004) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846250203) (lf 1098979474080727060) (lf 16846250203) (lf 16846250203)) (lf 117660831105108)) (node (node (lf 59926403915789) (lf 9150593966940080570422) (lf 59926403915789) (lf 59926403915789)) (node (lf 138003542139091) (lf 1004410481391730744) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326229) (lf 909820590197129258) (lf 3326229) (lf 3326229)) (lf 9150404794865009737744)))) (node (node (node (node (lf 1204357) (lf 109960827469840) (lf 1204357) (lf 1204357)) (node (lf 16174817425) (lf 109964048695360) (lf 16174817425) (lf 16174817425)) (node (lf 15101304989) (lf 1062972120760156228) (lf 15101304989) (lf 15101304989)) (node (lf 3162419) (lf 909828286778523704) (lf 3162419) (lf 3162419))) (node (node (lf 11745222795) (lf 109961632776220) (lf 11745222795) (lf 11745222795)) (node (lf 8389091373) (lf 1080987063388209236) (lf 8389091373) (lf 8389091373)) (node (lf 15503777959) (lf 828743699054886920) (lf 15503777959) (lf 15503777959)) (lf 3375481)) (node (node (lf 10537361547) (lf 136352864600108) (lf 10537361547) (lf 10537361547)) (node (lf 50033081278475) (lf 107764957872140) (lf 50033081278475) (lf 50033081278475)) (node (lf 9224480056519836713138) (lf 891806189405683724) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1008913530592428078)) (node (node (lf 29140078338053) (lf 1116998268757737524) (lf 29140078338053) (lf 29140078338053)) (node (lf 51132995510293) (lf 134153237725220) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023615) (lf 8117333094534983532580) (lf 2023615) (lf 2023615)) (lf 702640709660016656))) (node (node (node (lf 2483134469) (lf 8855401004873196158992) (lf 2483134469) (lf 2483134469)) (node (lf 31339638579221) (lf 1008911877969543232) (lf 31339638579221) (lf 31339638579221)) (node (lf 1013431976714764448) (lf 1004418179181199434) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227975) (lf 134153572778052) (lf 3227975) (lf 3227975))) (node (node (lf 10403094675) (lf 8855446047466539712540) (lf 10403094675) (lf 10403094675)) (node (lf 1581247) (lf 1117015861212676192) (lf 1581247) (lf 1581247)) (node (lf 16040943819) (lf 134151827439624) (lf 16040943819) (lf 16040943819)) (lf 3473791)) (node (node (lf 87971467575444) (lf 117656066375724) (lf 87971467575444) (lf 87971467575444)) (node (lf 129757137682628) (lf 129757338238988) (lf 129757137682628) (lf 129757137682628)) (node (lf 16712130743) (lf 909835981346619404) (lf 16712130743) (lf 16712130743)) (lf 1080971125435793466)) (node (node (lf 12282290311) (lf 119852807913524) (lf 12282290311) (lf 12282290311)) (node (lf 118211661586583) (lf 882810541734133802) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248952513) (lf 909817291662245924) (lf 17248952513) (lf 17248952513)) (lf 109960826814480))) (node (node (node (lf 13355835527) (lf 85767544471580) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925142) (lf 1080981571735781462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 1062972121699680338) (lf 1925351) (lf 1925351)) (node (lf 3490133) (lf 1062970465587101788) (lf 3490133) (lf 3490133))) (node (node (lf 83418980840616371454885892) (lf 113254932578348) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1728707) (lf 105015306240008) (lf 1728707) (lf 1728707)) (node (lf 16175177957) (lf 134154512121864) (lf 16175177957) (lf 16175177957)) (lf 1080953530431176720)) (node (node (lf 1269903) (lf 7084387489496965791790) (lf 1269903) (lf 1269903)) (node (lf 1071978770998018190) (lf 1004423673115541524) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905641107641) (lf 1098968478964285460) (lf 136905641107641) (lf 136905641107641)) (lf 13423370364)) (node (node (lf 1053944579064422562) (lf 900825490804703286) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15101272265) (lf 891817741525762098) (lf 15101272265) (lf 15101272265)) (node (lf 3227913) (lf 1098986072358551590) (lf 3227913) (lf 3227913)) (lf 927820693310439440))) (node (node (node (lf 13624270987) (lf 981870486713958428) (lf 13624270987) (lf 13624270987)) (node (lf 3959840811) (lf 113258019848270) (lf 3959840811) (lf 3959840811)) (node (lf 16443613413) (lf 134155385667676) (lf 16443613413) (lf 16443613413)) (lf 3195235)) (node (node (lf 14563860629) (lf 102260219002924) (lf 14563860629) (lf 14563860629)) (node (lf 127008023060679) (lf 14966128648) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194665) (lf 882795691481792524) (lf 7584194665) (lf 7584194665)) (lf 102259078152236)) (node (node (lf 10805813393) (lf 100061195714612) (lf 10805813393) (lf 10805813393)) (node (lf 120410953375891) (lf 1004410480049553444) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389501021) (lf 909808495569223700) (lf 8389501021) (lf 8389501021)) (lf 131954482479188)) (node (node (lf 11142328850567594819598) (lf 8043645209526441345082) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029675162) (lf 122607895380024) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195173) (lf 1098999266766716970) (lf 3195173) (lf 3195173)) (lf 837748703850086416)))) (node (node (node (node (lf 1204359) (lf 8265069165716397735952) (lf 1204359) (lf 1204359)) (node (lf 32439150206995) (lf 927847084676726848) (lf 32439150206995) (lf 32439150206995)) (node (lf 778331) (lf 1004413780866187334) (lf 778331) (lf 778331)) (node (lf 3440961) (lf 8707836081472738623544) (lf 3440961) (lf 3440961))) (node (node (lf 13892968591) (lf 963856087936303132) (lf 13892968591) (lf 13892968591)) (node (lf 8389140533) (lf 8265123247394833252438) (lf 8389140533) (lf 8389140533)) (node (lf 1621357445551800420) (lf 828752495148040200) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3539321)) (node (node (lf 14698111123) (lf 1080977167783411756) (lf 14698111123) (lf 14698111123)) (node (lf 12175256455500754599946) (lf 111063492804620) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136355885498596) (lf 134151827439628) (lf 136355885498596) (lf 136355885498596)) (lf 123158389325876)) (node (node (lf 10773348923200854310916) (lf 117661166649396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1761367) (lf 1004410480183771174) (lf 1761367) (lf 1761367)) (node (lf 8658067577) (lf 6789203550022498926628) (lf 8658067577) (lf 8658067577)) (lf 900805697044971536))) (node (node (node (lf 4630814725) (lf 8855419019271705673744) (lf 4630814725) (lf 4630814725)) (node (lf 3825639461) (lf 1008919579651211342) (lf 3825639461) (lf 3825639461)) (node (lf 843877) (lf 1004423676739420234) (lf 843877) (lf 843877)) (node (lf 3195211) (lf 1098993771087544390) (lf 3195211) (lf 3195211))) (node (node (lf 14161207443) (lf 1080949680798302236) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 105015709261880) (lf 1581121) (lf 1581121)) (node (lf 15772246187) (lf 97863514603528) (lf 15772246187) (lf 15772246187)) (lf 79168327147536)) (node (node (lf 120956816408724) (lf 1080987063388209196) (lf 120956816408724) (lf 120956816408724)) (node (lf 15839494340) (lf 860277698713649172) (lf 15839494340) (lf 15839494340)) (node (lf 16577781943) (lf 134153975185420) (lf 16577781943) (lf 16577781943)) (lf 1008913531800387648)) (node (node (lf 12416508069) (lf 1008923970718318644) (lf 12416508069) (lf 12416508069)) (node (lf 9076798002144061472918) (lf 972882534281707562) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3187075) (lf 8117540260117842952228) (lf 3187075) (lf 3187075)) (lf 981863889644126224))) (node (node (node (lf 891803995751956615) (lf 1080949679992438812) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 35737953558581) (lf 1117012567778066522) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925315) (lf 990910678095855704) (lf 1925315) (lf 1925315)) (lf 3490135)) (node (node (lf 85771907383428) (lf 136347495333932) (lf 85771907383428) (lf 85771907383428)) (node (lf 1459221259480481796) (lf 107764957872136) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584210991) (lf 129749620686856) (lf 7584210991) (lf 7584210991)) (lf 837759151358033948)) (node (node (lf 1564823) (lf 8855274920576303972398) (lf 1564823) (lf 1564823)) (node (lf 7583948817) (lf 1062972117538930708) (lf 7583948817) (lf 7583948817)) (node (lf 1153058410315055288) (lf 6789167512429386874900) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 981897981551394894)) (node (node (lf 3020251173) (lf 864791192335286326) (lf 3020251173) (lf 3020251173)) (node (lf 1794139) (lf 990896933328093234) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 1098976177022189610) (lf 3195149) (lf 3195149)) (lf 1008885487811067920))) (node (node (node (lf 909820593553129611) (lf 85770228891676) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1126004372998078634) (lf 8855419053356566134862) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443547813) (lf 16376389736) (lf 16443547813) (lf 16443547813)) (lf 3211625)) (node (node (lf 14564139157) (lf 109964048203820) (lf 14564139157) (lf 14564139157)) (node (lf 7896134315035445444742) (lf 16375341064) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140753663541484) (lf 972867685371379724) (lf 140753663541484) (lf 140753663541484)) (lf 13086916652)) (node (node (lf 1581217) (lf 100063880069172) (lf 1581217) (lf 1581217)) (node (lf 1089988771729391762) (lf 909817291058266148) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 115457138689183988937637950) (lf 1098997066267033620) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1080981571400237142)) (node (node (lf 16040452267) (lf 1080973874214862906) (lf 16040452267) (lf 16040452267)) (node (lf 53332555817045) (lf 1004411581708681284) (lf 53332555817045) (lf 53332555817045)) (node (lf 3326245) (lf 7231952437086679138354) (lf 3326245) (lf 3326245)) (lf 7896071233846752313360))))) (node (node (node (node (node (lf 155653) (lf 864770301614358544) (lf 155653) (lf 155653)) (node (lf 1581231) (lf 1080966173472718906) (lf 1581231) (lf 1581231)) (node (lf 68725718605853) (lf 1004421477313478724) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162411) (lf 1098999267303587890) (lf 3162411) (lf 3162411))) (node (node (lf 9887652997285959254020) (lf 837755300919853084) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362559533) (lf 1117005965608026190) (lf 4362559533) (lf 4362559533)) (node (lf 7047274567) (lf 93461307031560) (lf 7047274567) (lf 7047274567)) (lf 3244397)) (node (node (lf 118759605059732) (lf 1080969471201902636) (lf 118759605059732) (lf 118759605059732)) (node (lf 118760746303684) (lf 122606552645644) (lf 118760746303684) (lf 118760746303684)) (node (lf 16443662547) (lf 765703198936973324) (lf 16443662547) (lf 16443662547)) (lf 10939760684)) (node (node (lf 352291) (lf 109964048203828) (lf 352291) (lf 352291)) (node (lf 48933972369429) (lf 990896932388569124) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105535) (lf 7231871364596804927524) (lf 2105535) (lf 2105535)) (lf 119859854671962))) (node (node (node (lf 7158066364012550996100) (lf 981863889644453904) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837769598262853778) (lf 8265105220901695832128) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1827031) (lf 122608834904134) (lf 1827031) (lf 1827031)) (node (lf 3195205) (lf 1099008063799394360) (lf 3195205) (lf 3195205))) (node (node (lf 2214731785) (lf 85770229153820) (lf 2214731785) (lf 2214731785)) (node (lf 8389042221) (lf 1008923972597448790) (lf 8389042221) (lf 8389042221)) (node (lf 7315742795) (lf 90166933094408) (lf 7315742795) (lf 7315742795)) (lf 3416479)) (node (node (lf 2214830101) (lf 123151745450028) (lf 2214830101) (lf 2214830101)) (node (lf 13893197963) (lf 122610042732556) (lf 13893197963) (lf 13893197963)) (node (lf 8121147495) (lf 909828284765110284) (lf 8121147495) (lf 8121147495)) (lf 1008913531129298998)) (node (node (lf 30239724199943) (lf 13422788660) (lf 30239724199943) (lf 30239724199943)) (node (lf 103366625961301253300994070) (lf 1004423674323501094) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8658034753) (lf 882795693897973796) (lf 8658034753) (lf 8658034753)) (lf 8855139796094808195088))) (node (node (node (lf 1105927) (lf 1080943083728535568) (lf 1105927) (lf 1105927)) (node (lf 65424633258023) (lf 119860189937748) (lf 65424633258023) (lf 65424633258023)) (node (lf 942187) (lf 1062972121162809418) (lf 942187) (lf 942187)) (node (lf 3244369) (lf 134153975431242) (lf 3244369) (lf 3244369))) (node (node (lf 1220629) (lf 109962840096812) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 105013292728328) (lf 565315) (lf 565315)) (node (lf 62129722662957) (lf 101162049536008) (lf 62129722662957) (lf 62129722662957)) (lf 878307490117713936)) (node (node (lf 86441664369572614215221262) (lf 136347764326444) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405532717255) (lf 882810540257738772) (lf 131405532717255) (lf 131405532717255)) (node (lf 13872528070710259417176) (lf 134155183292428) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 13423370324)) (node (node (lf 32438747504683) (lf 119855089664052) (lf 32438747504683) (lf 32438747504683)) (node (lf 66526963769431) (lf 1062954526829281322) (lf 66526963769431) (lf 66526963769431)) (node (lf 3285391) (lf 134151425294372) (lf 3285391) (lf 3285391)) (lf 783705503489703952))) (node (node (node (lf 145136608681988) (lf 8855220867485170778140) (lf 145136608681988) (lf 145136608681988)) (node (lf 1515703) (lf 131954818121840) (lf 1515703) (lf 1515703)) (node (lf 1876069) (lf 1062972122102333528) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 1499287) (lf 927841584031383596) (lf 1499287) (lf 1499287)) (node (lf 1026930679425286276) (lf 122609103093768) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194287) (lf 882786895388639244) (lf 16175194287) (lf 16175194287)) (lf 1116999920441557020)) (node (node (lf 2214830097) (lf 9150593962542034059310) (lf 2214830097) (lf 2214830097)) (node (lf 50033618231379) (lf 860280998322323492) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255135803) (lf 7305739396888977145876) (lf 8255135803) (lf 8255135803)) (lf 1080977173353726030)) (node (node (lf 59926403964941) (lf 1116992771199762486) (lf 59926403964941) (lf 59926403964941)) (node (lf 104576584825608357357961242) (lf 134153237839922) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195157) (lf 8707746001783609655338) (lf 3195157) (lf 3195157)) (lf 900819990696345616)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008916277358231568) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1581201) (lf 1008916280579457088) (lf 1581201) (lf 1581201)) (node (lf 68725718556701) (lf 122608700686404) (lf 68725718556701) (lf 68725718556701)) (node (lf 3457327) (lf 1098986073566511160) (lf 3457327) (lf 3457327))) (node (node (lf 9731956875) (lf 109961632448540) (lf 9731956875) (lf 9731956875)) (node (lf 3959857181) (lf 1080983764853276756) (lf 3959857181) (lf 3959857181)) (node (lf 16040911015) (lf 129749619933192) (lf 16040911015) (lf 16040911015)) (lf 3408241)) (node (node (lf 6107144219) (lf 13422460972) (lf 6107144219) (lf 6107144219)) (node (lf 14497161414) (lf 105015306240012) (lf 14497161414) (lf 14497161414)) (node (lf 16846315731) (lf 801734195516096524) (lf 16846315731) (lf 16846315731)) (lf 864786796906020910)) (node (node (lf 1400995) (lf 981890277923356724) (lf 1400995) (lf 1400995)) (node (lf 51133264076869) (lf 122606553202724) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056383) (lf 6567806592340562624548) (lf 2056383) (lf 2056383)) (lf 123158389555296))) (node (node (node (lf 2483101701) (lf 79173159387152) (lf 2483101701) (lf 2483101701)) (node (lf 8929061901273685835922) (lf 981890280205271104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 106390194929471084095537184) (lf 134153707708486) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3342661) (lf 1098997069488259140) (lf 3342661) (lf 3342661))) (node (node (lf 5570207763) (lf 9150548916650155622428) (lf 5570207763) (lf 5570207763)) (node (lf 516155) (lf 1080983765658763354) (lf 516155) (lf 516155)) (node (lf 16846266603) (lf 134151558971400) (lf 16846266603) (lf 16846266603)) (lf 3383707)) (node (node (lf 6241361933) (lf 1008923970718318636) (lf 6241361933) (lf 6241361933)) (node (lf 15906463941) (lf 14966128652) (lf 15906463941) (lf 15906463941)) (node (lf 16712130803) (lf 972885277557686284) (lf 16712130803) (lf 16712130803)) (lf 927848738104918074)) (node (node (lf 12282355879) (lf 1117005965339246644) (lf 12282355879) (lf 12282355879)) (node (lf 135804250415303) (lf 134155385225254) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249018081) (lf 891802893152731172) (lf 17249018081) (lf 17249018081)) (lf 819734300642869264))) (node (node (node (lf 4764803079) (lf 864776894657429532) (lf 4764803079) (lf 4764803079)) (node (lf 135801968418983) (lf 13422788692) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990885) (lf 1004423677276291154) (lf 1990885) (lf 1990885)) (node (lf 3375445) (lf 1099008065544224850) (lf 3375445) (lf 3375445))) (node (node (lf 10182981046450943836164) (lf 102258474123308) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1614019) (lf 122606686879752) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845590572) (lf 134153706717192) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 963877532305375248)) (node (node (lf 1564833) (lf 6863008546213539004462) (lf 1564833) (lf 1564833)) (node (lf 1071978770998051014) (lf 1004418175557320724) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905775554745) (lf 6567779561946705330196) (lf 136905775554745) (lf 136905775554745)) (lf 123158725681248)) (node (node (lf 90068884532266470469812234) (lf 1117024657037197364) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 136903762043081) (lf 1004403883919212594) (lf 136903762043081) (lf 136903762043081)) (node (lf 3350935) (lf 1098976176753754150) (lf 3350935) (lf 3350935)) (lf 837748699420852240))) (node (node (node (lf 5033385995) (lf 109961632186396) (lf 5033385995) (lf 5033385995)) (node (lf 16711688377) (lf 1008919572671791182) (lf 16711688377) (lf 16711688377)) (node (lf 7315693637) (lf 120959097700444) (lf 7315693637) (lf 7315693637)) (lf 3490145)) (node (node (lf 14429642887) (lf 100063880069164) (lf 14429642887) (lf 14429642887)) (node (lf 118211393167559) (lf 120959097602056) (lf 118211393167559) (lf 118211393167559)) (node (lf 8855513644349823500462) (lf 747687700647411724) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 4496719916)) (node (node (lf 6509830161) (lf 837769590141796404) (lf 6509830161) (lf 6509830161)) (node (lf 63228026183699) (lf 860288694903832612) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846250171) (lf 882786897804951572) (lf 16846250171) (lf 16846250171)) (lf 119859854393428)) (node (node (lf 7315234829) (lf 1008906380411404342) (lf 7315234829) (lf 7315234829)) (node (lf 121510733373595) (lf 1004411580903374904) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440927) (lf 1098989371161919530) (lf 3440927) (lf 3440927)) (lf 7084387473004291375120)))) (node (node (node (node (lf 1335429) (lf 927820693713305616) (lf 1335429) (lf 1335429)) (node (lf 131954281660560) (lf 927847081992372288) (lf 131954281660560) (lf 131954281660560)) (node (lf 123160135155868) (lf 134153572483135) (lf 123160135155868) (lf 123160135155868)) (node (lf 3359031) (lf 1098993770148020280) (lf 3359031) (lf 3359031))) (node (node (lf 13892706443) (lf 927827290783072284) (lf 13892706443) (lf 13892706443)) (node (lf 8389091357) (lf 123153624596564) (lf 8389091357) (lf 8389091357)) (node (lf 1108016365720617126) (lf 882786895388639240) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424633)) (node (node (lf 12550643867) (lf 13422788652) (lf 12550643867) (lf 12550643867)) (node (lf 58829174300683) (lf 122608700391436) (lf 58829174300683) (lf 58829174300683)) (node (lf 136355885498596) (lf 990885382684229644) (lf 136355885498596) (lf 136355885498596)) (lf 1080971124630487086)) (node (node (lf 55528894341157) (lf 105561438289972) (lf 55528894341157) (lf 55528894341157)) (node (lf 12544200349672429731908) (lf 134155385208868) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1958111) (lf 765702103586127908) (lf 1958111) (lf 1958111)) (lf 702640710196887568))) (node (node (node (lf 4630618117) (lf 9150548910053085855760) (lf 4630618117) (lf 4630618117)) (node (lf 3557187621) (lf 9150666030031676768320) (lf 3557187621) (lf 3557187621)) (node (lf 9445746397716005191840) (lf 972888583004946506) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293511) (lf 1099008064604700740) (lf 3293511) (lf 3293511))) (node (node (lf 12013707411) (lf 9150593952646429409308) (lf 12013707411) (lf 12013707411)) (node (lf 1564859) (lf 1117024657305698416) (lf 1564859) (lf 1564859)) (node (lf 16040943787) (lf 891810587452260360) (lf 16040943787) (lf 16040943787)) (lf 3506559)) (node (node (lf 990879889489084564) (lf 1008926169741606956) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14765605060) (lf 16376127500) (lf 14765605060) (lf 14765605060)) (node (lf 16577880279) (lf 1062958370958917644) (lf 16577880279) (lf 16577880279)) (lf 102265521143866)) (node (node (lf 15503646887) (lf 123151745450036) (lf 15503646887) (lf 15503646887)) (node (lf 9076798002144061571270) (lf 1004410480452206634) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248821441) (lf 8707773020082839044132) (lf 17248821441) (lf 17248821441)) (lf 927820693310373904))) (node (node (node (lf 11208417415) (lf 963856087935975452) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651826838) (lf 1117010368754810966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 134154512121919) (lf 1990887) (lf 1990887)) (node (lf 3359063) (lf 134155183390812) (lf 3359063) (lf 3359063))) (node (node (lf 10182981059645553156100) (lf 5637570604) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1613893) (lf 122607492284424) (lf 1613893) (lf 1613893)) (node (lf 131957302051044) (lf 990910671452045320) (lf 131957302051044) (lf 131957302051044)) (lf 1116999919636250640)) (node (node (lf 1564827) (lf 900822191732899886) (lf 1564827) (lf 1564827)) (node (lf 8781650092016033906830) (lf 105013293416468) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153058410315284696) (lf 6789149498030877360148) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 113255335444515)) (node (node (lf 1053937981793255562) (lf 864791189650931766) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16711950553) (lf 1004411580500721714) (lf 16711950553) (lf 16711950553)) (node (lf 3293449) (lf 1098993768940060710) (lf 3293449) (lf 3293449)) (lf 79170474770448))) (node (node (node (lf 11476885643) (lf 1008892084880834588) (lf 11476885643) (lf 11476885643)) (node (lf 102816351084699) (lf 8265105228598277226574) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906676933) (lf 129755190755432) (lf 15906676933) (lf 15906676933)) (lf 3309923)) (node (node (lf 14564139159) (lf 1008908577555300396) (lf 14564139159) (lf 14564139159)) (node (lf 118210990497927) (lf 129755190755336) (lf 118210990497927) (lf 118210990497927)) (node (lf 13577380161132323242088) (lf 891802890870751244) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 105564055535660)) (node (node (lf 12953329821) (lf 963870381587218484) (lf 12953329821) (lf 12953329821)) (node (lf 133605361344659) (lf 891817740586237988) (lf 133605361344659) (lf 133605361344659)) (node (lf 14020102025499227553884) (lf 1098989369685524500) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 13087244372)) (node (node (lf 91277957943849737030778894) (lf 8265006138411358617658) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9224371956933029609626) (lf 1062972119954849848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227941) (lf 1062942977796407338) (lf 3227941) (lf 3227941)) (lf 900825488254566416)))) (node (node (node (node (lf 1335431) (lf 8855364976076177129488) (lf 1335431) (lf 1335431)) (node (lf 32439284424723) (lf 1008911876090396736) (lf 32439284424723) (lf 32439284424723)) (node (lf 778327) (lf 1004418178912763974) (lf 778327) (lf 778327)) (node (lf 3506497) (lf 1098997068682952760) (lf 3506497) (lf 3506497))) (node (node (lf 7600842263877932630150) (lf 981870486714220572) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362444829) (lf 9150566962934502342742) (lf 4362444829) (lf 4362444829)) (node (lf 1621361843598311524) (lf 882795691481792520) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3187075)) (node (node (lf 12550627467) (lf 1117005965339246636) (lf 12550627467) (lf 12550627467)) (node (lf 12175328513094792527882) (lf 122609103093772) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443654372) (lf 1062947375842476044) (lf 16443654372) (lf 16443654372)) (lf 131952334995508)) (node (node (lf 10773348927598900822020) (lf 119860189937716) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48934106587207) (lf 1004411579695415334) (lf 48934106587207) (lf 48934106587207)) (node (lf 8658067569) (lf 8707664933691781955620) (lf 8658067569) (lf 8658067569)) (lf 7600761199080276983824))) (node (node (node (lf 11074183301) (lf 981863891926204432) (lf 11074183301) (lf 11074183301)) (node (lf 3825639445) (lf 1080977173689270350) (lf 3825639445) (lf 3825639445)) (node (lf 876645) (lf 111063493050442) (lf 876645) (lf 876645)) (node (lf 3244363) (lf 1098999268645765190) (lf 3244363) (lf 3244363))) (node (node (lf 12013756563) (lf 1116978477817331740) (lf 12013756563) (lf 12013756563)) (node (lf 11806492703664705568800) (lf 122608834625599) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9224444023324234301610) (lf 134152364376072) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 89619861766160)) (node (node (lf 120957017759892) (lf 1117015860944044076) (lf 120957017759892) (lf 120957017759892)) (node (lf 1695823) (lf 1004392886789505044) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 134154512121868) (lf 16577650871) (lf 16577650871)) (lf 1080971125838446656)) (node (node (lf 1515687) (lf 1080981565829988404) (lf 1515687) (lf 1515687)) (node (lf 9076798001593970114710) (lf 990896932791222314) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 8707836070477622345764) (lf 3195139) (lf 3195139)) (lf 1008885487811002384))) (node (node (node (lf 1188959098322862084) (lf 1116978477548273692) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 66524279136309) (lf 1080987069293920352) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925283) (lf 1004423677678944344) (lf 1925283) (lf 1925283)) (lf 3359067)) (node (node (lf 5838659591) (lf 8321925164) (lf 5838659591) (lf 5838659591)) (node (lf 11953940565910645915652) (lf 122608700391432) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449731119) (lf 16375414792) (lf 7449731119) (lf 7449731119)) (lf 864780749122306076)) (node (node (lf 1826967) (lf 837765196524503086) (lf 1826967) (lf 1826967)) (node (lf 7584096273) (lf 134153237594132) (lf 7584096273) (lf 7584096273)) (node (lf 1153058410180837560) (lf 765693307493105684) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 1008919577168183374)) (node (node (lf 24741897609229) (lf 1080973873946427446) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133398278219) (lf 1004423675128807474) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244301) (lf 7969822195638356869162) (lf 3244301) (lf 3244301)) (lf 1080943082922737680))) (node (node (node (lf 24740957921293) (lf 8855256896282189807644) (lf 24740957921293) (lf 24740957921293)) (node (lf 1126004372998078618) (lf 9150593980134220103758) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15369543845) (lf 134156257845356) (lf 15369543845) (lf 15369543845)) (lf 3309929)) (node (node (lf 14564139169) (lf 927847081589604396) (lf 14564139169) (lf 14564139169)) (node (lf 8486430125394151096454) (lf 16376389640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990771) (lf 990882084149297164) (lf 1990771) (lf 1990771)) (lf 117660831105068)) (node (node (lf 1843361) (lf 864793387331960884) (lf 1843361) (lf 1843361)) (node (lf 1089990970752647314) (lf 1004413778584485924) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2105595) (lf 1098999265290321940) (lf 2105595) (lf 2105595)) (lf 117660831416406)) (node (node (lf 11745419407) (lf 8043744288718243676218) (lf 11745419407) (lf 11745419407)) (node (lf 68725987057755) (lf 909834889686761540) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162407) (lf 1098979476093993010) (lf 3162407) (lf 3162407)) (lf 8043645186436697161744))))) (node (node (node (node (node (lf 548869) (lf 927851484065415184) (lf 548869) (lf 548869)) (node (lf 1433745) (lf 1116994970491748410) (lf 1433745) (lf 1433745)) (node (lf 68725987057749) (lf 1004423676336767044) (lf 68725987057749) (lf 68725987057749)) (node (lf 3244331) (lf 1062947375842918450) (lf 3244331) (lf 3244331))) (node (node (lf 9887652997286160605188) (lf 900825489059872796) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4362559517) (lf 981902372551442516) (lf 4362559517) (lf 4362559517)) (node (lf 7047274535) (lf 101158827950088) (lf 7047274535) (lf 7047274535)) (lf 3309933)) (node (node (lf 118759605141654) (lf 1116998268757737516) (lf 118759605141654) (lf 118759605141654)) (node (lf 118760746303684) (lf 122606686879756) (lf 118760746303684) (lf 118760746303684)) (node (lf 16443662515) (lf 828753594659684364) (lf 16443662515) (lf 16443662515)) (lf 95668450787374)) (node (node (lf 417827) (lf 927847081589604404) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 1004423674189283364) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056439) (lf 747687705076613156) (lf 2056439) (lf 2056439)) (lf 1080987066810892384))) (node (node (node (lf 1089541) (lf 1008885487811330064) (lf 1089541) (lf 1089541)) (node (lf 1089973376620322978) (lf 9150548936441364922432) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1827023) (lf 1062958376529264710) (lf 1827023) (lf 1827023)) (node (lf 3227973) (lf 1098987173883461700) (lf 3227973) (lf 3227973))) (node (node (lf 10738606222) (lf 8043744272225569259548) (lf 10738606222) (lf 10738606222)) (node (lf 8389042205) (lf 8855446081551400173658) (lf 8389042205) (lf 8389042205)) (node (lf 7315742763) (lf 1062939679260966920) (lf 7315742763) (lf 7315742763)) (lf 3441021)) (node (node (lf 1946329101) (lf 131948912214060) (lf 1946329101) (lf 1946329101)) (node (lf 129207314800843) (lf 120959097602060) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147479) (lf 972878680487821324) (lf 8121147479) (lf 8121147479)) (lf 1080971125167358006)) (node (node (lf 56628540203047) (lf 113255335444532) (lf 56628540203047) (lf 56628540203047)) (node (lf 103367511432038939215151126) (lf 122606687420454) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8657969249) (lf 8707745998485074772004) (lf 8657969249) (lf 8657969249)) (lf 702640715028725776))) (node (node (node (lf 1006706695) (lf 1116971880747565072) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407757334) (lf 123158724870228) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106994141370981130044981282) (lf 134155385520202) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342673) (lf 1098997070427783250) (lf 3342673) (lf 3342673))) (node (node (lf 46732801122323) (lf 1008901980485435436) (lf 46732801122323) (lf 46732801122323)) (node (lf 581699) (lf 122605478772744) (lf 581699) (lf 581699)) (node (lf 68727060930605) (lf 1062950674377408520) (lf 68727060930605) (lf 68727060930605)) (lf 109964250185744)) (node (node (lf 1319067) (lf 837765192095268910) (lf 1319067) (lf 1319067)) (node (lf 113813078204559) (lf 1004410478975811604) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872528070710259286072) (lf 129749620686860) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 117661167542358)) (node (node (lf 58827026571307) (lf 1080987063388209204) (lf 58827026571307) (lf 58827026571307)) (node (lf 66526963769429) (lf 1062972119015325738) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293443) (lf 1099008062457217060) (lf 3293443) (lf 3293443)) (lf 7084333429808762830864))) (node (node (node (lf 1138699) (lf 819740897712701468) (lf 1138699) (lf 1138699)) (node (lf 16711622839) (lf 136352864632952) (lf 16711622839) (lf 16711622839)) (node (lf 7315726437) (lf 134154914824255) (lf 7315726437) (lf 7315726437)) (lf 3375457)) (node (node (lf 1761431) (lf 1008906378532012076) (lf 1761431) (lf 1761431)) (node (lf 1630279) (lf 122609640030216) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 972858889278226444) (lf 16040943823) (lf 16040943823)) (lf 89620667662364)) (node (node (lf 4362346525) (lf 1008901982364893230) (lf 4362346525) (lf 4362346525)) (node (lf 63227757764691) (lf 1004396186398179364) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315739) (lf 828743702276407316) (lf 16846315739) (lf 16846315739)) (lf 1117005970372755534)) (node (node (lf 3020201997) (lf 8265105215404137693238) (lf 3020201997) (lf 3020201997)) (node (lf 104576584825608357357895706) (lf 134155385323570) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277077) (lf 1098986072626987050) (lf 3277077) (lf 3277077)) (lf 819734302656217104)))) (node (node (node (node (lf 1106053) (lf 1080973871396290576) (lf 1106053) (lf 1106053)) (node (lf 1974465) (lf 1080973874617516096) (lf 1974465) (lf 1974465)) (node (lf 15101305051) (lf 1062957277017636932) (lf 15101305051) (lf 15101305051)) (node (lf 3506479) (lf 1098987173078155320) (lf 3506479) (lf 3506479))) (node (node (lf 9731956871) (lf 1008916278163537948) (lf 9731956871) (lf 9731956871)) (node (lf 8389091381) (lf 1117012562409111636) (lf 8389091381) (lf 8389091381)) (node (lf 16577781959) (lf 16374661128) (lf 16577781959) (lf 16577781959)) (lf 3482023)) (node (node (lf 6107389979) (lf 123158724870188) (lf 6107389979) (lf 6107389979)) (node (lf 14497161412) (lf 105015708942348) (lf 14497161412) (lf 14497161412)) (node (lf 16846315699) (lf 828755793682972684) (lf 16846315699) (lf 16846315699)) (lf 927848737299611694)) (node (node (lf 1466531) (lf 1008911876090232884) (lf 1466531) (lf 1466531)) (node (lf 51133264076821) (lf 1062954526426628132) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023663) (lf 7231889378995314442276) (lf 2023663) (lf 2023663)) (lf 1117024662070427760))) (node (node (node (lf 4630585349) (lf 8043744265628499492880) (lf 4630585349) (lf 4630585349)) (node (lf 3825639475) (lf 8855446067257749012544) (lf 3825639475) (lf 3825639475)) (node (lf 141302345474265) (lf 134155385487430) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162439) (lf 1098999268511547460) (lf 3162439) (lf 3162439))) (node (node (lf 5570453523) (lf 8265123215508996046876) (lf 5570453523) (lf 5570453523)) (node (lf 516151) (lf 9150666047623862812768) (lf 516151) (lf 516151)) (node (lf 15906726091) (lf 828755793682972680) (lf 15906726091) (lf 15906726091)) (lf 3408255)) (node (node (lf 121506572230805) (lf 1080981565829988396) (lf 121506572230805) (lf 121506572230805)) (node (lf 15906611403) (lf 129755190755340) (lf 15906611403) (lf 15906611403)) (node (lf 16712130791) (lf 1062957271447273484) (lf 16712130791) (lf 16712130791)) (lf 981891933633462330)) (node (node (lf 11745419399) (lf 113258019799092) (lf 11745419399) (lf 11745419399)) (node (lf 119311441649815) (lf 860285396771553322) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249018049) (lf 8707755005684329529380) (lf 17249018049) (lf 17249018049)) (lf 837748699420786704))) (node (node (node (lf 4765048839) (lf 109961632120860) (lf 4765048839) (lf 4765048839)) (node (lf 7010591510958326464662) (lf 981902379933450326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876163) (lf 122609640210514) (lf 1876163) (lf 1876163)) (node (lf 3391829) (lf 1098999269853724760) (lf 3391829) (lf 3391829))) (node (node (lf 10182981059645553156114) (lf 105557411659820) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1630403) (lf 105014769303560) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314358828) (lf 111057654333448) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 981891930814890000)) (node (node (lf 1826977) (lf 7084369475098456277038) (lf 1826977) (lf 1826977)) (node (lf 999912930287337614) (lf 972882532805312532) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 141303956283609) (lf 6789140490831622602772) (lf 141303956283609) (lf 141303956283609)) (lf 131954818703472)) (node (node (lf 102816082649227) (lf 131949717749812) (lf 102816082649227) (lf 102816082649227)) (node (lf 14564384969) (lf 882810542271004722) (lf 14564384969) (lf 14564384969)) (node (lf 3178761) (lf 7969822193439333613606) (lf 3178761) (lf 3178761)) (lf 864770297587728400))) (node (node (node (lf 5033517067) (lf 927827290380206108) (lf 5033517067) (lf 5033517067)) (node (lf 2039993) (lf 1080977167783460942) (lf 2039993) (lf 2039993)) (node (lf 7315693605) (lf 122610311299164) (lf 7315693605) (lf 7315693605)) (lf 3514795)) (node (node (lf 14429905047) (lf 864793387331960876) (lf 14429905047) (lf 14429905047)) (node (lf 127007486189767) (lf 122610311200776) (lf 127007486189767) (lf 127007486189767)) (node (lf 1974385) (lf 765702099425329164) (lf 1974385) (lf 1974385)) (lf 100060054863916)) (node (node (lf 6510092321) (lf 864791188308672564) (lf 6510092321) (lf 6510092321)) (node (lf 102158438002440724053245970) (lf 1004403882979688484) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846119099) (lf 1098986071150592020) (lf 16846119099) (lf 16846119099)) (lf 123156241842260)) (node (node (lf 1433647) (lf 9150666024534118629430) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675210) (lf 1004413779926663224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490079) (lf 8117540263416377835562) (lf 3490079) (lf 3490079)) (lf 837748701165731856)))) (node (node (node (node (lf 1597573) (lf 7896134284241535614992) (lf 1597573) (lf 1597573)) (node (lf 32439284441139) (lf 8265069192104676802624) (lf 32439284441139) (lf 32439284441139)) (node (lf 1826911) (lf 134153573490756) (lf 1826911) (lf 1826911)) (node (lf 3506487) (lf 8117540271112959230008) (lf 3506487) (lf 3506487))) (node (node (lf 11745222791) (lf 8265069172313467502620) (lf 11745222791) (lf 11745222791)) (node (lf 4362510381) (lf 131949717749844) (lf 4362510381) (lf 4362510381)) (node (lf 66528037642341) (lf 134150350864392) (lf 66528037642341) (lf 66528037642341)) (lf 3449251)) (node (node (lf 14698127515) (lf 113255335444524) (lf 14698127515) (lf 14698127515)) (node (lf 58829979607051) (lf 108864469516300) (lf 58829979607051) (lf 58829979607051)) (node (lf 136355885498596) (lf 93465468026892) (lf 136355885498596) (lf 136355885498596)) (lf 13423370292)) (node (node (lf 10773132750418740527108) (lf 113263120072756) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12544200349672429731860) (lf 1004400584578973734) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1958079) (lf 8707628904894762926116) (lf 1958079) (lf 1958079)) (lf 6862891436130552741904))) (node (node (node (lf 2483200005) (lf 963849493416689680) (lf 2483200005) (lf 2483200005)) (node (lf 3557187605) (lf 1116998269026631744) (lf 3557187605) (lf 3557187605)) (node (lf 1153045214564941984) (lf 1004421477716131914) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3342663) (lf 8707773038774536716358) (lf 3342663) (lf 3342663))) (node (node (lf 14161191059) (lf 1008892086760243228) (lf 14161191059) (lf 14161191059)) (node (lf 1564855) (lf 122606687084582) (lf 1564855) (lf 1564855)) (node (lf 16846250187) (lf 945853783786012680) (lf 16846250187) (lf 16846250187)) (lf 3539327)) (node (node (lf 990879889489084564) (lf 1080983764853276716) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15839346884) (lf 16375341068) (lf 15839346884) (lf 15839346884)) (node (lf 16577880247) (lf 134153706717196) (lf 16577880247) (lf 16577880247)) (lf 107214866972730)) (node (node (lf 8486322024707295297670) (lf 131948912214068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8191327264458147414166) (lf 891817740988891178) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1157561459784024256) (lf 1098989370759266340) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 79170474704912))) (node (node (node (lf 13355901063) (lf 981870486713892892) (lf 13355901063) (lf 13355901063)) (node (lf 9076653868811560468630) (lf 1008926176720978010) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892515) (lf 134154513014866) (lf 1892515) (lf 1892515)) (node (lf 3408215) (lf 134156257165416) (lf 3408215) (lf 3408215))) (node (node (lf 10537312403) (lf 123151745187884) (lf 10537312403) (lf 10537312403)) (node (lf 1459221260487139394) (lf 105015708942344) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1957999) (lf 134154914824200) (lf 1957999) (lf 1957999)) (lf 89620667007004)) (node (node (lf 1826971) (lf 837765193840148526) (lf 1826971) (lf 1826971)) (node (lf 7584096335) (lf 122605479460884) (lf 7584096335) (lf 7584096335)) (node (lf 1153058410315284664) (lf 7231871355800711905300) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 113262784577614)) (node (node (lf 1053944578863022218) (lf 8265006136212335362102) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16711885001) (lf 909832140035276850) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 1062940778773151782) (lf 3326217) (lf 3326217)) (lf 963849490866274320))) (node (node (node (lf 13624369291) (lf 1080949679992504348) (lf 13624369291) (lf 13624369291)) (node (lf 138001260109995) (lf 8855401038958056620110) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676901) (lf 129757338239080) (lf 15906676901) (lf 15906676901)) (lf 3342691)) (node (node (lf 12416458901) (lf 1080966172666970156) (lf 12416458901) (lf 12416458901)) (node (lf 127008023109831) (lf 129757338238984) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194349) (lf 909817289648668684) (lf 16175194349) (lf 16175194349)) (lf 107215269134380)) (node (node (lf 15100813469) (lf 1008906378532012084) (lf 15100813469) (lf 15100813469)) (node (lf 1089990970954113218) (lf 1004411579561197604) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1007735) (lf 1098993767732101140) (lf 1007735) (lf 1007735)) (lf 981902379597906006)) (node (node (lf 11745452199) (lf 864793391358541882) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956382669815962) (lf 134155385372728) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260709) (lf 134151827947562) (lf 3260709) (lf 3260709)) (lf 7600923328666862616592)))) (node (node (node (node (lf 1204363) (lf 9150512881256066826256) (lf 1204363) (lf 1204363)) (node (lf 63225878470707) (lf 1116998268757901376) (lf 63225878470707) (lf 63225878470707)) (node (lf 778319) (lf 1004421477447696454) (lf 778319) (lf 778319)) (node (lf 3522881) (lf 1098999267706241080) (lf 3522881) (lf 3522881))) (node (node (lf 1187857) (lf 1008892084881096732) (lf 1187857) (lf 1187857)) (node (lf 8389140525) (lf 981902374833176662) (lf 8389140525) (lf 8389140525)) (node (lf 1621361844068098150) (lf 891802890870751240) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3219847)) (node (node (lf 14698111115) (lf 113258019799084) (lf 14698111115) (lf 14698111115)) (node (lf 12175328519691862294538) (lf 115461539381260) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16645005540) (lf 134152364376076) (lf 16645005540) (lf 16645005540)) (lf 13087244340)) (node (node (lf 88255274414894044026257412) (lf 123158724870196) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 65426781003847) (lf 1004413778718703654) (lf 65426781003847) (lf 65426781003847)) (node (lf 8658067553) (lf 1098976176619536420) (lf 8658067553) (lf 8658067553)) (lf 702640712344371216))) (node (node (node (lf 13221666949) (lf 9150593946049359642640) (lf 13221666949) (lf 13221666949)) (node (lf 31339638464533) (lf 1117005970708299854) (lf 31339638464533) (lf 31339638464533)) (node (lf 876647) (lf 111057654505546) (lf 876647) (lf 876647)) (node (lf 3293515) (lf 1062958370959196230) (lf 3293515) (lf 3293515))) (node (node (lf 14161240211) (lf 95661001654316) (lf 14161240211) (lf 14161240211)) (node (lf 17248559289) (lf 14966128703) (lf 17248559289) (lf 17248559289)) (node (lf 1941613) (lf 882806686598234120) (lf 1941613) (lf 1941613)) (lf 79169333919760)) (node (node (lf 270359) (lf 123153624596524) (lf 270359) (lf 270359)) (node (lf 5302214727) (lf 1004393986301149204) (lf 5302214727) (lf 5302214727)) (node (lf 9150697582724241866934) (lf 990910671452045324) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 105564056027200)) (node (node (lf 1515685) (lf 117656066375732) (lf 1515685) (lf 1515685)) (node (lf 1777753) (lf 1004423674591936554) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 1098997067340775460) (lf 3219847) (lf 3219847)) (lf 1080943082922672144))) (node (node (node (lf 1188959098322862084) (lf 85770228826140) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 66524816023607) (lf 1117015866312949856) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990851) (lf 122610042863704) (lf 1990851) (lf 1990851)) (lf 3391835)) (node (node (lf 5838921751) (lf 837769590141796396) (lf 5838921751) (lf 5838921751)) (node (lf 11953940565910645915652) (lf 108864469516296) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194347) (lf 134156257165320) (lf 16175194347) (lf 16175194347)) (lf 878307490923020316)) (node (node (lf 1564815) (lf 900825490267832366) (lf 1564815) (lf 1564815)) (node (lf 184725470445646) (lf 134155385077780) (lf 184725470445646) (lf 184725470445646)) (node (lf 2056315) (lf 1098971777499217940) (lf 2056315) (lf 2056315)) (lf 1008919579315667022)) (node (node (lf 59926403964965) (lf 1117002670965456950) (lf 59926403964965) (lf 59926403964965)) (node (lf 67626072694859) (lf 105015306682418) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293453) (lf 828755796904312874) (lf 3293453) (lf 3293453)) (lf 1116971880478572560))) (node (node (node (lf 9887580933094851559428) (lf 7084387479601361141788) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1126004372998013082) (lf 1008919574550937678) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1099008066820014244) (lf 134156258107500) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342697)) (node (node (lf 101165808402580) (lf 105558753935404) (lf 101165808402580) (lf 101165808402580)) (node (lf 8486466154191170060422) (lf 105013292728332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7718199347) (lf 90166933094412) (lf 7718199347) (lf 7718199347)) (lf 119859854393388)) (node (node (lf 15101075617) (lf 102260219002932) (lf 15101075617) (lf 15101075617)) (node (lf 8929206034056095482002) (lf 1004418176631062564) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2105591) (lf 134150351552532) (lf 2105591) (lf 2105591)) (lf 1008926174237950042)) (node (node (lf 96218744414351) (lf 8265105217603160948794) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332555816989) (lf 909834883244310596) (lf 53332555816989) (lf 53332555816989)) (node (lf 3211559) (lf 1098986073163857970) (lf 3211559) (lf 3211559)) (lf 8265006115321614434320))))))
set_option maxRecDepth 524288 in
private def p22588 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4635286a28cbf1a9432f464f8d4a193a339c6ad0ce51976356865c8cab1ab432a46158d5a1852322c6910c8918f6348863c8bbb1a442ee46438d3e190a338c69d0ce116e634e85b88c931a74324457b8d6615ea357c6b70af51aae357857a8cef1ad42bd46758d6215ea339c6ab0af5111e33984468ce319c422345ef8cee111a2f6c675088d05162f781448b9717b40a2400d8b9600322e3c5c7001917062e0800c8b7b16f400645b98b7200321f2c41b07c90e8e20e83a2874f10741d343a5883a0e921d4c41d07510c6e164831a863f0b2418f431985920c621b8c2cb06e110b620c842c83f306340fc4f1f82de3c7a76fc4251dbd3c061698f009d5716a47554ed989523b6275ec5111d793a5e2378e969d03063c7404e7d856a39f2101c2b904050d56213835483a306340e841d5831a07520e9c18d03a50fbe21183ee86530b44194451f831e147a1a7c427069d0d36213834c86a7109c1a94251856e094212ac2b704a9095e15b825686ef0b4c1bb4281856a0a0213dc2b504f509e615a8278836f062c0db41d7831a075a112c18f044908a60c7822886ff0b4c1bf437985a60de217fc2cf05fd0ef621283bc877710941dd43b9884a0ee2127c2b7049d094e15b8252845b063c1164227831e089a115c18f045507660c681d886030b3c18042fd859e0bf217cc2cf05f10bee16782fa86fb0b4c1be43b5884a0ed21dbc425076d0b0e15982c2886b108421a4f2b89c639b21fbc42307ed0fce21183f287e3108c1f843f588460fd2219c421086510c62108430886f108421b4f23859e3c8a790c2691e413c3e1e78f0e89230b4c2484eed831a3bb2345c4250d1504f60c7813c9d130adc7444f2980720b72793c0ad1da5185e30b865b8cde196a792c0ab1da507e60fc807103a93c8e02c84930601024e04b809300490b7616282dc9e430adc29980e504a53c7e20c85a908590dee169837a9e1f039c7874f1d8b4610742b283650cba197c35686a50cce195c767813f074d1596087856506ca0f9278dc42508420f62270c4e109be118a78cc2b701ca093a78bc66b0d2b1a5c34a4f15883205a4204842c9e2707dc0e94f119afa38bc1c58e489da70b1401c80d11da60b721bdc51106f53c3e212853905e60eea786cd591baa0e2c6e94f0b96be31641c58c1886f703041bd4f09821a0d941f1427d856a09f2783c14702a203fa782c14f02ba03fa781ceff02e2054409b4f01816e0df2248c423084a0dda246c491091a166277fc17101fd3bf616980b706f53bee169837a9df31214026849d1def018477ac67d0bab19942ea4ef39a6e0cfc69d4e279c4e0cfc7144ef1811207ca13fc2b504fd3bbe08a81389ddb12ec03c81d68343062423d81a09dc73b8c7744eeb88d2127216cc2c505b13ba60c2806903993b9e41f807d11693b9623482dc9dc718142ec4ee18b0e15f42ad4edf81ce0ee276ec2b50a06141c1404e77859212a473b8ed885bf00d416f4edb828e05440804ed9830a01bc0e642df88da0b7a315c6650c553b5e0a38151020d17a633285e89dab11cc28b4ed38c5a17ae30c85ea9da333641c48cd29d9f0f1c2164ecd856616d40bf82c29d9716d421b4ec989b60ac404481f08d1b1a8c352868c9d8f0b1423682da9d8b01a474d4ec3859e109c2128300887316d421c46138d3a184a21cc42102fe10e2760c1791d7f024405341099b5211bc71a4105820a05240844ebd81820dfa75dc02f05b6017475cc5d10c493aae1558eaa9d6f00bc16d4eb5859e014c04d83008c171ab43054eb3829a057c0534eb182f63abe073810686a3109c04d83509d5b1874336c66f0cd93aae0b782bc9d5303940bd8263020d15b615a856d09be1662753c423056a15bc2cc413d8a220304114413b8276051c09e4ea588d60672751ce611d43017c74fc5f30ba31a7c2e8455d809a01822acc55d0afe1562741ce831c393a7634285f48b8717d42e185dd1d3700a474cc0a301013a5e0c0803303d6067a74ac4a509913a4e25381e509913a4631386858d221a12747c4f309353a360bc81069d0711ec6d084791c1600ec162846505b611ec6d084731c363a0c23c8e0b007611942e4c62b0b923a2e2fc8e609d1314f407782528c7318e434e86229d0f189c2e186851d0b13cc2644e8383d6349a0cdc035030a0774238819a9d03143c2b7822a8d1714f407783b88bef17dc2f3c68b0bcd133e21084388997133c21e84ca9cff03dc07881629cfb15b413d4e79887e126a058c0b30162058a1a8c4eb06a139a60c78e68800f001c0018e788c07109c1a845cd8b9a180a31ac6650c6918be34e86388b7716ec31746058d3a1812325c6310c7517162e2864a9cf7001c000867b890a0ba22dfc5bf0cf518c62df86309cf3129418e42e5859a0b9273bc31d0c7e18222ffc69f0bfd39d605a80da8c7f172431f45fd8d3a17f2303c6910c0d39ce0c481a09ce302dc06d40ed81d203b40124e6f81c603840124e6d88460c841a8451f816a08a228cc51f089a1462735c82b104e0f144114e69816a141c1144e678292054409c4e6582e203940834e638296054c09c4e618302066a72fc18b08aa088c0db4e5b9cb608bc11d8d9e9cbb16142be811504f9396e6d182351bf93966028805502c5320672c8c81005200b46704c819cb232440198c809cb300ac01880371905) (q (ReplayFast.packedGroup 6 0x74c7fb81d0a05340a4235846916e140a660484711711408e0178ac897a700dc7da4b6d809a3ed25b4d02316d22dc45e78231182e2f945f44b6997a62e4c5e9902316d208bc5f28b6c97a708d45e94be584de14625e9d0231ffa2f945e98bdf205600ec8148e60a0572eac0ed8baea05317cc2df8fc7204f150428c50259ef60672769c38b1da5408e15a82b70572089c11284552043006c0db4c2d856a0adc60b8fdd179d2f4e15a82b717a63f74616501f80d2020280ec5fb1cc1406e80682daa033198c02f835b0935405e0168485009a0ae4159862d0c4a175c2df805f0936027c2778214a02b0134801501383362cba808c2b50572403e25d807903b1403631685d700c1402e7b5849aa013129c338500789520c72802c02d00562cea7b6c46b1eda1882801ce9f00c1400674f8e609fff171c2fc4ffd856e0ae47fdc49300b206da7fcc037047e17da7fbc453003206da7fac4c90d1217ec0cc4ff38be217e42fa862f0bbe1a1418e808106b613227f8c06b1fdf17e42ef80849fdb028c02f4feb80d63a6a7f4c06b01093f9e28285149fcb00dc0684fe3856a0adc060851104593f860cb8fd301013f7e30886ae9f97056c0a680fe97570ad415c8f6496c32eac7e58b6102b605340df80fe9fbb141c1134fdb850e260a5d5cbab1f962d847ecc03d03413f5e03480849fab09cc2538ee89fa717742fa4fd18bf218ac16d46178c2e091a7e7c86b10d20a2443d45f781a217dc3104fcb9f9609bc28c8baa9f9b121402682ea9f9706440e04fc98bee06727e3c4851dd53f1627d8fc385720acc10a4fc189fe02bc1b74fbf8a0a3c02406c2ad0ac619ca403cfbf100e28ec1ad880c900f0d741ab88069f7f203c51e835914b90b5e01d85c905ad3ef60b7816d0fed142e287850a9f77052c3014fb982a20fda7dbc0e702013ed60308e9f03393ece025802f00c23ae416c408f824215bc1f9408d811a023c012467b82fe19ea123c52b01be091a7d8c40508062a5251fca6306ae28fa673ce570a863892095c12b025a339a7d7cfaf12720ffc42f4faf87fa102c42b4f9b81de0ef27c5c5270a8d04460888132817702fc05d81629ebf0ad408a816299ab02642718f8a955f045413f4a7194e20d644154a81835a080a3efc7df19a929f606f852b1ebe186a421c1d509ce3e6a40fc81f155e210c1ac8a80903f207c1ae835b14f9207e41f8357103d3eb6275809b06a53eae25881d48fd7096c3f54fa98a0e146a7d3c0fb03813e9602581aa9f47161c74082529f4302d41124f9f81ce0eea7cec2d305a20fc27c0c1c51d913afe2838ed49d770c842be858113a30fd44e6c1530c05272602584871d7526b60738e769347054c1fa49938102236e2f0862c90f316fc312417382e627423efc0a31a7d05ce46d89cd10f205cc3ef4879939a3afc43c835d139205dc21b89d10b6a264a0b9c9ad10f205cc75f8357134627247bac3d30865236e46d829f1ee93afe43c8413139227447c08ebf139a084c4c94f819f0227444c9c993053e236a7c0c879082627243ef835d1f013e6e25d860290f321e44e84f518b623c7243cc8791ea20a844c94f9985e20d3a7cbc3d308713e5607281029f27112c22c851a9f23157c13f4f8f88ee39ca7c6c6590cd53e2e17883529f1305c47774f8785da0c120e1c1c304fd3e162c484fa9f0709ac1614f81841e27327bfc65f0cd13df61b283e09ef73d5416e4f7981ce0ef27bbc111022600927bac20f13253dce2f086889ee314d42cc450b8a1616627b7c03d1ce53db624e8f6b8b7e17ca7b4c03501093d9e2dc85f1033d3d9625881d29ec711e41724f618b623cfa7a2c0d91e893d7e32c83a89ebb0f2c7574f5b8bc217ba79cc1171e713d660be84368d0716fc3414f57833a3d562fd862c9ea7056407f4f51841a083c3ef89cd06ba272421c83d313453d3e2b783f69e9b14ac06f83a89e9703941294f4986220ce27a3c44d04513d1606b80249e87052c0ac81009e83039412a44e589ca13ea79fc177082610da79ec11707e93cee24982fe9d83054c05343e78ac20f9a4d6cec113593ce619083f49d7f05e475f4f3783d63a5c74e84cc9e6b0c841a84f3386423cc6090856f07e93cbe17683530b1e0eea796c0c502013afe1ab8ebf13593c760be83d3099d3c4e08685611e130d941f24ef189ba07ca2e2c5c50c513b962b083e49d9f05640834ecb86760cdc19084149d8b01c403c86029d77171c2f64eb789c60d4a752c4e309f539de17683ba8d6f167c205842c8d6b003c00d80da8d67149c78e46b1858a3aea356c02d1d451a9620d8f088d47168c76745658836159234fc02f1dc91a760378e768d2f062c789468f85623bc233dc4211d9519be1628eb68ccb07947624663858e19ea310c1811d49065e0c08196857b0aac15e41f1856207c20e6c18503990bae16382ea848f0abc12341ab830606aa0d4c183035107ce15881f2863b0b2418e41f5856207d20cec181033906660c08198833f06040cf4221830e088216dc2c505b50b5e16282d686df0b2c1b742e9858e0ba21f1c41b07c50f9e20d83e687c3106c1f0461f8c42187a308c6210c21051633781448ca719bc32946198cde198a006c619001917ee30c85fa8bc318642f045d78c32175a2e3c6650b8d177e33285de8c1b1a3c30646518d2e194232cc6970cb1) (ReplayFast.packedGroup 6 0x423440590810b2a160c27d8421084e10942118b2d15e6028c0148831105e20dc1fe8c6f06620cbc20a83091882048c791806b00fe2e9c2ed804b2123174402e508f884a109c53483591045202e2108427084a202c5288359147142361089080a1170e2c844cc7b210f41e4627508580ba01fc841c5dd0ba542060b08425029e109c840908314ee0d640538832a1070584212814f084e0d5c1ae80a7102d42060b08421084a053c2138a7515420d6c0538830a0ff012c3585001a002019283ec62d0bae1572838d071165941ee2128423016d41e62828490816f02dc1bc507785a63af2838d07108d20b6c31685d720e941ce8398b18a0eb10942138ac30aba018458c804b20e73c8c5835071807600e45828b0120df11dc7b7506d914a41ae1fe889ca0d315bc090827e9e77016479d50678832101c3518f170a8d41962d5855aa0c721e424d4ec1828e3b025dec06b177941862228370a0bf39847f9c06b094a3fca82ec45903ad3a2e2ef8e8aa0b7163c27d505983ee3eaa82bc46b1cc141562338b611ed63982829c06b0101414607e80f502c5413e08b83f6a09b12947425049890e012c0d44fa580d63e9280bc485009a0ba27d2c4a506392c5e2428b169dd3129c0f28ee88bff121c7d245bd8bfe16f27e8c0e7076d3e6e29e8f9a9f930c3c17c4f7b8076067a644c033005a32224bfc0af046a08844bf819e9eaf2c3411a84710076405c7e8819e961f11c401d819c92ff184c2f8486788e200ec7ab45ef9f92034a10fc0af043d0b5e23882d6848b3dec0cf421f89fe0dc20ecc4730a39049658181c7029a05545898b0d15fe04cc01d8471046a405c0cf85f10bf217ec2f480ab058a170c4338243048a2c3c820812504e607645844125856a0acc4be897f072204920ecc5c303060ad415c82b3043e0a1c4a481a7034a17bc2dc84a300ce0762820c0ab019540ee15a82b3119a233c1438848a02f076c0f48b0917562cba266c4a70999404e14488ce8d37154c28c412584de032c0b981251fd9187e30f869a9ffb03ec1874fed8b4a151c7f1c69b0c3e0af2751c5a5057939ee31685eb0199219e15a82b7056625b44b7828710cd071e0e38b03056a0adc11282270026315e2268e72838f064481481c7184631e2613c4a7099117162e2836e98470ad415b8fdc96bb0adc15a8fa0838f0ad415b8fa1038d255e0258060838f0ad415b81c71fba2d720e4c1a30381071e589803b058a170c2438fe303060ad415b82b9044a089c00f84fd08b2141c0ec8bc918ae0e2c7bd8e6105ba188c33881c70392255a5e2c1eb1cc12ef61ee831e97730ae41598eb304292da674e84c8962f0134611464b8992407434445c396d22ee4824864b0b8611ac73085f30b7e2c5c5b0c4851d1d2c5e5dc864b2092170c2358b611cc217e42ef85d51ffa2b7c58b8e9b0146002402f4b6996d22ee4824864b0b8611ac5b08ffd165e309c5de8af4976f17e42ea8fec96d32da41988bb92092192c2e1846b16c20ae41598eb320562edc10a84ef1cc217e42f985df0b7e2f1432585c308d62d847fe8b79162d2f1680f8fd7014604b45764bb79772412432585c308d62d847fe8b09176e2b3c5dec04d01463a8a5dccb690c962d847fe858d0b2e057c2c2814d02aa40ac73d901303ba07ac5db8bc506620cb421b83f5177a0d4c7598bb91037028c19f881910360ff4410501396c240ac2e1864b1ffa2c5c584903b03be2cbc1968b1b067e01bc8204bf980be3bd424d4b6997f22da473dcac116c240ac32581dd159d2da63258bf916c240ac80985c308d62da473d5013962607745d94bf9a092192c2e1846b16c23ff48098e610bf217543158e7b0aba2fe2809d0490c96170c2358e612092192c2e1846b0bf218ac16d8ada96d318b42fd8b612056412432585c308d606447fe90170c422edc5b481df20254126325802d00662b02822c30d05c9308e19f82e88b872bc459585c318ea411421e8c22a08b2cac82685c318ea192c578802d03222d848229049178212a461e832d16d230240cf8f551cf541363258b6103ba40ac5e04c2396c23ff4611804d0c96064421d9029065a30f419f806b207e0ba2822c5c318ea2cac3258af1005a39845b08ffd184617c42fc862f0c5639ec604832d187a0cfc035831c9cf7192c01682da8b872cac3258af103d639ec61e806b0b86192c0f5846f005a398273dc64b165607ac2378af1005a40445e08e6100d2170a5bac5df1d35192e5ba9045159200a45814007867e001c3258e7aa097412c01780291625412e56d803515813f162cb85851f892dd65b081b916e92de6242849a96eb2de45818b8f17122d847fe8b7520922d94823c1e5094e411a824d02b16c1411e233848509e6126c34184c896f32d845bc904520562d92822c1b916c12de65b081b916f1410e2ec862f063940ee560804d162d2de681d8b611ffa2e245ba8b7116060cb40348b79067e12a418e863b0c62198c0268ac8a08312a4331903f8c960c7281ec00f05c918267ea86090bbe3f5a81dcb61207606e45c4503b88d22d847fe82db0c4a16fc31685d70c4616ec0dc8b75159240660268485203140e601b9005158940de2828efaa06b3f440ce50238076408a819c50508c540c622c81d8a05f01a40358bb320222ff2816c6350bd94036017900ca0570ad415b82b91fef))) (q (ReplayFast.packedGroup 6 0x405c56344998592017444e85950b0610942118427067e0cc45ad84fb08ce12942798fa5147a1d8453d8a770c7618fc17085bf0bda126427e83690a82124428a8d7686db2d2c1b5805d1692206c5468b4706da0cc45ad4af3860604021b6c427084a3c8c59f8ac7009600a41cf8b4d030601ac164889d08ce12941b686791d1d0db62dc836d0ce12a3e051907e9037206c5a38a8d80ba2b1c01a8469084e10945a48f23167e012c80d481b958e01742ca81610b06053c2118331014e2d6c27d80a309e620ea1b5c36b10362d7a44ec425084e121c2428b3f1e462d2240dc36b02c210840a78423084e2bcc19a907b188e22745478a8d0606029c5ab8c1d10362b9a5abc36b15e60cd4623889d151e2a345f08b56951b160c2c88a8d1e352f860b0814f060630bc0538afd05b30cfc05182d896af0dac5798c4707ba22745f08a8fa0f6160c2c884230aaa31ac62c83dd07022a3a44ecaf306d60cd4623907b113a1084212842318d631641c08b56913b150483d8161084210940a78423084e0f6418180a718b22bf461783dd113930362128427090e12145f9cb9b1e462fea5f0c5830b222a342118a8e974f10942138ba31e46307a5abc3dd15160f145434b53884a109c5d68f23185d2bce1b58c72951b03ec2ab4489974a3c8c610436b951a0dac19a4443896213521b5d07916a62d5c5798c5d189a0dac2218161084210940a78423014e2bbc051883906ca20c2221cc5d02c20574212814f07820f1c0538aef014620d4137810686d701ac1648425084e12241b5844318410dae0b08425029e108c2138f23174a029c57781830096423c01480a300be20942e7836b0b7112260b08421029e029c2448aee95e741e40b08421029e2e9c625842b15e6029c2448ae695e701ac0b08425029e109c5f0833f183a3c8c5d080a715ce012c01480a300be2bcc2e984030bba01fa5f0c4210846109c53c840114fd2e9e1ee8b8d07022e9c0518aea974f05840a780a715e52e361ee81610842053c211842714d62a2c1ac80a710492d5e0b08421029e30cc61b8c3b070210ac053848915c92d4e23c803f05ca2cb61eb851895e710842118839157f101c41e4a8da0f205840a7815708462d4c5a58135169a0f745468abf158e029c05187a0957f2d2c5a99079169a0f74210842300fa2afc548ca8b08162a4255fc1610842053c2118409014e20e2546c3dd0842108c4918857081224d240cc0331cc1205e2358033033d087e1ee821e901702d411546759fb22df22f3c4711ef5172e2a286950ce91526210842514a20d5c52944898146209a221c39d067e29a21d0c04f09120ba21cfc42508460de4248801b08aa3b0a189c63d1f490b662128423084e205c1b2881880db19642e5405d8bce12fc2ca858309f60e7c03683132112202c1b58af30bce0174606846d05b2310425282c9084a109c017866f0c4618bc18e833f184a3c8c5d38183009616e2189c39f0bce0174606846d05b23104210842700120c4c5368a6f06ba1ac4579439f8bce0174606846d05b23104252880b21162d5c83d8c4f06ca2bcc017866f0c4618b431785d7063e002403040a186b2029c414406d884e108c5358421151616542c184fb1519017663d90870bce12fc16c8c410592202c55f85950b06108420b842718de317c5798b8d16ae3c14056802b04b2154c78d830309f630941d0839f067e013459686410c76175c318805d05d2027c05280a10886207c006854900da1a542e54b2d98de317c5c68f050aa63c6c16c8c410606309419f85e71f4a2cb25c6c47915e6179c01f80fb05ca2fcc1eb83031f5230945f08b8d08de00b41188b6c98df202c0ae8425029e109c1df839d184a3c8c5d38af30202012c637802d171b3f645c64c6f8bce01842e885f31fb22e342378e6103d62cb22f3c5e716592a361ab8a8c8bcf31dc16c8c7b0bce0cd42f38c6f08e60b646208161029e108c2139079189e0f743048b57007e0b947e4838118be0c0c57980a7184a2276051833f103118260a7815708460314094813507ba0e2444e45e7a10242845ab880b05aa179c28c81d908aa14142838c4f17c21824119855317e5179e8508b570062108421184152116048c2f380d4a143202c0b0814f066241ec627851903b21154283860917c203ec1eb8bf315e6029c11780a30fa142061988c0c9f9331041ee84210846109c5458a6b08560cfc62f830318492f0e0208e7285b3109421182d9189e109c5e18329003e0de25e1c2d9189e116424842d985b22cb2304c425084e317c7e4908085bf108421188a515220ffc54a42d985be2d5c16c8fd918f50b6684f8bc305be2d5c16c858b02ae2e3413f8c7703d6428401984210846105409180d70c1231ec3148be0a14331dc0a7815718de04e42b9812d10bd427e2118427213b01e425d8328a12b02d4314c50704550b662118427095e0cb41978329181a31bc03c8035070e2f0c16c862d0bf618a48378b8d08e23982314c1dd20de2e3216fc0ad00620b7c63b832d065e3034637838b025203342f3c5e70c520b6216fd09505be30340628161029e055c579832b18de04d405383892137028c3cf42df806202b4165838b1cf60b7a84cc0c5212f05740a78100a12b10842118123025210546375093884a108c83b508d8a0e1472840c39d184920be27d90809017) (q (ReplayFast.packedGroup 6 0x11e2428487174e2f8407d889d157a30340178ab7090610ec220841720f230041c580ad05ba188c31686490bd6175c1b78371019a0434032806102ca0124023806d07512af60688485090e2af45cc8b5308f22f5411f8bc311b52f56242848717952af6620848118ae0344242848716a6154c23c851b0a0e2f5411c8c4f11b503462428487090203445d38abd181a315c5ce81bd17c1315e212842706060be2627c1bb17392af62428487189e2af41c58bb5976a2d4a55ecc4f090a121c21d8425084e2af47918f25172e424c7938c00957b313c01c843b17c2121424382dd0c5a17ec5ce819d0376236a55bc425084e2af47918ab6989f121424380d1174e2f84620c0fb0b1530be58088da81a312142438b53090a121c0688bb5a0f23002068cbb5183e2f84242848709022b8461788db160206ec056802b173a034402285d10bc930be243848515c211e460f83bf08761204016819d0bf217a42ea8061008a002c7f2858b007e4112612c5950b0613ea5dacc0d183e10ec6128b01176a236a612c43b1e4d307e242848716a61214243907918020e145e54c1d97aa3c8c5cb4c01884a109c5d08f2318392fb60628f0497c33c142438485018a2f2e0038bc6808b3b0c022806095c310942138ae11e462b325ccc425084e2fb47918b98978f10942139072976f00b48014bb5807640925a6cb011473001c58248db884a109c46d46639602001c5828663000e2d345944663800e198c51c4b8d847608d45e646638b1641ec239800700ba00fc19682e5163a2c845c6830315862c64016804d067e198c83a85d70c6d2e36592838117192d9e016804b1f692d6e01d9034947341c458a45498b2a160c2128427147213ec2a44b5786060b92417c5950b0620ba5a6d07106622c525a5c18508ce4022580c58b000e2c025a0c0b51e8e3dba580cf6f08ca11f40dc8b15160e2b0c53bc04b147b4034337468784520a0231fc359108d162e58080078846109c003858b0d0e12bc1968329002228f453b863f20de2b2a48fc359123d18fe051863e95b3078409680848c7f109c196805d084a18fc8378b7305b6188c31686250b76175c2df901900be2ddc0258f2316c528f67c78b3c8d0f1a1c5af805d147a1a1c2ca81610b06053c83c8b4d09f62b1c05384f31067028c4194687947a162c0038ad900ba427c5b384a703ca119c74286870bbe19945654aeb880a102c5454ad9947a2b64003487990f23baa56ccb4700ba3f6460c909f1796129c0f280351543119c74382da947b162c5a58b5a8b17001c02e8a3d0b16427c550803315ee2f845db90568d13012c356458b800e28f42c5805d094e427c550846b1d0a00cc23586888b17001c84f8a3d154201742ca858b0b06055c5e38ad904fe13ec279885b11ee0a5414684cb1d3a3a5a344c6890bf62f1256cc03308d6108c21381231cc217e42fa85df0d0a0214033832909463a12568c215037a080a550c1eb03ba2f1a51ec03300ba11ac003909f0846109c257832d0652019c51e81dd16822ed416d862d0bc22a84091807f01462b42550c423084e12bc1948a8d803e004406d4a3d806601742358a3d0c5a0b6c5464a3d806628f402e4a8d8846001c21384af0652019c196803300ba11ac7458c0d006611ac0408a8d20163982546c421084e0d6c1ae891890671094211883287430cfc1d0436b8842108c2fc85df06d520ee2338e8e86db17cc2df8e8e86d720ec042400786da0dac5ab80069077048c20a4007800e2a3483d805d0b2a05842c18425029e108c27d80a70d022a8461984f3014620ce414883b06ca20ca550c06b08ce41347b98e9a8d03119c210842515ca2b9c03584a509e6413434086870c5e177c7d2831f20a60d6454983651541001e0148ae5006600a401a8a8d15962b74013805d0b2a05842c18421029e1644213847d037e0b9427d8ad9014e001c570830315d6156c2a1881e951b2a340148af6951b2bdc5f08c4500d60b2402e8a8d0c4618b42f085fb20ae2e4401e8c1f015202d42dc818717c52a3657b8c4500ba2f8403582c902ba164454685fd18022e4401e81bf03722fd412a8ba9030617fc2dc824301522f8c62b822898032f8403582c9030211ac2dc8e61015217e42ef8c1f007e0b6c6094a8d8be230045f0803d037e06e45fa8ba90306309405480b50b8e2f8c3008a8c984b176460fc0db02460212600d05717212f862128427009a012c6148f2317512d5e1b5836d03da079c5a5cb91007a068463f4b49809640325a3c03f102d2cfe2df8b60902f11f4739436b86da0dac8378816951b090c2ff481783ce07845b38b950962162c0ab84730ec2135413e820903a519d6243849a8c7f11ac40b436b86d60db4198805d0c7e29dc33a881788d2205a53bc03500522b7233ac36b06da18fc53b862d20de178433a8b9494f712c40eb46758842108c20a8123010a01ac33a4a778c7e0cc416d881796e63f6460c463f8c7e0cc402e8421084611ac0198415024629dc31682db18022f440358235010a3f4c40b4a77806628f6235901c8b93172416d48db890e121440dcb631e462dda31fc7610c7e41bc5ca463f8ec20cc431f47618a0e076231fc05d08d600cc73085f90c560b6c60c45ed82de16a415e8ead1e3d126646d82da86db0dac02e8b4b06da12645a38469006a0b6c31185bb067e) (ReplayFast.packedGroup 6 0xc5460986630142066c18a8c1308e60da45b9846b20f2300c02480ad162a0dc4223823f04722fac5e884818aa63ea2223c0370bdd0dc62108423024604a420a8c06862b066c0508315000e2c5218ac19b06d202845b9846b008a2d8433f85fb001a00dc18b81bd17d5028602285950b06108421380a1009a111c024802b062a12fc23384fb16c213cc33e8a6f152617541ac805e862b111c050836900920314022800d02c2053c0ab80a709020cfc1b8832b026a0cb4599831518e10dc65be8371037a2fba240c0470842109c80b8a6d102a16ec051835d0cf22c14235849a888f001c3318b33000e02841b48467008a2d8433c867f0b7617ec80b833f160a2c740168e61213e077c58540a1814211060038ac2814341e4573804908822bdc61284f301411106198832d15862bbc3048ae481430584210814f084e29bc0508a9286d306e400641bba0da227a0cdc19b06d211a42238b01009200e405681bb05ba18b42f584411585111e0cd8369008a111c2348049007202b416e862d0bd617ec18b8b05088308f42204447800e198c5828b33007607a482a41bb805e01142348446833711a402381bb00761204588800700920b7431686250bf616fc5e2819b09362fd45d884ef090711cc2214481837600ec234855301f6162c02482dd0c5a17ec0ce823909022b0c5e28ad51d7e2bda240c1bb007611a402280fb0b16111e02484468377011423481bb160a2c0402480391586111e83e82dc837706ec1b74441824e034a1b7cbed000d06ee0228469000e00c402482dd0c5a175c0dd855d159506ee0dd800c86d341e41b48b2086d719543494369800e00c4022846900920b7431685d7006215745734317847e067216cc4731daa116426a425794de2a4c1ac882880db2cfc312400d85b22e8c006858b16023e9a006c045009200345cd846900da0b7431685d70aba2b32063c3dd20c22ef2006c2571742031c02480450846109c566802b062e2e7c19f800d14d6119c1ee8ba906622e9218bcacd018a05840a7815706562e9409a8b07014e0c56094909a801b01341638047084a108c213833f0eaa29a4535901706d218dc318800d062e111a12bc049018a0b64022815d084a1644211842705a60d8c75e825709220de47828459003e09641948b9f067e29a44f0852b01be185c1d342d982ba053c1df8f2d000e2c1a063c425084602b40558ba120ee2e5a036c03900762c045b14049808a012403680c705b208fc18a907907220e2c625869b17e10c5601b846b15ba409c77c42d9818e01b401b846b0092011416c8b6d15b90b6683c803708d60e2c5b68ae6818f01b401b8049018a011402384250846109c78582d31d7a0de42488be70152007c27e845904720ca46238afd08d60604163804d033a17c42dd85b90ce20c5480b406d80da0dac5ca406d818e41e45bf806d1741031e024838b16e62e6c036c1bb17d9012616a80c5008a05840a7842700920b641958c8100da41e41988c25014e2bf40638b0516fa0dbc5c8406d818a320419585950b0601b45658ac3066213ec57b81eb0d0101b60628c8106560b540b0814f018e2c145be806d16fd031e02683f9058e011c0c0846b0aba3be42e785d70ba215042dd867f0be6405c175849b033a0f0c29385a1047e031c2a385b90d32194c1ca83670ce20c5428c8c4685b3120416c838916fe2b9c235802d009a01842e785d70b7619fc80b8b61067e314c1968c3285b32e1c23584410bae19fc5b082d889030b342128423084e3af483c83790922007c22c8329172a2bf45f38c4708d600b411c833f033a405c31a85f8809301141b58049097e309483c8161029e06e45668ba109e6029c4198b0688832bbc1cfc02b0ab90dfe27d836f81460cfc279881c86d703145d681bb1e0901260b0814f20f2012416c832b06622ccc57b8c5300da311216cc161029e2bbc6268c71065a2ca461d806d814e0b62024d079018a05840a78157084e0fe41c48ae718a60cb40538b21026a30cc19f80a302521e72022c045173a01240dc836a808b01241b58b0115c20e7c60082cb16a611ec1b78045001e0104761806d08aa1a7c31285bf0882146a022c04906d62c045a9847b06de0e7c60082cb15c200ac1bf806d0d3e18b431285d70b7e110428d84550089110602385411dd50dfe062815d029e2bcc172436f873e30041b7838b174e01b40208b5686d71094213881a809301245e5406d884a109c5f9404995c200b42358425084e03445d3804900da30041c5838916a60dac7918b9b060611e41b6d03d05f50dae5fd8c2106560cc45e38c1b185207ac5e2806b06d501b683c8b52809301241b6837e809302b4055806d18021444024437f95c200b42fb436d81a22e9c11f823916a62e6402485070aa63b540de8ba906da2b84016846b178a2f1a1b6c46b008e0db21b8c46b047e3fe40058bd286df0e145da40d1818a03360a7815d077e0402036c425084602a4056837f1801011e243848515c2034424284870902011c024806d173a3b0c0078bd504722d4c0d088da80db121c2428047009201b45cc80d10376236c11c8bca80db03441188233185d011e02383bf02ba053c083804717aa121c2429093180202b460f80d10902090446d802b178e049c06681bb0bca2e742e88044808f1214243804716a5012621284271839)))) (q (q (ReplayFast.packedGroup 6 0x3ffc0cb4c45859e363a359c3fb0d652fbe2388dba94bf12fc6224a558b462fba525c02d0c41236e23788da81df14f40774a439486292c52f83c114a9363e24584629897168c2164a518066312a525ca43078e2942521ca4714960f145214d119a2207ac0f28d8e9a2334440ef8cf29d5b1dec3c183650ee531766e18c5d1a8d3a860f681e303d233ba74dce9b1b3207846814e9b83ce076c68d4b5b88e22d6a747cced03c2360a725ce4b071635fa637cc6f1aa53a36235804d18a53a1e0379006870b0e141c78e489d0b079c0ed8d04990b076c6424c9983c23262726c0ad1da5179e2f38f55088d37f62358e569b7711b42348dc2991311ac23784711c610ece1d983f698f738341c58e1498ef325c665838b19a531be1c58db894a30f0c5284c6b88d61a2262fcf7907b131760ee8df498a700b4750819c989f39bc0834a538cde00bc52945119c6a39441c18e4c818314440604c4b80d207747f04c4588da0422620c3cf1d5d30ce1df830e985f03fc08280e707b130962cb859506f302ec1bc4c2188e241fa60fc46b15c1279e29389e68b9311c42e44c1d831606240e04ae183ba2b8260dc1dd1b75281e29383a2917b244414e8890860f0b3c166830691071584086840507c90a1e14382890542220a143c8bd050e281a606c3cb099d300e0a8815900f639ba504c3591411149640282a70f9d148e29185251eb53006146828f11152fbe2d28bee8c3f187c7c549f3932a09744ed49ad8ac227ca3f5c6910ae91f2e1e789ac818303041be46158f96185440147cb8fd6098412f87ca8fd71fac0b94bfb8fa20a6c4094bf597ea0a6c150879497eb1e9c14c87e08fd3149c3f44bf385e2016a5b0c5890b1e2d825f8c08b03e92fbe2cd8a3297db02441a74beb805a3a840cb4be189160be25eac2371bf922161418299053622124efc26113bd279e29489e692eb149c4ba4bd388da1ac25e5c00f002202725e3c4b503a92f16184830f079e0c025dec07502c52ed61e78f9e97630b4c0478784975b03941328e8c89db115422c84ec947f09ec51f827c975312ac26a4ba7883a1a942b0865f0d552e960168ea11039092627482489747216c150894297430a9c4264b9f835e016a123c2470d252e7613785810b1e0f5c2ad4b9b85a60b3c1da4b99822e0df25cbc0c9072d03a61dd80e907692db603881d496c73bec1fb4b6187ee05441de4b57822e10441fa4b5381be0e9a3dac35d06ae1ed21cec39d1b8926ae4d58ca8967f167c203842c81d303a41be4b2187ea0fbc08d8efa963b3c8c18448ed90960a844764083809a020c5bc4b0b805a4002583c5731c3d03be077825495e700b40198c8c8b9300ec2e44ae180663a2c80f4ad980663a2c00149ab992e08e465e47dd93561f741ac89c68c2b1f8c12e87ce848f18541234acd82420a02529ceb900c928be52981b6943328641ac8a2e957b14a42fb43af80ae0ebc17f4ab78b9e017a475c59b0a8d021e04388eb04b6241a551c02b1939021e12e826111c1020e77a805e8007021c001808292370d6448d4a6f8c56189247cca6f05360a0c47c4a6f91de0a3c4844a6b817208a2534d06305b5294e00c81d4947f01d40ea497f88de3fd21b8c4ff12fd071e0e3837093c301a456c45f78b3617da359c3c50d65066e238819a91b700cc5e24317806e0c5a44ec47309a922562348f28906700d416e482f88ce2d82414c1e31fa90ffe1ff8fb08d4b100c78946a388061a9231ac4190d45111e238863481d703ac223481d805a415a40dc03b19111d560c890388db705f47ae469f88223ce2340c2c50d3d19c60628b008c6b00ec16d46318c6218d439a82870dcd18d614482a10db518c6394873f052a1b72312c4690cdd185e23883930335182605880da8bef0f1c83345ef822e0fca2f2c1770865174611f8ca88b8b015c17d454989660ca2248c05302c5111e0d982548353121c0d4439d9c1208e46bf43719eae2c4a1b4c50b045501b61e2806c862b106420e8aa28493139c2314245881e0c8475d8437028e052c1fa85890c05066e01d8244814305d4161406d8b463e2a006c045029e055c050800d20f201b45928c4b000e0314024819b026a001c62e81290b2a160c21084270c12227c44a8c37065a13ec1ab88a0833716542c1842706560cc461b824918c901b60069079008a16542c1842700da066c5908c4d000e0cac19880491866314c124c4fb067e13cc537419b808a0e740cd80c50cc620ba0cdc04501420e7417384250b1601241868a4280db01140368381073a1084212842b151101b683c80a116424264003400d81420c540038b25001a0c542c5907b01420114331819b05ce0c2c5808045058e09245b58b7f00da0e7427f80af07061712124c46900760b6c311862d0c4a19242eb85bf1f8e09242ae8ae715aa0e747e0424987861522036cacb16fe0e0c34f400d808a0b9c050819b062a2c042c5866320f600347348249061616442c1855b08d20da45c18c65007601b476343698b2a160c210842709f60da42a18a3f14bd0da62ca858309f610945f88bf5073a13cc5294315818a028484b419b833641e4601419b833601140508c05073a01242128a43008a0b9c182419b814230140228b010b162dcc83d8c03073a11ac602804505ce10842128add061600b45288a43078e3be2050c19b0142) (q (ReplayFast.packedGroup 6 0x106c18a80cf0f96296a18cc41b083a106454d85ad15390c5607485810c8e106c20c8aa90a9e3d1c52b415f81d2191c283831502be16d418c83cb08361074193431981d2057c2da83150c8e141c20d841d06320c9e54f8a23083610741508289114e39744fe431981d2191c282857f1dbd057e20c8315083603a42bf85810c8e141420e8a9b02be0bb452b43158c8e141407485810afa0c8417bc34d068e180a0afd00706a503a6323841901d20bdc18a815f0a0a0c641a290088633191c0af8505062a0bdc074831901ce18e218cc507082e106430f863b056e170c55c89e304861a6c55d415f862a0bdc074841907d60c640af876f064e09241909000864f0ecc1f5415f862a0bdc07486470832057c23c8f87148d057e18a83eb06320bdc074841708321dbc0af431985a60b441678b6082bf092422b850d1ffe118c193860302be0c642cc43eb85ee03a4545434585da291a18ac2f701d22a2217bc2f701d2106c20e8245150d0bde1e584cf0292052c79780e90836091452240e985ee091417b80e91e3a106c20e8a4e85ef0bdc2a080e90c8e0c541a2435f8a0614142f74345883a106420d8a9b06422734282851508f20cd218ac0e9083a1064552841b15360bdc2a0864706be3b54282834511520c847a78314868b140c20d8419083a0d121afc0e9083a106420d8a9b0c8e0d7c23c83bd86420cda1d8c1211e9e0dec1d8435f85ee150432380e9083a1064552841b15361454282832108223d3c4548315852a27fa17bc2f7083a03a420c831511520d7c4dd43b582420ec62b7827c869709b41a5435f854e2a921a5c17b05850c5617b80e9083a106418a8aa513760a6c512826d01410d1634f8a9a85ef0914074841b083a3f8a074c4190836191c07482f7068a295c176814b079e0ed47df8fb6868b03a40a58c0c8633161c1d8834685ef03a40af84170c8e0d1430f815908320c84122834d059e0bb417b834907a214c42cc83b90ad60fac18c833308e61d2c23143498a32191a1a2c0e902b2163c1a583bb07a2163c074815906960ef4323850506923b5428a8479066d03a6323851907a203a218cc47905ca005423140e98c8e0d7c3bf858f01d2141476f40e98b1e2e6c273864701d20bb41a2831908f20b9400a8c448633138c323841b0c8a092423d84730c860c647e48a588eff0d7c20d841906a60bb48068a568c8b106c20c900d0efd190e6088c6307220e0c5ac8f0118a10d7e1af8e6c8c77187c282850102b60ee21afc35f07670c8418d435f8c8e39dc282858f1736139c27483b308c50c6e323847908f60c6c18c8bff06be302a18cc63b063230fc5bd84f30c8918ee31786230c76190c7e0844717150c6e323847308f211946218c1106362cc273bc58f1f720ed21d9c5891cee054419083b3069d39de2c784191cee09143a54f398b0215fc79c445788aa115c17b850ca03b16041a6501b85da1f2c2c7834ca033046c012450d84920d341a9832702b214342314fb98b120d147dc83b8868f054c1a383f6876b0edc1da81590b1e0d4a809c2ef09d20d4a806c17d099d40261a6834f0b1e401e0ac83bca007161c2be855693470d341a78589134527361f783f10b1227327f9cff31d2d3d3e0908f4e9517106c20c8a8a9513107420c8a88a0030d3430183ab05ee054c7ff83f696c32d841a64fff8ace15ac2314ff989c6180a7fac09106a53f9601f82e49fc7033c54e46398b1e0d141de435f89e60d7a218c5ad08610c6e01a831b0c720b6a7f0c4f70b310d7e20f841906320d7c321863a9fbf138c7eac5ab09f515562d585310aa93f4e2fc85d500013f262798c0a9f83107c20c8fc0966f0f2421c431b883e106c18d4afb80363bea323cafb1f92191c2eb8b3700010c6620f841b094a0c627e4c41f08322cdc1b04fc78bae191a18dc06b06353f06279835e966f028c59b4645883e10643224fb5803606cc112419b870e066a7d8c02900bd205e02088169d8b138c7628faa9f4b0d741ad89a89f3f01647cf443382fa10ca72cce59036d3e7e24982fc8a1b14e41dd45098a1a14242cc4f7b8a6a166428683bc8c8b111c1af86450c4d187e28185010b310af60b585a50c3e0af27aec47b0a393d6e2b084010ae93bc60458ef09eaf14bc29684629eab09a47a04f478a623ce61768e7702b20d4a794c3c905da0c3260ec215013613ac60e4f278b4609847f1806c86eb0bb47d640658a620eea031c37507ed0006032800100c53c9624785989e373b6c09a4f1388ea0b9223ec47d05c910d62d683d508693be606c80d70572024c0b181131e893bb60c582029d8326843e885c586b6265a0bbc41302ee10dc2c085e51d823d8422d85c5027530761a88eed040517161e983cb057205dc21080d701e6036407d8c1d01263d7c0b18113004a06bc5cf82030b8a3bb41a84eeb84ca3992760c41302ee3bac76081389dd7104c7b08ed38cf60852761c41f056213747ef81f29d7f039407f4ebd8e860d6c363445b85a20b3422d844f09aa0cca75cceb90699392e7258e328bcb104c2f24ebb9d76234447d829b12293aee75d8985053e269275dc297054a284a5f0c44908a613522e2cbe11e760be42e282fb08a6014c7af81d704053ae617f80530c0536ee466901311b9035625684d4801b003402e40cf82fa0f542d684ce800b035400280ce9b1f) (ReplayFast.packedGroup 6 0x8c2238bad0d8d111e04f8ea90429008e22f8023059e08a43a48e010aba175c31684468e9308d438b474188be113c28e473d88be113c28e8cd68e7700bc01d8ca28e73113c00b8e728def083c36246df859e0b445f646c58e821bdc39e86df0e7620a439c835904221b1237bc6df0e761bdc16782d106ae1d2237bc35d0d89197e209865e8dbf1bdc0bb86de8def0aa437b43b781ce0eda434c40b02d2167c1e086a51efe10b2414c2cf05a21a323a4cbed0e711c8e1038722876f0b3c16983cb076d1cae16882d30e563d3c3a4477f8e4a3e6c3bc46c18d823e6c366476f9b8208e47024723840a1c8a3a5cc8519051c8e10486c50d3e1ce41ad873c8e430b3416783d306151bce16782d30ddf039c1e783b6886b05f421a46ed88221a6a34fc4eb059e0b4404d83548d37045c7ce468d89c60d32337c35d0ee5197e7b0845a8caf1c8c7cd876a8c9f08240ea4555879a1552134c2691f29191e0b88f5e8c8b0a840cd4643833622147ed437186e2354c11b8d9e8c77098c78c4639879610e203bc077065116e616782f3206616e230bc4ab095a1662309c29d0f4d17fe3df891b12750df6282837c8ab7163c2c0855a8bdf32245f78da708ce36922e3c3b31a85170601a82da8b7b3f642ac45b98a620ee22d7c03905b515ae01a856588d2121c534453381ce14c41e883b889eb15d434684f4897721e4312444582f63afa20bc493037a3a240db407980f212ec0ea43e988f214721b8c241046a35821a5c3d70209041e0be80e504ca041a162c5331ea909ce2d7834a8443112c22c851c830705340aa8183169e04cc11081271645088611082b5056621a44358285207508866348183169e08dc6118bd883373f3c4428c0110fd060e0c181250336205c5c0419b856a0adc7d08bd903060494634819b18b60cc41958c61164630d423780330589066e1fc82b5056e3e845ec8235029a05540cd8139207507364c18995050a23720cdc1e903b615ac6304183830615945ec4183830631845d58bbb04e6066c5a78b23056a05340aa8133082d066e0c18c6120de31a45c0856517b200ec238818318c22c8c0cd856b046a079c0cf85f10c2618140348273039a0dc476c8445189230d4110850507d202a41be419b98b62e042b28bd9046a31a401d84710b1a05540f3819f0336185c2fc8c49169e177c7df89e107ea40445dd456b97562eea2b2cc2318d1060e15a82b718d2060c7ee8bd88307060c5dd8b23063e2e0441482350c0a17c474b431f82b605340df81068307159415c82b5201e30d4634846d03062c8c1628fd917010b1603581ed094a08d474b8f370be217e431785df063e02141ed82951f7e0dc4624418385720ad48078c35169e02ac16285c303062c8c0f6806b024e02142ec85b900962ba22b2c02f15d114362128f7089cf142c1164399885a0e643278668899f112422a851c891307440388bbc848711bc121447d98f635aa0e3c1c71605115e68081db1a31107e23684691cad0fae2348dc487670e0c69e4243806607ac7f9421d831a3bb210cc3d3020907166888de51b4e07746974125838a2dc409283b3162640bc0198243168a30b42e182b70472086410e88ca848707145b88b13006640bc1d981250b86060c15a82b71f422f3c10c821d0dde232c10d8c0915b6012c2de85fe843b060c10e8217034a1bb46c74219856e0ae445f8217118104960e28219024a090c5a28b71056a233411c8c2c84330fac0e28b710b86060c15a82b705720ecc46186f3034a2c4c81780331f4223345e782190b7217c48148e60848707145b881eb04850fae15b82b511be0ece0e28b7103d2090e0ed8c0f17562eca0e2c5c31812121c1f58bcf037e2fa41218adb009606ac30083b303060adc589904b205e115c20f85c705921bbc5fe81c520222eca20fc3eb083e2f3a22bcb13205e412c2e18c09090e0fac5e781bf17d2090c56d804b035618040c182b5056e1c842e3841f81562d147ec8c16882f08dc0938868876706fc2e182b705720acc5f483b307d62f3c121894f050a23021f5cc23182d0ece5f485c302b60ad40a682b7057225341218bcf16ba03fa1b9c031024e02121afc46f16d2236a165c2cb170e0d2633881bf1e0906160c280690b710d1e020847c85972bbc1658c72868b028c5704327932619ba165c2cb084a109c025804d09110b2e59483271876427c5df80690692301c23c9079189a0b2c1a380af06bd0c9e59482c900d60d1c193834486bf42345ee434780660d1c0c085c10bba3a621a4c5c9068f0d1c63881eb16510d1e6399079189a0b2c0c08b29006607745df909f0962227461d84ef00ba0034003806b08d6011c24d83270cf216e40258aee868b001c5944327815a02ac5ee909318990c56200856482bf197c32b40e981d2191c067851881d3107c20c80e902be107453a8349079a14c420d8a79062a3b7c1b98327061e00fc06d43278692107420c841f01d229d4073815f079a0c5444b8101135205ec14c8a168637047c80c431581d2107c20d841914f2104418a431982e2040218ac419083e03a4323841b14f20c541af851c862b191c2398479067603a420f841b083229e420880e9083e106453f80e9083e106444b82a91231057e074841f083228ea074c0e906420c6c0af851d0c8d03a60748541069103a607483190afe))) (q (ReplayFast.packedGroup 6 0x1bd20c4c20d04d6083c0c482070e3906261358461031e06242288e5b04e6145a103cecd0d7a0d7438c4015842e0054103832907b60d6410486d287b708741048762802b005410b82090f0e081c19443b7878e2cfa194c015042e08741db83290da10ede00a8217043a0d741ad875c86530d5c364428185121bc2010c6f50e7e0a4c3944015831e00542be818d0316085c2c0820302a60a042da86310826398a00ac2171e3a05f410e820908a2008422e8015086e103c172832908a2117437c421d813613ac10e42178dd6085c38682970e0d085e0c7818b042e18ec38442178e0e0edc3858217031e062422e818d0dd6083c1ed8d9f1b1a22746ce81e519e10f6e375818f08ba06341ee83db113a376c0ee8d1e87bb1bac0c7818d03be07ac68643db831e06346ec81dd1a390ede0c7818d04f209ec0a3857d1f050e0608a864504fe143c3a843438a96153c2cc4341890e11ac24e4305936a0d743ea42dd807202b473d82dc85a70e341c08e2a85a3100c20684091555008e7d183ee802f1b941688017060a008c1ea874d04221c5c3a742d18dca005c36380cf0e990b3e2cf842c859b098415e428d8a520974475415f86ca043e1d381411dc9005e00b8775021e1dc4337875706b20d5c36587730e921bea087c0170e421d1200bc10f002e057c1db87210685057e3bb815f021e0b34167828d0829005e3bb815f002e117c2278515021e0b3c16882d31c760cfc1a084151e9e1cc4396882917da0f6a1a0c6d50682166c167845f089e14541698e3b002e0cfc62a83051c8e057c08782d1076e0f4c39587430dc21d1c1a6852709ae2e9a1a0c2cf08be113c28a82d31c76005c19f877702be043c16887370ea63d3c20a82cf05a21d943b442138b023c720afc77702be0b3c22f844f0a2a0b4c1098e3b0246005c69e806b006a334c051804d2109084e2088413002e117c22785150daa084c20c836507cd084e20983f9059a0b3c168833f18560cdc25f83410f0a1e041ac83570d9e1e0c10986c5053e1bfa1a0c34107be0d9438f80e9060a0b3c169859b1eb61aa4350866d0ce614a420e835906ae3c7c36086c504261cf47cd872682bf057c1ee841108be113c28a82cd05a638ac0af83dd05a20b3c713841906ca104c1f3c3e71052106a1f3c3e708371d64379874287cf0b3c16882d30dbe402436683e70ef1106616782d105a61d6c20986df105240243c086cf07cf0d7475643dd82be005c22f844f0a2a0b3416782d105a61a6c7178e271c560f743ad882908b5057e00b845f089e14540af83e708320b341698e2f1c560f74371840d1761106622f844f0a2a043c16687370e5e100471743e788be113c28a810f059a0b3c16882d31e9e268c713872c82bf117c2278515059a0b4c715845f089e145408782cd059e0b441698e2702be10547a7872d0e621b7c41483db8d860d74399415f860a0b3422f844f0a2a38b408783b707b60d940af43db860a0b3471683d30e8d005e22f844f0a2a0b341688e2908be113c28a82d11a760b3c71c801719a2028c02686b108e239cc6db43438e8e0d94395428d87b60c24395415f87a61caa09fc52904be151a087c10f0cbe04fa087c10f027f0a3437482930db1043e3bb83f90822043c36a86e9059e0b4c09f815f0a423de20afc3f902be10642cd8563055a0b3416886730d421dec2ba415f85121c8c16782d105a6057c80484d90e761c3a0afc2890ded04fe374828f0e35043e09f86e90daa0c1408783430ef210743c087250e06057c18a43438dd21bb4087c41b0daa1ba42cd8563055a0c14087413f8daa1ba42cd8563055a0c1416782d31f36106c1a1810f8cae1dc43b6876b021e19bc3ab813f0cee137438882890e4504fe336865b0c3210b41f3813f067e0ea2337c6df105219bc3654343859e0b4c7cd841b0daa1ba42cd856308be113c28a82ad05a21bf43bc841d0f020c541b286191c8238ec33b83430d3e1d7c41487888dfb1ba416782d31f361bb637682930df91bb637486d50d660a4c37f46e9851a1ba437681770f191bb636a87750dda1d9c3c246ed851a1bb437447678d661c7e3be86f30ea50a3614a828d0e3d195e36a82cf05a6195a38ace851d1d1c0e1b28b528caf149c29486568dcb0b34167830889b3136426e87148dab1b943c587030f1e0d7436a83570dbe1d9a3bdc4bf066d1c0e372878b10521d9c3bd87910e061d2614f87488ef70d6436a46e58eee1b943c882a90e051dde16682d106691b1e363835906ba1d0c414874e8ea315f4114826301411d2610986c4883b0b3c16985270a521dfa20dc41d08361dda360c2cf05a61b023a0c27904f6051c2be82c28cd31fac3344717859e0b441ab8bed0e851c4e0b8813302a2040a183c26f06950c1618383bf059a0b3c38983050e991c4e38b83c10e811a7e26c84db0ebe1a7c3894307877e0c1c38b87450786033c3a84717877e1c5c3a44765a03a3c723a4c3bf060e1d1a372c4130dc91d063a283bf060d1cf63bd82130d991cee26d87648e7311c44194717859e0b4c7e846f989aa0cda2e3c5c71a59191608a827883030604019806b1ecd190e32286428c9700b4237864a888f2d24312402380460b343a08e2c80471ce401187411b7d008e18386f90046083c38b82970d89008e183874f00461a7c1038ebc80470c1c39c873b0e7a) (q (ReplayFast.packedGroup 6 0x1b0e12e89d6810f021c46588cf0d03097c0b9466f8f621eb412f87c08c6318c43d94663802e0fba323cfef032d18c6318890a8c7716341fa463186b2243a30fc0331d1617660199052830b407c0c285d88c2f058c11445838b06185c69a81dd1bd1185e0ef81eb1a25178e50487f4818f005c1fa40ad815a04a401880c70bc6034a304c1e90b33079c6a04595823a00922c8cd7b0472380a2c1ccf51b5e07946c8456d9342265c1ab899e8aa70f1c2038e4e811b0234053454b82963d4a285c2b701ca033208fc01f023e3a041fb450980aa014406644e79afa35dc1c38d6e84cf3fec1338e88892301d4066448d82ea0454099448984de0412220c47303b208842808503084e13520ccc46f0331001e0038490886f001c21b4427800e152a1a1c0070685109600386168843001c323441b800e41421bfc00709110de600384e686df001c1bc436d800e3dea1b4c00706d10d26003841a863b001c2844313800e187a165c0071cb10686003860882c7001c2854161800e3d7a05dc00701750576003848c82af001c2b6414f800e39fa058c007016103460038598819b001c0b1405d86a2210a023c00709220bf2022c43f063900361d0833f062618ca003c007001a09641b78ac2800f011c0038b5b01a20114023800702ae0b2c198832b088101160228047801a09640ae814f01fe0d24363400d8692055c165859502c2160c0a78427001a011c5658b0503422dcc066832b00ba2ddc5be85531722029c1bf41a18692011c00681a100ba03ec59e82d50841011e0038b5b001a1094023855301a32c54051805d08d60db2023c007008e2c5459980cd00ba2c645258f6b105d011e00380471826033402e80d11851011e0038e970be616fc02e804710751096003815705962b0c2128add06562b942a9824315ed154e0ab8331059510962a98ac3000e109443387388aa700340d080fb158d10961c58afd20f22b9a210c00716e611a47268b7f20f22e521b6c349000e2b745b9863118a50036006836d180a0d245c1815705962c94210832b186d108600381570596090c1988c6486db0d245c1800716b500361b68afd08420d2456580070a820174006804706823db433f803b0bf62b741a48acb000e055c165833115863a5c57b436d86da108600381730aa6001c21084250b170f1c1e189ba8aa7001c2108425097726d41e289b08883311c59c824318fd0db62a0800702ba053c02e804706da3cb45a6436d805a3db20d0c15d029e19bc06280fe81a3028c7464045800e0174006804514950336212842718ae0c0c224836c809307ac2e440459d3e1642003c1a1000e2b2c1208440800f033402280490482001c2c580fb1649012602e863b0c62068425d804500922dac5bf8b4d170600ac2a98fa908f201845b985d7071618b434040cd819a03445a640cd80ba18ec06680c50cc618c4022804904ca39a425081e917c518ee0d0863b172919c61c182d68c7709043644591805a255a25dc36320f241ec31d41a1837e011602281a117ed108e00f81d6834301140248bcd02ba164400681a304aa39a4361804500922f34283859102ba00340d182550452004c0d04049846e08d45a640458d8a01745808423001a012440b8c19112a18b42eb804515f9108e3628b01046619c4212842309762f9c83b88171e1630647d98afc89771b14580823300ba068c12c85190a821b2c023881717a212ec56a46cb88f616440ae82550a0e08a40098e728d8b1b1411d8b948d8b003436282590d851b1612c859102ba068c12a86c5018a1b260038b388d8f031451c46c584b239a45c6822f16d501160158061073e0112063c62f0c92031a361c6c3048208ec5a146c396de08f459e463b8846109431d907718b1145e28b8a6c8d4f227c44d83c511450b7e44f88a106ba1e7a0abc1570d861a9c16f46c38842108c16886c307f6100445b46c388461084360c2d11162101c45746bd87f6100420188b68d4f055c21084230d4e41ac44f46a78842108c575469b8d3626d234fc35914291a6e4d383590fa919be0038b108cbf24ac1fe89228caf101c1fd89388c872afc412415782ae0fe40a781388c7b0d6c53640458096011231dcb5f17ce08e45ca463180960134022454f878e3c520afc6a90c321a9c32c815e8a5714ac5a9454b89f23f82290c4d109a60f7228bc35906b62a4a270c13d1e9d13660f28dc689432edc40e449f8b6a3cfa248c0570921023e090856f011e0dec13e449d885a04d2245c57d1f09118e0b88f070265118604c802488bf40b4174445b89ba2fc2227c58f0b02155a222c23b033110ee250843b093d10de2458f24802f005c7ff431b802e0c6a216c0171eed107600b8f568837005c77c4419802e313a20bc0171805092600b8248811b005c04643eb802e3d121f3c01709c10f7e00b8e6e81db005c0764025802e00921eec01708c505f60be8f7487b7077c0f58d04865333b40f28d82862f372c0ee8d08850b0aec321428180b2105a04bc097173d041e1e98106840f11c41f5411b84c61112049c46b062d018e08d8062802b005c0f780150125062604c8bf28123024430140218502081c0c4818f031a0a7c15480210c8a1b72140c2070312063c0c6873f050a0a7439a86450dcd081e0c487050dea063c0c68207054209e408a86d6842f18f474342078502) (ReplayFast.packedGroup 6 0x82410784ef1022084419b856b00f21c343d887c305421e4a361c6c302e6263c12f8976907f1f6c3ff8261107d21fe2d1854490f705cc4c4825f12e50db6073836c90f301c436e4867920624f412f88e690932fec3fa482d93d2096c51346c38d86096c13089ea8c27184c337405b87be016a29dc53b1e81209620485ec8dc71b8c412449180e21242412c17312e2097c4c2419989963a740cc479f812a0faa202c79f104a1014416484386f611f22f3cd030bce34c241ac19b0e8d20ce1898f5c90632c1c71248299482204c1ac8a608cd30d6450d459f8b3e19a416747e590b21e4c1ac88508f3305b4167474d894e1f92292cbf50a4a1e6214cc2990e9920464088d288bc7178c506482183be192a40ace9105b515ae40a8811014632fc2b58caa9023321c690802f1022341a40accc5014634a2408c4871a521b2c69047ef841201e23f5cef709351f962378b69033d1f760518d2a8fa70c741bb458b9cd6162c41883c3107d1eb665e823119511e96253864a8b170f1c1e08834897705cc2c584ba8f2302e4114477f8efe38723c7c17b0b660b0a3c6c4a706bd12ee25d81728f0b24f43c287c08c03412453786008f1713ac04d82028f133f9419b40d181a210dc29f44d99a0613646cc478788d211b4710478586b224723c1c4b303b107ee0fd8bc68f0308443e8477f847636fa3aec0b904551c86124834c8c130b44203872085330a6450982a7110d16660f38d46896711643ae429985360a64449442f8b3207b43044077866e0cec03b842f09651df66378da88d3f1fe434f8a1c89cf139c3be884106b629fa3bec35706ba208222bcea108ad1dee6d482351bfd0a1614289888ef31b4c49588ff0542214a1ddc4f909a60eea3bbc2ef06460f723bac35911f91bee0a886fa8ee70d44791474f86360fda2d6c11700ed139e4228ab106b22a0a05cc0b90e9d0e4e788839309cd165e2d68518817b02f405c8597044d12de2768312896712cc25b4771936a17b44c4476d894e1b1a3b5c7dd1f4a1f4c1ab87da8ed30aa414e89948ecb1d943db476780761d9a37cc2b70df1049e69f81271af108b613a903104591c9601a87248ecf00cc01b8ce48ecb24941ae89268a27163c2c4851304911d8e80783368ebf0e1c723463d84ae1d7c1ae863c8ebf1fe42f688268ebb113426a475b91321e941ac88b28e7309241a9470b924a1edc1ac89168df7052409946b7881a2e5a166c3c30599057e200815e85bb0e2c16e45b982963b3a1a4c17106911696385873883ff07fc37d413f8b4a04fa2b3c1690d6d153e2d1854e8a430084290409781c6025a031c56700c505760d1815c80cb16e403244f58b3a13d2193c02f064d0606164818086bf07ac1af475982de3c9a3abc1711e351d4e1208d6a8e7b1cf448047458a0e1d123a8ca550b3e28da129c2530316093a1c9c389072638aa371c6e304b6277a3a7c0bd01991a1e8298f731d29007e00f811d0d0d1c163828a608cc70c74331474d90da261415089a48e93244c47d825f11c5143628680d08e771ce439d474791f236ea39cc739174224223a2c50501851d0e486890f078e244a39fc85d0542251239ec855054224ca39cc29b0532217a39bc7370e7224f41e1892c8e731ce41e089308e6f24a439b89248e77233c46e82a1109105762e1815c8e730f1c39bc3c512411cd620089348e670bcc17a85508c77055431d473199fa07846c946c183ce076c68a46bd8d7a1b02056c38901591cbe6d081e71a4d1cb6385886b053e21ea395c01316c509ee13f81190c2e09ea394c56f16c5022e0458ec28e4f3b147d5801906011c9601c8ce08e4737bc60d8d3e8b2f0ad406645858b0a165c27d472187f622c202bc05701ce0c0238fc46b07c90c5e18b8d888e3b15fc82d471b83be07ac68b471988d600b4041445788ae07840f38d968c13182467d4717895201bc19f903f074116662cc8dbc8e2333fc0f28d948e1b07b40f08de083371c340cd470f88a60752386c29d05520a444fb470b852e0a8c152888a84a714ec12945398a763d2a28dc03f1e2511c62388a5f1b8d0eee189851a82af055c29c415b8b26056c1dd4709884a135222ec56f1599114622e845109a91c1e19286028e0b27e4147899e8e07007c04e46ffa04208a237dd02b02961bea37ecb2106ed1bee5b6845305951be629d80d087270e4c27346f7895a14e62b483dc8a1b143429c83dc8d871b0c51845918b2236fa37ac40114551bce41687d5051e1fba378c3fb080e28b2321c64307f60ff441646ed82f60682375c2b9086e3ad2374c81506ae209a373cce71ca102ee05d8efa8a7714ec29b83dc8aa3005c18d83f4896f12dc068454d8a9a154406846e589620f72371c9d304ba2842370c07101391b7e0b881328dbb03cc07c80cc8db311dc22146d1860e0f5c2de46138c261b42126c1a30b86058c126842507b91b3636c86cd110d1b6614f829d11251b561eb853e8da71b4c14f829d1149184e14f86128da7288415488888da31e641548804860b0c144db46cf8f360aa440946cd8552284a365c46914d1107623490630b810f96025848717f10e96832855908e610721d1c42d0199050633586670cb219741d183a50aee05041f24635878218d47c68a068d931b24680846719fd1b26235846f1a8d1b1e771901e8d8b1f94408825f0fe9))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc0d880ed0aa2044a088cba9069a008410a844302f6105c07f84b301aa3bf41f78111022717fc12b856f05a2191a088c6bd022102ee0dd86090a19010e1e783d30042010c102826b17c212cc05d8335095e01e426a8477112a0704072811b03662c742648efd064204cc74d876902260e1c70f4133860a1d9415182de82273ebc16888588177010c135817b09660b0c2c0857d0afe08141e98021065e02ec0898415079e12cc44a84771ede39cc783872a822712cc2c083d30042118c06c80d70a3e41bc3ce81119cb61daa05dc26b079e0f4c08d8f411e963bf405a8b1d05ee1e7406c841480870f3c1e98215057202ec19a811101f603f413281bf037a010c1038113060a1dac3af832101360dba089c2b900420dc409e839304ae13ac04d80b90f39044605d8335095e008410a811102e2399c0768139035e06242d641118db212cc088820320de152a088c8af0e7503b67818e67069102ee1e783d301760c2423b8215040616dc06a86ea81770f3c10a832f06a22c741e980ed022203ec07e8265040e0c2415c8be10966105475a8227076a02ec1b8875f050904461e78215065e1dca076c215065e0d441fc82b9077e05c40b184110266164c08884630966044c08a836f04b2228c53d80ec8dd305b41cc45178e7a26d212bc2570a2e1ba2424c1c11ff60c323dac4eb0f3b0bc4383475b9092113477e473b8ea6147c72d46f78dee2aba178c2f111091cc620589248bff17fc3da87bd06b62462360c33506060d32323c6c10e6101ee0a8815900f518f62b7840d09cd15be3ad856f06ba1d6c3ce856e8a2f0d7428b45e78066191a076ce9b0c7a179c07680a318ed080e10182148e5b10b409c46d98e761b6439648c1837a1e2c10a428b852e0a2c15289f68ed323643d5835d11ad1b663b4873a840711dc0dc86d91752080a45fc0b50a3e143c11248b186a208523b9c773038113a627482148ebf1df43af8c76915f0704453c1ad042908061008b6c914b099475f48a386e21d4c13282289143202c28f80e50841227e6d185c91c191d4e3a9823b047a354a3a9c7531b4515ae2bf856a905b0f04416489d82da1f3a1c3c23b070d226e0db81c0913300f40d0489586123fec0e046638172089231dc0a317d513a675a8f23040512b617784e906990ade22a863b0cc5092e25682b51cfa09ec15b824b0849222e301834f09d20bfa3f5c7eb13411dbe3b78d7c911309243014849816e045c4244839880e0e6239fc643107114d629a8ede840f1cfc1038da8910f2e140948b3a910b11841a94801856a08923ffc31b07ed1c1e01284610e0d0d5e1ab880089c314a44ba436186d63d32000c0011f8e0d82113c4e1044d0d5e1ab87fe80b7016c012487590ea1e541ae88769073209c4208401107121ee0518a528e071ad40d0870301b51dce3b983088df312c40c684931ff61bdc37c48499dfa02dc22a80c68b27054c0a5813282033b7c2c9810086af0d5c1ae87f690670d6c50b4461812a118240ac05106a512562c084948f3b0d5c3ce48118a523fb23f5c7d106ba267a098c131025e03323cfc2411add03b67868e4b18ee31ac3be407b80f603b23bdc0a315911d7e5b38f0c871b0e342de450f8a1e2aba3a4c22706e11cfe103846b1c650e1e6e083871b510e0e18e8efc85a70b4c1c1473d93720ff44d942d385a61d7c71646f587f6101c4e2438d8b0a0e343bd410181ce0ee42bf81008707393c71783831c911b4e1ae8aac87e3045c1f846cd8dea28ca286c8b7080222ba080c5870b1e1432070c51f0452038408046bd82763bbc4054387870e36e2309c37709da1f4a2decdc1046a38122c2ce03046a36fa2b7c75b0f460d6c44b456b8b0e163c2c9850c817b02f41144567949220241ae8a468a5f0d7454b452d9f46413a264cbc5064a0fac77f4423902a1322143cfd90381001e14384f7000e16ac143852d08450a1e00382870a5e113c0e08fd908c50a1e003828707aa0f5c10882730a5e138c36686308a5f3f54003452d838220cc7ec8fca8847155c1bcc52d0a5e148213bc4b904ee108c1bc4287850e07021fbc01707ed0a1e2de810483370a1c43d826104b62792003c19b000e0cea1ddce251c1a388c6e88cc908ce29da003c00703370eec83781c080ef27cc51b400783360704107807702e2008438e85851e820eec0978f6f0dc61124184830f000e1b741f5809517890eee2318076850f21ec4ea825d143d066e0e0820f00ee084427785850ad605c40108463025e3dbc424844918820c24187800706021e7c36e416381ae036409780150db9034602584870fd501de107802100ee134c268853b0e7e0344366874881a301dc108802109a6134429d820f0e7e07040688f51061e0c241df83cf05ce184c143807d0e59034614c84d309f213dc7a8830f06120efc1e782e7050e066c15a83bb0d7a058c1bd8f6f0ade0342143c28710ce1cf4484884d11c2159c7c68f4c8d7b066c36983b5082a1af46a2456f83361b4c2b7841507251cfe10884ef0ad61492386c5431a9101de03b833a850f1cfc12f88ec80ef1c341438f510b62103c752848b0e3a1614806833700ee42747a0820f10221d22143c20f066e1c747a0848b0e1a084420a832107da082403c827f1022219c337828711de242414a884c850f0a1c12f835911c9204613f819a8e1b) (q (ReplayFast.packedGroup 6 0x7dc0e042c5858a045436f442183820d1c00342c587ae045415a802101ae036436e801508c23e242088421058913261a381c0858b0f5c08a82b50dba008407d8171155e191445f82c50a120fac039900309da1d8419b442181e605c484e842109221322303c08d0f6d18160f481e71a1117f601981dd203d05061e0836507f6050478f419f88de0774019823b010a17d40cf45ad9e763eb42d6442b8856291a2a6c2811e7511ce23980d51752153416c45db81463082266d0910bb512d668f84b5099a079c6cf44b5997a12d42668d9f1c123f4c40e44b5896a347a266ccbd102e13346ff45e1811a08522e6c0a30cca420c7d845c7814615422abc1bf0c2d13360dc8dcd088e382225ac0a31979108e2368422810b01a430385dd0d0a3ba404282950999126e233849b0d063a4a1a0c4a7094a37b20d5c4870c6e16ec2e685fb0cf206ac0ce825d06810ee601c803519d50ece5ea8d6a8753141c4504379869a180c1818f42866b3c041dc428583fa0702109c0331fe220620d4c3b30b8d049e695870d1a85025609d8127002d02460868f08802f005c42c809510a6005c42c808d0f26213c7cb884d02d60242052c853002e21640468793014a024404ac85b1ea2213a048c01710b2033c42e808d0f260d6c42788511f2e3ca442688550a4e0f0c7f6825f020e212a00bc08d0f2610a400b835d10b5005e1088859012a213c3f28017012103762ab837909f50256427808d01ba025442d8f510fc90376271885b012b084c0d4885881232164048809501ba216c0d4c35d011a1e4a04ac32b065a02541818ff50f260d7442d8ea50b66105a04ac853011a1e4c1ae885b1faa21741e387de8123216436b80910c060d343c9814b012a0b9c0b6835d109e216c17680dd10aa0b8c18188530782217c167866b0cb23d34425826508310376108884f0fca0c3c4298471109e0f5c42e83cf10aa149c42c85a310a60efc27182110f2605b436b8c4b0cd6199c32c865d10be17dc12c84b50c061a3425681530296056417380ff0c6a0ea4062836301ba0e6419a83370a3206a414244b586220c8442b85611ef9005e1fc84e30dae12d4190833513a212b41708016896b215c1fd8852893300d424c8f6883af1d9c392418d831a0f7c0eb446581b2035c0c68025085a21e2210c0f301b2035c0b8818d03ae00640388349096906a616a8465147a10842258643006a0b6c311862d0c4e18142fe85e10bf61a1435e8e610d0211dc66f81a90c7a13347eb82951dd106a666e860900ea07540f781a903ee32b235ec46503ce1a0423b81ed19bd10860928a3d15f1075e0eb81d5002a1082340cda9147a32a2321cc8f147a34c231ecde7147a32ca30bc1b9000d18260fc86dc8b5b3fec40a81b68b2b24443d9856986ba243a061c15301850ece1d98d3089731d2c0f38c98825712e40ea41278256049a2a8c4f307c9147637d837f0df60582106cba3120905e65f080c6814f1b0c0cd84bb078e20b2046c0a7041a035c06c817900420232053c20d02f2164c05344378a3a156217fc43705fd145e2248fe488e3145c204840710bd042623881088a2f24fc20688588a1b41a420a44ed88f23f92264cfab08961e22106c20d082d12d6079818d01621b742ca837e895f068c2e18ebf1e0e0b2a24ac07504ea41743ae435584d6105a05cc0b906a9117e20f8e3308ce38d220bc5a50db10ebe12d826113dd0e4e3408978870f11347b7838686ab1e4427683f683f701e40ea81fb08a60ebc1aa438788aa226a1bbcf3b03810dae0f68cfe83773174388871b18b9033606680b903750d8629487e881870564061846086af01e422b42cd927e247c3e1406d84de0b3403682d88003028c00042cd861e01b402142b785da1c8213dc35714320d74419406d84de0c3c1e9830f079e0c2418783bf041206fc0de820f04b23ff4132806d04f60adc4e58a9510822acc1668aa4856f0a6c0b989bb057a1f6a13dc51905ce13e427b85ed1d56186c32c82b706c209ec1fc852105de123c3a482b51d4e1f4c321839306b229ca1b0c97b1e9a26fa15bc5ed07f2134c1738021080e0e1c1ac836105de148415b829b04010ade19082b686c30a6c4d3406d86120b9c18783bf00da263c4eb8a31146628941b0828c80db0c24173830f077e0ddc51b8a2913b63d341b5806c86ef0c2427c84f708be0ddc13dc4550e4e06c415a856904f50dde22f830f0a320efc18484f909ee14843a482ef091e3a9c1bb841688bf05cc4b7898905662af220bc519040e13bc25f84170e920ad4213855f0d3e101c786877d18ee392c2cf802d07ca0d647de44178ebe26221fbc8010c2d0fbe46785ed11ad0a3e49588d5051e23ca1dac77512050e1e41387e7104629f4755428b851614ea1b7c15d036d0c162bf849485ef10043d042df8b3615d2159c89d131d0a2e0898538850b0cbc1fb8414849b18f412b422d9c3e08ec6e04227878e0f0c454420387f6101c36942018a2e1bd44e58401138107fe11d8e0c837701d411641b1851623e204cc0991f31063e0a981fe82c712d41004133831a1b92090c2c708bd044e0c7824c80cb0f34032411182421ca2076c2b30dd9010e0218303065a0cc423a8ba9069a0f4c07680fb027617fc2b782a30ed503b60218303065a0cc423a82e3079e0f4c7398ba9069a00840e08111012e) (ReplayFast.packedGroup 6 0xc4a0e8c00d0595068600681a08163003405841c788ae17fa0d5c809121a01f444640bb81760ffc1688a90833b06741398070833b09cc00f8416832f023445341578b0e055a0c1c00d02e20e8a0c0c2e7140d058e006847282ab1ddc444414d9ff61a2c79141359f5a01e40b1411383563dac46d40d382263fea055c0ab03ce07b46e340ab9a0607a46a540a583c637e40f08d4a813f003435e4085847608bc11e8d4c810305dc0408f970ef102060bb8a4d111a0aa4486400d8306020404f8085001a13b40a68155160602945c78331110e04d4759877b0f3502965818085001a13b456490051712119c56485c30ef6154204fc0a50102308c042800d09da11e41728af10eaa2b145698011158211ac11c819d0bf2177c0f38ac1010a00342768ac5056a0ae40e8809f04362b3a052c085010211e400682b505720b9400880a503a2079c0ed8b08814b00340428081184613b40a68155013e04d405580a515fe04b45a8409f810a0cc404f40ab832e20742fc85df08d600b415a82b901562f6c58681291fae084c5d7900f17ad02ae40e85f30b7e17c432485c3090e021405580d3065a20ec59740d3810a11e40068b2705ca004c2c6815516360fd41be8b1f0712087a055c0ab047220742fc85e908d60214006847905ca004c01685c3009616340aa8181038e30e41fa812906fa034c1c48c30838f20742f985bf010a0cb40d581c6832f00b4042800d09da2d545ef8b2b047202ac0cb85f90bd2090c63681290195090e0428331065631d41218c3c81032e4c18f8af9010231f40f58b34863f2be4040831f18f902060408bab17920d1459a431f98f220742f985bf0b86121c41d421b9fae04a4576408188d631e2006c5c3001a3acc040809f17562c247e184ef1656060c581846b0cea19fc2fd81db1039060e04f8627010902067598fc31d66170c04281a31f8a11d40c1800d014600a42e1804b00be174c2ee8eb31f8a13bc0df8bab014600a42e180810e3e17f45e040819756028c0148b6500d20784040418397860702006ceb31f8a02140068ac11d660c0c0c18af117562b3c7e184ef043619fc2fd8327063e2b22193c46b03ba206210dc5c30cea10ec2358543159206fc56b400d95820ad415c821b201e2eac2e18adf15c6003457a421b95be2b3c2e1871715c62bc410d904715e9086e1968084838f170c0258b2f0c762e3a092c6c70436061204fc08d1f890216042809f1756190c0e381250b86176c2e080a3064e2e22321c08517562bc404f812520462b2456781db20ae17e4315846d158117060f38642810b021404fc55717710216042809f03da079c5c7409f960607a45974085838e049401a8085013e2e3c82b85f90c5611b623485c0813f049415a82b9013e128c25381d300922d9204fc125006a2a84042c125056a0ae463a846d013e2e2401d81e91cc217d40e380850ec62f0204fc1250b86155c5788fc30096027c5e944e5875640da1a7c5ab09c90b26230834e83c7078c0f68d1a80df0b2403789c88d0f0f14625444789e6028c3434385888e0e141c48e468d9b10143d38403107914762c9851c8a43320c0f68ca685e3136c0f94045809a0112048c4030121007600e82f084ef15f413b41d785aa075a255c4b103f1092e255824a85e3003c17843fd8de21b321f0c26f0da109de2c4827686db15841fe83e082b7138c78783cf05da1f2c79c815b06da148438e456d933e265c2b683590f01166e157859b0a5215ea35ec49103a91ac601081710e591a0e13785588d0300fc738462f8c5e234232bcd4507420e2469e46459f1e0702321cb0303c22d9231eccff03c236521abc357066d11c600b84710e6224aa24ec171093918be3e8807d10d912f619083388803095c273840708021cfc53c835b154d111e1c28e4e883b3b842ad84bc864f11a419343a1874235bc20e8c97037235fc2238d58883b0e846b78d53083a1d4c5ad441d992e18bc6bf43a1992e10746c083a1065a35d21d0cd7f0c7a354c321881d0bf2177c1d08cea8c8718f46a981e719d518f620e8d810c4f11d45e1404580d600a40518045156d10766bf841d0c5e35aa20ecd7f08ce33ac014841d04b2028c2798083020a0f946b88d59060618f4313462f837e06f43178d52864f1ac400483268c6f3dcc749441d883a360431b8d6f0aae354c0248cea8c6f33ac31b8d5f083a3604277820900f235d4252835f102e354a31bc41d1b02129c64b84ef0c6e06e44108d528c6f325c40b8d530c5e35fa20ecceb0c6e354c6bf84ef0c863564243841d102e35ba321c6370c4d18f627981eb122118de6bf81e708d620642fc85df0c5617046b7832d1aea0e862ec80a3192d06ae23584f31cf20d7a027c46b009e06ac1d0462f9ab2012c67580a303ce2e92118c2310969189e0dc8d528c2f0234036453b9a8a028c66c450b9bee35240ee8dc4899f054c0a5813485d33eec24e41139d12044c07740458c5e16ec026833f008a0ba2128cf2304a1122613d84e7053e17fa162c6570e6a24fa0e7c17312f6097c4ca41b5836a14ea0e6cedb0dbd01c60d881cd0e8e0a4c14f897c803f0b14244826f00e205c408a82c501b2106473285591dc23b7400f407182e20ad408a82c501b2106403881cf0a16156414384cf0595106601084188c13045445f827882c70d340b1834e8a13))) (q (ReplayFast.packedGroup 6 0x62402b821d0429015e06c8057089239ca0c4c0d701b205dc0468189084a04c441884e680a70d241ec80f3095206d424a81891e323d04180853700a6228224ac0d701b2008402c84951e4512a61ec80f3095206bc7fd44a982ee02341a483d9060603cc0c480070b7d0f661a48eeb07b212a425ec817038112a606b80d91e4608747fd43d9861e0d260bb83d914863bac1a444a19e76039c06b80d9004201647cf849588c212521a4c6e300fd06be01081ae8313035c06c802108c206240c140978042025c1a4439f873e3bd45bc448380f234e2240c5a90ea106c655781b088db0b4c28d83848767138c2ed41578afa055a071c0e301fd075e09983b28063075c018438388f23f9a00ec1530705006e00d801c836b09940da4437809612820fdc15903f5106620884bc87ef08c470641e583ca1db21f8c0210ded0e0e0a38382843b08743da4149844a052407542cb8a020b2a049d00b01250f9e69582311a050f7625a8fa107410ebe2f181e70a410e4e23c8480870f0cc4037436b8d860d741b589d91322097451a436b875e0e4a1a1cbcb064d0cd64c68995110621aa164c021059100be017881b193a00a467942f58892115421b40dd8b560372179c4790a0e0f9a018c76719e600c46a842c586b2234a15fca4d14160a84446428f8c7a076c0f38d1684a30d3416480b50a25092e3a987ea847b08a42cc8dc2845307a41b541e3807a04120cac1e3032a1c4a0f1c78f1d9a02340f1821b8f1e3b34100c08d0b29078e0f186cf06ba223c1548a6083c729941548890832b08140bd82c31d5209cc28c80d70f1e3b340468eb10832290c03f81951cba12d4382822f0fa20d744d04195870e08a20c9c5051eb9061e3ca87e1052a1f32057c20f1d7501ee037826b1d7501be03780fb061901be046806d007e11d4196802106060b44037873305ea0bcc05785550a62110c259807b066902be20280af09f20afa057c06d05a210145a3803f08ea00840578459056a14f428f84b104961ac405d86470b7a0a3c0b988dd0aa6235a057c4d507ba13dc0f1853480df01bc10d84d1041203c407b809e80df086c27b808d00da13e41a18303080a2d1c196820f037a105c1f880d71dd609bc1fb82d100de0b1439b8e4e80df01bc391853b0b1501be39f8201047a323c28584b51a7634f468d8d0b1a06061c05784ff095206540c9806e847b028c65981dd1951086e046806d08ea110c5f08ba904d6230427441c9811a010a0c5c8b1100d05e628c83a0829315fc2c3858f155e086a099c23d074101fe03f8cc28227033c403407f9c3204cc70d807f1b9e06e469381131b4104ce03f8dcf1a4e028c0e4830f061a04cc6ee8c1f03723682099c32d09263a0c09984b100b2062c0fb905909561a5c7fd80751cbe09441298e891d8a180c0a4833102f2120c61285128393349c051807f1b9e06e4046872f0f6501fe0e486110ba2386c0258d270052028c035805f0ba6175c2ee862d00fe11b470586130662385a309c12920de0f92308ce110096184469380290146017c2eb862d08da0cb470546118ba2386a2e3c02908ce171a2e8c1a30382121c41d867d0c56189440b8e0a8a1f00e401b8aa2817f02fc5cc4225844a143c114433f99a20cfc66642bf857e16da219c2410741077e0ef874c801307ac0044405861e0cc421942f7880a1b3420682f6858b0b1432f892487b70f6c18b45438c22150a2e0d03f202d0f966718c931ace028c2e08d6307ca35a423a85d11a9e070423586270e3235941a286131ab6082427b84f90df23d92313c4ef0c2717446a7846b0b82358c1f28d6908ea0d142218d5a8ba317046b183e50c4e35a21f2c0a3005213cc08984671a9e0f942e845c18b82338a2e8c1b91aa917066b38c9308d221ea229c3cf0da906d6010844908a606d209bc175026d085e58b833f042e18ca01dc16b157900be01a802f0076320a247c48f0b823322247cc9b0ba23242004c0a308de206435685f900122dd2128ce890602123c12845fd902e155a2f9c57903e117c62be827c8bd337cc6a281dd1b8110ee104843a86df0dbc0e045e3991a07a464145db80421c1a023c151029205647fc80468b973cac20a45c382e230ba2e0c23f074106be0d7834880ab014402a421380d6084c7f4843d2085025621780948b7f1dac40f826104f50f9e01083e68833003c00c84188b3703c41a440e981d2166a2c6c0e90b9515ee074880c828b03a40a2455181d215ea2a1c0e90d5d147607486aa896f03a433b44af81d219ca0c6c17107ea063224ac0d903051246072818288e702343de42cb8a060b2a232c29f0bc5110684a8e75003e14621d4c3a91ce903362b189ac80ab01540d980cc826f045409b443b895e001a213c26b0bc1109600a821487c3085413683e103810ed61da87b08837003c44543ff9da20e820b3c01702ce05943d84385870a0e820a7ca4b005a4052006c00d029d0fd600684908747003428e42ff801a0bfa1c4c00d08c90e0e00684948173003405c437f801a22621bec00d0c250da60068662819b00340664343801a0e0a098c00d02610c9e006870284ef003413b431f801a1c2218ec00d096d0c4e00686dc85a300342204047801a011a165c00d084d0ae60068342856b00342124243801a106a10fc00d06fd086e006836883c7003418e41e1801a) (q (ReplayFast.packedGroup 6 0x3bac42440538086008c40b830f0329010e01180530a32083c06c80c502ee05c404682c300ae010c0e086451682205c72e807307ba0eec117876880e7008c07981710586015c02181c11682397410f80d90c8a014c28c80a48087015c0118171058615fc07980530a32083c0bb808d1ff606e4039851f0e76397410f876908ae2f8402181d1017e317a039c0230372015c07980530a32083c0bb8171011a115422c84b303a2027c22b812f043a1da202bc17100460b0c2bf820f01ae03640bb808d00423d040758f4b03720e24248838108c2202c25981c680ab02342ff405384e6008a028c3a50f05008e011801f00e1008e06b80d902ee05c4046802100a6015c0d1802304060efc07980970362295402a80a700a2267c3ed898f129631044dd8527057a1b0c0d98491085a0fac1c4846100e626a4045855f0ac2158c4e0898108ba088c5b14051877e068c0bb808d00a226243e782b31292101c59f80890b3e199c2af85790ac2158c305898d12fa07d408b81c280a30efc06b80d902ee02340b78051019a1f544cc835d136e1a6c66a83b2819b101c2fb85770b3d01460b783bf0346035c06c808d0042097c066815308c2014437080ef0312101c144859f1f221f32077c0ef06b2269a077c16f080e0a2459f859f0cce157c2bc860b155e1a3c4a340cd81e603640b88021030605840d9828912d9029e02a8177040603cc1df805701ae03640468021139626540e78461014e060c0d9807680ab05dc0d88053040603cc04b8057077e008c0d1851901ae03640b8808d004209546208055019a044440280ef13e606cc24884610cd10446046817704060efc02b81b102e2068c011805301e6025c12a8c4100aa033428c82611c1e33247118d2b009a00a403085cf0b761d647e640cd946621040da82bd154901560b8808d02ee015c0d1802304060efc02980f3012e06c412a8c4100aa0a6c10183bf03ca05dc0d88a5500a603cc04b802300ae068c06b80d9004225845128527019a06cc248842d07d60e242308073142e137408886a11eb628ac2968fa316c60dec22c844d0a7104464b082b1095e15ec2b089f51456117472f8110819b149c36189d7048e23aa02ac1b102e202340bb80570346008c10183bf00a603cc04b82551882295414d8151080e01543fd8527019a1f8c30a82470519033604687c70562035c06c80210366124421683eb0712118403987f709ba03342ba86910a3903362af85610ac61ff412d87ec80ab05dc02b802304060efc02980f3012e06c414d8151080e295428c80d701b20314010816d0f32167c33585770abe194434a8547072e08bc1b184b500aa08940a48aaf09220fac0668073023d05460bb80570a32035c06c808d004205440cd81b30922118434f425b96c6397c22e42558a32096c12a829b1415096e509881304c203ba12ac255080e0a6c3fa895f0f3205b4333859f0c1615e43474255853628320d8c1730362284414d8a66836305cc02980570a3206c483783090662087606c81711cb61ac47778fb48363015c0dc817300a6080c079809700ae146472d85e1091606c402ac17100aa0e22101c05302e23abc186834883cb05dc4da829b1439008e01180530a32383c6648e231a56013401480610bae19fc4174151811a1fe4077c7dd1991029e029807f01e6035c06c817702e2023401084610626058408b8eb7014e14bc37940a78bda080c39f402380ae014c28c80d902ee00840538e6503660fac1c4849100ce01cc0a881b5004603ba0dac9cb14660984559402382a2023401080d701b2029c02b81b309221184011863f1509008e0468057014e39941df802101ae03640d9849108c205440bb8481039e06d41f5807300ce0e240728519018a05c409182611426201410e8c4102da07941cc83f907fa1d6c01141cf935e0d643f041b593722a641308a2082a302340108057014e06cc1f580d9092201cc06b846100ce39941c483bf00a614640628177024605440da8481039e08740f28255107229c212ac16f02da200a0f2c4bf03c9073e01080d701b206cc248846107d6019c1c481ad039e06cc1c483bf011a087401081b307d6019c062812304aa23fc3d884070dd1087625f81eb0439095625f841f0092126410ec4d90bfa229a0e7c3bf097e0314091826102de073c4d38407073202940f2c41f0931073e0b78261077e068c062808d06b206243e2840705122cfc1cc8667006a182c0f2845a836b008406b80d9014e015c0d9849108c206b40d1817702e206d40b9899f1352263c4a58a551882137477882ab1376183429385710aa106d60bb808d107e014c02b80a71cca06cc1c4802107d6019c06b80d90922118403981510a3206d414d8a30836b098450b80a3067d06263ea882b04c21fe20a8c51901df0d0469b8d49191e34ec77985c0814f014c062817702e20234371861503361b0c620816d0902029c03b840707320b541844077839e01dc12d826113e1015e02980d902e207043228057069217f406b80d9011a085440b8015012e0c2c0a8831280af146462080ef068e1b8c707845f1c1a33240268a3c80a7146406c817100a6039c6208eaf075a128412a81c10c8a1b8c1a383ba80a70d24029849501b2035c0b880e50926008402c842d03a20874791405380a60d2428c80d701b202340e086450bfa) (ReplayFast.packedGroup 6 0x8c08a854b022e0cac0884117889e3d8c195841a822b3f9427684490656113c75c402386620d1c0468021022616ac1a78fd50916008c17984df1ec611e429c800f06dd04463018eb90a2e152a085c10b0289043e29484b68187105c08a8070815b0c5c1ed8328814b00fc22040938382024c2498f2306a206da049c0590619014600a80510a3101d601f808a80d73e7c1a8854c80bb030c444404f802a323c027848f195201d41818331065a33641d08cd1025202b403585e719a607741d58cb31e260294255801100b901d6654804f190200546478331065a11d46648cd9199a0e8419f8cd10252084c0ee8cb3096233742358485012613bc26a404f995200546648c8f006611d47f28303007e0cb466e8ccd19a2013c65680750c8217ec310808b0f5901d61968cd108ea3f94181833f1d0e32cc82c84ab00ea0c4a081c5d50ab90146110805081e3090465440ef8a2a11642818507147d02fe05f86a681db05ac0b787bc81d7116419182b681c70dac30a40db8066417a037c00d039901860398a97054a26da00ec00d1dfd005600e80610c2e0052030c01d0196007400a8331070e04ea00ec01d0c2e02340df832d08ea008406d806f01c60cc417184b3088603545d48163070e2c8437e838504ae1d9403080bb0c8d038e00e861708ea036c137826b04ca2f8425984d50b6e114c15a406f803a0f3c071801d0c2e023406d80eb00f6095c198806f070903ae00e80e304de185c23a80211f260402071c26f003a185c04680db070601ec3b5825706620b8c1e7801d0c2e03741d081bf065a11d4010830d0e6603042c8838f0edd0376006868080f70bb403d401d82c609ac04680db003a0cb40c5401d81b60234403826504d6023410a83511182007406d87ea803b12ac04680db01ba007409e8243065e0b4c2b340dd837e036c1b8832f01f616f42c2838d0855036e1358177082d03661e9840480c30264174403b801a118a00ac1bf00c2032c0b880db01b205dc132803b0b261bec00a40db866204ea01dc3a104de099410784ef04b2023425a80db02e626143e88971134a267c01d899881b7143c103839d135608e40de80d11b15036613782cb1da9032e107841680c3003401cc20f0531002e2d98ea4800b17ec58780390bd6032c0058005072241042eb80db01b2018466b40d980c2328c06c8cb881b717ec58780390bd6032c054800b000a0e2c82085d701c6037401c8061194a3284234903709ca0e6c06d8c9e81bb175c2f5800500724104065800b01c602a41c580d901d640dc272839b00c232ec06e8cb481d7018465b40e3871600e425a80e300c2334a071c03906f60e6c1d5806119ba333406ec46901b7121417585bb0c4616ba06cc47b2119035e449829d122903360068318817f089c45a83c1115902e60f68d2a814f11bc6fe406580ca0f342ac40a585f20bec22a8afa8123078c7c7408b816a003406d4073922201cc49d81771f2e0832039c927011a1efc045892f02da0f044a18b3f0cce19740398017012223dc18a8289126e241420880a4812301cc00b8927011a1efc0b6808b125e0f044a18b3f0cce19743358659085217fc00f89410a4e029c49b84111e6501ce493808d0f7e05b4045892f0782250c59f866b0ca210a42ff8091126e0c8414a88f71e9e01cc46c4091924e023421485ff0f7e0d640b68091033a2502048c10d011624bc1b284090782153c29386b30c6a19ac33382e70cb2182c32e8fad074e0f8c04888c902861a742f940a786ca0f04203810e814b09cc4a0817712760034493808b125e04dc02188f7022e1acc49b409782aa1ce2045c08b127618e40bb820c8117250c0458407124d022e4a1808b002e250c15388d8811702343df816d012e0964045890504da098c4a088e9157a249a04bc171001a023421480e702060f3c2ca408b8bda022c49783c1124d022e2f6808b12820f1c493408b885214c4488808d0f9617fa03dc309065a0d3418484751751000604b843907a60d1c1ea83cb041e05fc2da88a500020cdc5f084b308ee14fc18f400188720f4c1a380010796025c0bf854b0b6a083c33d820500f6103c1be88a5037205dc046832f08be02e41d0808b096a18bc0d5823308f9000604b817f01c605fc21c83cb0cf6025c1e9854b01fe0f54214888b064a0cbc19e8347040a06e40fd851908be000204bc43907a60d1c0bb808d02fe10a47ec8f6f20de00f407682050372117c225834316da0cf4000c08b0002337c6598cdd195a13cc243849a811734c46478a771a1501ee18e8f5c80e70d8c35b406d801a0c1a02bc00d1e05014e00687568047113c06e4019878a3e2c78b8686802b05841b4400d81ae03640bb808d0046096413780fb04ca03c4135800d07f204c400a8019044a014c28c833120de01b4103802f00ae12e414781bd042a1c5427780d080af1d0c2c283ee8033035c06c802301e20034098801502e20fd4095801880a7008c13580d701b203c40068131002a023410a82650916014a006c02300f60034011826b04ca122c104805380321824038404382e204e200cc02301e2099407d80d701b205c40c6821f08b20454070827c801b008c2138043004609ac07880d701b205c40468021002a166c0d7800d02c2006408b8339183a152484e8ad0808701ec011c023040a014c0218023032a)))) (q (q (ReplayFast.packedGroup 6 0x3c187400b82b60174003800b003604142a58eb720260c0c21d8171082d006e0128259000e002c27184fb00363d4402e84ef04ca17f40de8b2d016a014c2f7847f082e048c0618021008604f41fc80310742025404b8c7701e21dc204bc0d1009628f471940959ba60b746ea4053800e002c20b802509c601741bc832b0165009600d8f5100ba3d0c1878ff9037e00941958052804b001c2e5809480370efc02e8f431ff230cc0038fdf1ea2051439b8edb09c6006c17082e31cda025c192832b004a06c43a28215017e02ec03e8d44816b0bbc18240b380ba0c0c2678eb680bb001c02e85b10b66039c006857d09c6006c1d980b3016a09f441a40e7801a00fc76540d582f609ac757408d811a039a03dc08d01a90086010807a843f023416640ed811a03b2075c02101d5038e04680e280b7008402d421d811a122210bc08d0769061e046818682cf02340b340978042025a10ac0210939084e04683608423023413d420d80421e72105c0210e9d080e046876483f7023443a41f5811a1faa0f2c0210ffd078e046832683c300842b541dd811a14920e8c08d0cdd073e0468ee6839b023427341c7811a1daa0e1c08d0add031e01080c6836b008418d41b3804209220d8c02107bd0276046809c835f023435f41ab811a1aea0d1c08d0d71066e04687d4832702343f0418d811a1f3a0c5c08d0fad062604687da804b00840124183811a1f0a0bfc08d0f5505be04687b082d702343e04163811a1fc20acc08d0f5d055e04687f282ab02343d44151811a1f120a7c08d0f9105260468812828f02343d94145811a162a09fc08d0f7504ee04687b8827302344234137811a1e5a098c08d0f4504be046884482570234420411f811a20da08bc08d0fb1028672e80a082170ab408541158a1201e2089c03d01150146057801f80a2044c00f89fb14ca04541448a0e8227044c08ac27300a1044e45e8a0e80a326840288891054e2992028c17700a2044c448825900c202340bb880f14ba05b408a827304c6298c4ee8abd14c904564d08a0f05362992089c9a1054601ca088c1e903ce34ba080c4f30ac903de04687a6801f001c046800e81cf073c4e540d99206241c55e88fe81ab0ed43c2870b059a3a8c30d861d0d2a19b41db813f11cd034e3c385ae80db001c7ea4065800e122a02ec0071d49015e211843f0d95013e0fb8ff6807305dc14c4013811a1f42003c013002a00e410780571ec2001c108832f0d1a013a028c00d0b85013e028882880830f3c7914007802600540208f3b000e00540208f3b09910106020804e80a31194318404f802a1082020c4d30081004e0098557041213e427b84d109a6008400a800706122254249828a8027083c20b833100250106249801509ee13e410480d28027005402b400f8082003c28d834700ba11d42ca908d00c9003e23a804105ca004c28d834700ba0cc419684b3001e3cc4115400f8082146c1a3805d01820cc423a8ba901aa036433d8051001e11b415f400f97c211d402082e5001e0cb4198867b042a0d4417e851b068e01740608ba901aa03642218051002a013c1428a8101020f5432b806d01461b1206cc2d9057210c2028c33108ea2ea4020832d0a36133c3018177100d0106198847517520cb400a80510d820102028c0d900a101b61ff8e1f00da0bda028c0e708ea03545d480210bfe019416c82b900a1039e23a82e31ce50196196847501aa0cc40738f3d08862ea407b8603099e00fc045806481ef10042f440e7866211d406a8ba9065a039c05d89d10499039e23a8443066217a2049c2811e4501b60518d291a46349410b8d0e80cb024c06c805d01ba024c0468021007e01b423a806506060cb4128876b001a03e4193820b082d0196049805d002a0374046802100da11d419680650ed6144c0204065865a017400a80dd004211d4268853902020192049c51b00b901ee038815704f9017602e807b002a0b44036847501260c340e08493041e08241408727082e0fc40384093842213e41818331009e024c0518d491a06053c69b40938126395471e8e8d1b81024e3f087d5080e10343ed8f3f0f2901ee02e807b0b620cc47ac407b80ba01b42b6832d09a2005423a868d06a23fe40ac82531ff6024a02ec08d00ba01b4760805d06620cb403683511da61faa02ec33108ea12cc06a8451065a01b404682e301b21dac03d86fd00b9038604683e0812700540e0406d81261e0c0364085810a0f9412082371b35024e27b84f900da07840ec406d802a396a020c5b90c05008e01180f901ee00fc0b8817b028e39d441a8ee104f9008e1378023060e010401f802300da0682032c0930619010601183d70b71008e03280e7001e0044009803f00823c84082854b1e0e008c1e880e106ee0d4a011c3d10046163c2c08589089e0bfc23c903707e604442a4831f067104462c485811f5a0dba073c0651e420b941a38f63089215641e8844f011a044c2d681c081c30234089406580ea09bc011806501c20f5c1a38435011a092a070c06507a20f5c1a3808d00420e4c23c85070a96044c1bb873880cb09a4341850701c1008e137802307ae15642ad847902220034052833106560c342dc860300ca064c17a86b50a660c02032c3d700420704791826703ee039c20e806482230d2c011c0230ab213b4082402387a2) (q (ReplayFast.packedGroup 6 0x84530817701ad03860108a6104d63b32010c02100a1036e039815506ba231a00fc569028d001e003801e812f001c04b40d5800e038a030c00700c101ce003807281a3001c10e40cd800e109a065c00701c1030e00382008183001c0cb40b3800e0842057c007040502b600381fa8157001c0fa40a9800e0732053c007038d029600381c280ab001c02a40a3800e1782049c00710ed023600388808107001c459407b800e258a036c007137901ae00389c680d3001c4b44067800e04ba032c00712b5017e00389ce80b3001c432404d800e21f2023c00712a1011600388aa8083001c45d4037800e22e201ac007156100ce0038a048063001c4b5402f800e2ad2016c007138500a600680b2804708d425a4011826a4272005c007004500260888cf2800f083c003806f082d001e2fe8035002213bc014846b005a001c5bc81030cf9001e0048029001600bc003820909de34d40198079006234ca019c0071a6a17f42778d130b061e92004c011005211ac2fe800b000e082427780a300121c6401980790b062c2a019c0071c6e079c30f40298bfa02bc0058309000e082400884ef006600a401b8daf08ce01046c880791b5607b422340418c6e199201bc007041217f4057800b061200cc0518029002213bc026804501063ec423385d31b6a177403c8d9708ae407a019c011000e13bc3648d0119ea0b1c5bc8485009a0e7c33c8ce10b762c5c1758cf7073601e46778b4b09fa3bf467c84ff1a060294678400b805e036c057800b008100be05783d70bfa09641df80af00163d441e78265005e00cc14b80ed00f500ce046817309c23fb414f80ec805f02bc005800704120044277821700660c3c017833700f207142b280d1015900ce0578033015e002c1708217000e082401b80ef015500de057800b042e001c1048457018602aa01ac035015e002c00383af043e085c14d88d7058a05fa01acf51015d00ce5ce806c802317f40088ca5006636b402680351b66011467f40358022001c2fe8dc30fde36542e68cfe806702bc01980db0412002c249805901263c8c5e283cf05c6022c0824011800e00d46a38011062200cc06d820919b600dc0658065008e01145ab800b1c7e024c18180c10299011e01980db000e00d466d8d470022011471f8493006e0c447cf806b008e3fe40a5807501fd00de003801106220cda01ac4ef002200cc018c4a503d2192c4bf823b001d004601984ef00ce00c401a8e131a720d7c0cf8209094637ac0e981d503f2004408e8e450752019413e403580ce00cc27787ef006a08ec694878d1bbd00d63f7806703d213bc4bf8199094e15cc02f832b1be100c603381e908de00cc27780311c2635cc11d8445006e25fc2fc81df0946177c6f58d39006a0dca033c0071c86001c6a380070fde37d40ed80331c4208ec03485e7025a394c1958b5b1c61017e3f7805e80631fbc237803309de00c419580d500ce129c1af897f1a5208fc674406781aa37c46ae8d1702522b640518cb0806306443f7846f09de03540188e610bea1a14613805f8b92378a01ac0670c9d00ce01a80071e92017c06680e7006a001c19c80cd00be001c1048079037a040405181a3006611bc1a286891b9100ce0198df51bae2b84528804b087a029c09281850d8e381c05482710c51039e00380d503d61fbc72140cd80be06440668d390412039c03c80d4819b00d40038f4880bf033402f881719fd017e02f85fd1949017e2fe8035000e370c1048339037a01e46c38d950096173201ac035000e03342fe8cff194a0cac6d981bd1b0e08f402580a3005213347f5403580be11bc066820f0bfa0cac277822901e2206401a85f90bea333c2ef86850146000c26582a102dd017e00380cd0656390c66d8d47037a375c02585fd1b86028c579805f0ba6177411e85d8819b001c06683368203001c2778cdb0f1a32c2066c007037a06fc10485ef00f203540788101015e17241878309194a03346c34101800e13bc7188de30f1a3692078c20901cf001c2778d47191633fc32584a7094a120c68b40db8bfa070206ac0070bfa06ea068c3cf163903361818a8f1b49030e7c981d2806b11bc06d400f8186326c01a8cbf001e331c66284f301a200d465f800f0186033466384a5022a3302068c35f190d033664380c3193600d465f800f198e32bc2538cc509e60d7a061c035102e32fa01ac0350036331a01ac03505aa030a01ac1b905aa32ac6628c87197e00d408040c39936321c0248cbe812f025c18340bf831a02fc4c8835b017e26440c6835d131e05dc4c4886b130e02fc4c28991031a0d744c78f291316030c0b985270b4209144c683c308060d9478e83d30b2e265419a856102be18642ba8c6709e212da061c0bf132206341ae80cf131d02fe05f8f51130902fe4c78985031a0d641ae89870016264205ac4d703e502ce07c81e2803f235c00f817e812f008c18740198b46006204ac3cf01a9024600d8eca80bb1eb46644053801a0412012c2af021d007e1ae80728037006c00a8ebb1d9a001c00f802503ea0a94100402594c200861ae81488037006c1eb8007096607640e4801b8036008402980070bc210e40fa4021804a0b4400a80211cb5014e00d8205002a04140068298804b00540484021803600847758021000e12cc53580cc804300540ca84168037) (ReplayFast.packedGroup 6 0xf40038959007e05dc430403f92ba00fc1508952807f255401e800712b2230c01a8438807b230c018c0390196008200cc06906ba0062003c019000e0d74018402b80fe00041f24019829e001e00c800702a900660518019001a12341ae80730526019200cc01906ba016200cc0a300060d74205816d00d2014404a807b00320974023802982360004754402780060dc409e805e8003000c00680fb01f200ac013803d102e3dbc089837f0896054c0fc80010052008410288fb04f20a0c47840018136028c0008090804f00ac07d80271f4e00e479d86db0185009e07d80030082009c01f8fa700720154031805d00ee081c16d862d0bae227c118855d1b61018e015804f018501567d380390056010401f80fb000601544898063018200e410d40639cd2238c12e889e80ab00e41ea80c280833e9c045802b01f6000c0208f631cb5010607c800d034207f407d808b03c6000c00d8063009e0242015c3d3001e0034015809100a900ae02083d3001e03e401f802b00a9018e084805d07ce21ec03b40418146003435a8a8d07a6006c00780f901f60b0c2be8b2d08e2018c20a80710122010404e831280e300fc06e832b0415018e001833b102e08b202dc0210185012e1ae81828083006c20a83ed066d00ce49e816d02d500ae04d84eb01620832007c00f0022105a007c01100660f4c1eb800d02e2229428c81bf102e0354015800e80670044038803903820f4c00880a301ea03f4019816101360342019c01100062cb41e982a3014a000c07d80a300721e2c04d824304ea0dc2008c011165a09ac025402b87ca3834015801b0072034c31685d712ae3742008c03304b205ec00d803905862cb4020801101e601e43a080630be20fd401e81530232016c181833a80f300440428035085200cc1e7808f017600e40bd82c30afe3d045a0822d0005004601983cf011e05ec161857d1e0e09fc00d833b0606004419c4041806600d421483cf010a0102025c01b012501061028078806700d4042804b011a01041488032811b00d4025808d06ba0a440ab408d88520214016404b810a012c154835d052604da025c2a905260232016c02d01ed00d61e982050072032c0508099003600e4135812b006a2acc54a807d00062cb40648d0b1a9634ac64783a1098a097402580f313da28f412780751a6101e620a80790a19028604c8085116d026615483d3010a09ac04c409f89b60ac42ce85630a863e0204cc083026200e41ad8897097a024204bd06900f301e41d8409381723892042c2050036021422b8175001a0e8a042c1bf007501de1fb8da880db075c00140098036044400481ed1b4d01ae01c828680c7396c0014021800e0082027c3d50a3100e603181f70372028c0de8039009e063c036806b00c209dc05e86ff05820572036c45508b228ba035c51f01421ad4546870f036d00e60fb81bd037201ac03080390a0e006c1f4835680d706740fb81b9037a006c05180e502f6027c7c980031cb601d41ab4063803606e422b4061810a000a02fc4330ef900e63a98002805b22dc1ae8040800f0a94001c003017e00b421c800707a60142001c0390006017c1508092807305dc016c00300e6018c05180bf000600e405580a71e6a3eb41ba802d05ce01b40a0806080c70814001805f019a00ec15480928073000c035401382ca042a001c0070156000c0b983d7012d001e00180cf02e5000e01c801300060f4c01c80030bca10e40ee40058d261a8443f84f305bd000e01c81890156066c1e38063022e0fec00182d505c2064c2b080050316149c1b2815f072a0b7c32984f30d3221fa002c0a701560bb407581e11769000e00180770a8200340bc4003800e0c4403b81230072018c08b818903360f1c00d81af035616842a085190326158404c84f309e2131c26184c1000a3054698858d0a46000a002c0c507723b1c002862c813315841fd8e3505be0e2c354861906d9001e01c819b0312018c08b83fb014e006c2a0835102a2136c00385190326131c2b08cdf1c6a13d424b8a5280ef00e40cd818900c6045c1fd83c7014e02ac056854f02d219ac33386590c16197403b831106a2054426d901b0316149c1b28635074e0b9c0a1834d016a1c5c0f84077821a06241fd80a701561a8c1f1818b06c60bb437740638072066c05380ab00360c8403183330822061c80d83b080c702ac0538321013212b40c483c700360b5417182e1036a106406381e5015a0fe41b1854f0cd619441ca40398a820d7401c80ab014e01dc19084ad013226d406b82d505c60b840da80c703ca0fe41b180dd20360de44dd84bb03660e54031864d059219540c040d780360ef40534077807201dc06b80bf012a02aa06bc039014e02ac03b8375016f0aec051407780720d744da8541097626ec29389c10b42272c0af8f5b098e235a01cc5a101c2038c03b802113360914293899d007202fc21c849f077e21b44cc86a502be19847ad869501ad01de073817701c6091407085410a32020403b89c5054221ca03bc541016e26fc1e182bd0576041c03b40b787a60a84438836507860af47238259016e0862071c35b0b8a26bc071841310de0a84073cf97017d038e0be85c481c30d6c07085c5135e2cdc1e480bf0bca0a8443740e19e5200e431c80be80730aec01c40d789e61512010c0e11426))) (q (ReplayFast.packedGroup 5 0x18472d800b0a3100465f28010802b003c01040118006008c004c0110006002403a84328023141c1f48008801b01cc006801111c10036039801101b22422004c01903de00ac0de800d002a0644004823d075e1804302400d806604f401581bd001a2f9400a8191004e0004288802f035100360198003005606f40068e6905ae0904016400d800600641028031001a105a019c265005700641028191038200e40d68003005604f40008e690efe15640ff8671010e3852018c2d70f3d00be0248e33199610dc6e94019819a0062016cd571ada10dc64a401981463b340c881c1007201cc00c801e8057000c11d824107c900a60bb805a804b0d74433401d840a0012003c205000d006600280a2802705bc23981d1104a181a008c0ed06ba24f440888e6800b09cc135800500e6003c7548053012a3e5c0088083006e0114009804c802309ac0028073001e04140358019005e00440334019855201ca009c3c500fe0974001401180fa049a002c26b1f2e0014008803d002622dc0958ab3127e01f4007810500d6049a009c03d04d6006c009800f098e04140358019039e352a00cc4c7001e006c3734013807a005c49e809504d61cdc001802911ce097401580c9124900460028f970022004c1ae809504d6181c09d803b012e005c434813e80270254135801b001e131c082806b1ca20d740a24011812a09ac0bd801b0096003c0828ea91dae00441ae811f078a04e2008c2c3085e2d042f84005800e3e5c009800500960044135800f00a60a44016401186ba055a002c0071f2e004c002801106ba0562008c00504d6006c00784c7020a01ac1ae86e702c500160038293002202541358295002e0034783800507f2010a002c7370ac6169c26d801d02da00cc00c857b000900762d384db059e199c2bd835d0033084c0b5401184d60394754801d00220a5400b401384d6004c0728ea9003a004400b893f052a23d2009c09504d6006c009801911ea280400784c7020a01ac37340198026006401288e713d6279c04f40258112158c2ce84db056200c449e8701125a279c01280e90cb618341788ec9124a1cdc0d381a5039616347a6852b092e0d9c1ad81208063003c04f8053052a14a445a401980260a4c239401382562a944f68a03127e022406f8f81001e183c0298013116d001e00380a3019a3b32003c0070062036a003c007003200fc01a4019816e258400c88c70552218c01ec00d091900d600389668033006401a80cf01b500d600c8007118e3e5c4624019810a00d401c803d0042032c00c8964807b00d401e8541000e259c14a8862806b10e42148035004100fe0678966807b) (q (ReplayFast.packedGroup 3 0x7a004c003001205dc2d2400980360024005800900a6105a005c00f001a205c1e7801500060004596800a801b070406083d307ae00ec00a8073077e059c00b8013004a0032007c0150185002e09980af108601b2002c1ef00090026135800b001200a2005c299001309ac0df800b0002320400780090016000c181835500223eb4066401182ee02a414d80b2801306f4004400b80de0d52004c5ef002217bc0058019001233fc6528a8f1b0d00460048d01194e00446c4401989e6015a008ca8f1b4d002e0048c9d1b0a36942e38cf28013002c00880030322070401c823b046a00242e48dfa8017004400180090322) (ReplayFast.packedGroup 1 0x1003a0022000c0210012001421c8003000a00040bb804f002e0e840648080800b00240038073000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22588 : (runProg 6 (evenMask 217) (s22588,get4 s22588 0) p22588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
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
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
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
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h36 h40 h58 h68 h70 h76 h84 h86 h88 h90 h102 h104 h106 h116 h126
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22588 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4856,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1171,Z5703,Z1171,Z1171⟩,⟨Z2354,Z6540,Z2354,Z2354⟩,⟨Z3505,Z7600,Z3505,Z3505⟩⟩,⟨⟨(R Z270 u38 38),Z5135,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1499,Z5835,Z1499,Z1499⟩,⟨Z2594,(R (R Z6713 u68 68) u70 70),Z2594,Z2594⟩,Z3810⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R Z5367 u86 86),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1817,(R Z6032 u70 70),Z1817,Z1817⟩,⟨(R u113 Z2940 113),(R Z6915 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4297 u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5528 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2137,Z6214,Z2137,Z2137⟩,⟨(R u127 Z3250 127),(R Z7172 u58 58),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4696⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4882 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1260,(R (R Z5737 u106 106) u126 126),Z1260,Z1260⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6588,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3620,(R Z7685 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u40 Z360 40),(R Z5175 u106 106),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u30 Z1516 30),Z5857,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6758 u68 68),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3873⟩,⟨⟨(R u79 Z660 79),(R (R Z5397 u86 86) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1899 102),(R Z6080 u70 70),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3018,(R Z6972 u70 70),Z3018,Z3018⟩,Z4423⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5548 u36 36) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2204,Z6272,Z2204,Z2204⟩,⟨(R u63 Z3269 63),Z7233,(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4900 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1305 30),(R (R Z5767 u36 36) u126 126),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u49 Z2515 49),(R Z6620 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3670,(R Z7807 u58 58),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z452 65),(R Z5314 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u88 Z1652 88),(R (R Z5954 u68 68) u70 70),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2755,(R Z6821 u68 68),Z2755,Z2755⟩,Z4000⟩,⟨⟨(R u15 Z731 15),(R Z5415 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1980 40),Z6112,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z3071,(R Z7029 u70 70),Z3071,Z3071⟩,(R Z4552 u126 126)⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5577 u90 90),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z2243,(R Z6338 u116 116),Z2243,Z2243⟩,⟨Z3321,(R Z7289 u58 58),Z3321,Z3321⟩,(R Z4797 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z5090,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1407,(R (R Z5785 u36 36) u126 126),Z1407,Z1407⟩,⟨(R u113 Z2538 113),Z6682,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3737⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5341 u86 86),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u102 Z1750 102),(R Z5996 u68 68),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u127 Z2837 127),(R Z6884 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z4152 u36 36)⟩,⟨⟨(R u79 Z755 79),Z5460,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z6170,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u63 Z3127 63),(R Z7106 u58 58),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4637⟩,⟨⟨(R u30 Z1084 30),(R Z5625 u106 106),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2316,(R Z6440 u116 116),Z2316,Z2316⟩,⟨Z3380,Z7432,Z3380,Z3380⟩,(R (R Z4825 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4861 u36 36) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5709 u36 36),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2361,(R Z6558 u116 116),Z2361,Z2361⟩,⟨Z3524,(R (R Z7631 u58 58) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z308 15),(R Z5141 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u30 Z1504 30),(R Z5839 u106 106),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2610 49),(R (R Z6721 u68 68) u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3817⟩,⟨⟨(R u76 (R Z617 u68 68) 76),(R (R Z5372 u86 86) u126 126),(R u76 (R Z617 u68 68) 76),(R u76 (R Z617 u68 68) 76)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6042 u70 70),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2952 113),(R Z6930 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4318⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5535 u90 90) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2143,(R Z6222 u116 116),Z2143,Z2143⟩,⟨(R u127 Z3254 127),Z7186,(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4712⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4886 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1285 u90 90),(R Z5742 u126 126),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2454,Z6596,Z2454,Z2454⟩,⟨Z3637,(R Z7747 u58 58),Z3637,Z3637⟩⟩,⟨⟨Z406,Z5179,Z406,Z406⟩,⟨(R u30 Z1520 30),Z5864,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u49 Z2719 49),(R (R Z6763 u58 58) u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3878⟩,⟨⟨Z689,(R (R Z5401 u86 86) u106 106),Z689,Z689⟩,⟨Z1923,(R Z6088 u70 70),Z1923,Z1923⟩,⟨(R u63 Z3025 63),(R (R Z6979 u70 70) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4470⟩,⟨⟨(R Z940 u20 20),(R Z5562 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2214,Z6288,Z2214,Z2214⟩,⟨(R u63 Z3274 63),(R Z7256 u58 58),(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R Z4784 u86 86)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5074 u86 86) u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1369,(R (R Z5771 u36 36) u106 106),Z1369,Z1369⟩,⟨(R u113 Z2525 113),Z6654,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3697,(R Z7839 u58 58),Z3697,Z3697⟩⟩,⟨⟨Z478,(R Z5324 u86 86),Z478,Z478⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5962 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2776 u38 38),(R (R Z6828 u58 58) u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z4018⟩,⟨⟨(R u79 Z743 79),(R Z5420 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2019,Z6136,Z2019,Z2019⟩,⟨(R Z3095 u58 58),(R (R (R Z7035 u58 58) u70 70) u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩,(R Z4572 u36 36)⟩,⟨⟨Z1032,(R Z5582 u90 90),Z1032,Z1032⟩,⟨Z2273,(R Z6346 u58 58),Z2273,Z2273⟩,⟨Z3326,(R Z7304 u116 116),Z3326,Z3326⟩,(R Z4812 u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5103 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u76 Z1430 76),(R Z5817 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2544 49),(R Z6686 u58 58),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3759⟩,⟨⟨(R u79 Z551 79),(R Z5349 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1788 u36 36),(R Z6010 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2849 127),(R (R Z6898 u70 70) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4188 u126 126)⟩,⟨⟨(R u15 Z762 15),Z5506,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2095,Z6182,Z2095,Z2095⟩,⟨(R u127 Z3163 127),Z7116,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4648 u126 126)⟩,⟨⟨(R u30 Z1094 30),Z5641,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2326,Z6454,Z2326,Z2326⟩,⟨Z3418,Z7459,Z3418,Z3418⟩,Z4832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4866 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5715 u36 36),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u102 Z2383 102),Z6563,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3543,Z7662,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z335 79),(R Z5154 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u30 Z1508 30),(R (R Z5846 u106 106) u126 126),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u113 Z2635 113),(R Z6731 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3854⟩,⟨⟨(R u79 Z645 79),(R (R Z5379 u36 36) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1871,(R Z6056 u70 70),Z1871,Z1871⟩,⟨(R u113 Z2958 113),(R Z6936 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4344 u106 106)⟩,⟨⟨Z864,(R Z5539 u90 90),Z864,Z864⟩,⟨Z2151,Z6228,Z2151,Z2151⟩,⟨(R u127 Z3258 127),Z7193,(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4732 u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4890,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1290,Z5748,Z1290,Z1290⟩,⟨(R Z2501 u104 104),Z6606,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3644,(R Z7766 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z434 65),(R Z5186 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5870 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2733 113),(R (R Z6790 u68 68) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3883⟩,⟨⟨Z710,(R Z5406 u86 86),Z710,Z710⟩,⟨(R u102 Z1967 102),(R Z6095 u70 70),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z3050 127),(R (R Z7000 u58 58) u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4500⟩,⟨⟨(R u84 Z950 84),(R (R Z5566 u90 90) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2229,Z6304,Z2229,Z2229⟩,⟨(R u127 Z3298 127),(R Z7264 u58 58),(R u127 Z3298 127),(R u127 Z3298 127)⟩,(R Z4788 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5080 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1389,(R Z5775 u36 36),Z1389,Z1389⟩,⟨(R u113 Z2529 113),Z6667,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3710,(R Z7848 u58 58),Z3710,Z3710⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z5330 u36 36) u86 86) u90 90),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5972 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2782 102),(R (R Z6862 u58 58) u68 68),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z4034⟩,⟨⟨(R u79 Z747 79),Z5440,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2027 u104 104),Z6154,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3110,Z7043,Z3110,Z3110⟩,(R Z4584 u36 36)⟩,⟨⟨(R Z1070 u86 86),(R (R Z5586 u90 90) u126 126),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u76 Z2278 76),Z6412,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3352,(R Z7342 u58 58),Z3352,Z3352⟩,(R (R Z4816 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5109 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1447,(R Z5821 u106 106),Z1447,Z1447⟩,⟨(R u49 Z2551 49),Z6696,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3765⟩,⟨⟨(R u76 Z594 76),(R (R Z5353 u36 36) u86 86),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1798,(R (R Z6018 u68 68) u116 116),Z1798,Z1798⟩,⟨(R u40 Z2862 40),(R Z6904 u70 70),(R u40 Z2862 40),(R u40 Z2862 40)⟩,(R Z4266 u86 86)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5511 u36 36) u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2108,Z6194,Z2108,Z2108⟩,⟨(R u30 Z3186 30),(R Z7144 u58 58),(R u30 Z3186 30),(R u30 Z3186 30)⟩,(R Z4660 u106 106)⟩,⟨⟨(R Z1153 u24 24),(R Z5652 u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2343,Z6472,Z2343,Z2343⟩,⟨Z3488,(R Z7483 u116 116),Z3488,Z3488⟩,Z4847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1238,Z5729,Z1238,Z1238⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6568 u58 58),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3613,(R Z7679 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z344 79),Z5169,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u30 Z1512 30),(R (R Z5852 u106 106) u126 126),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2668 u36 36),(R Z6749 u68 68),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3863⟩,⟨⟨(R u79 Z656 79),(R Z5393 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1892 u38 38),(R Z6068 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),(R Z6944 u70 70),(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩,(R Z4406 u90 90)⟩,⟨⟨(R Z886 u20 20),(R (R (R Z5544 u36 36) u90 90) u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z2162 u58 58),Z6248,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u127 Z3263 127),(R Z7201 u58 58),(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4757⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4894,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1296,(R Z5762 u36 36),Z1296,Z1296⟩,⟨(R Z2505 u104 104),Z6614,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3661,(R Z7775 u58 58),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z446 65),Z5190,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5903,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2744 113),(R Z6813 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R Z3987 u86 86)⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z5411 u86 86) u126 126),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R Z6100 u58 58) u70 70),(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,⟨(R u127 Z3061 127),(R (R Z7013 u70 70) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4524⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z5571 u90 90) u106 106) u126 126),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2238,Z6318,Z2238,Z2238⟩,⟨Z3317,(R Z7282 u58 58),Z3317,Z3317⟩,(R Z4793 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5084 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1394,(R Z5780 u36 36),Z1394,Z1394⟩,⟨(R u113 Z2534 113),(R Z6672 u58 58),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3719⟩,⟨⟨(R u76 Z496 76),(R (R Z5337 u86 86) u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5984 u68 68),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),(R (R Z6880 u58 58) u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4128 u86 86)⟩,⟨⟨(R u79 Z751 79),Z5450,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z2039 40),Z6163,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z3121 u116 116),(R Z7067 u58 58),(R Z3121 u116 116),(R Z3121 u116 116)⟩,Z4628⟩,⟨⟨Z1075,Z5605,Z1075,Z1075⟩,⟨(R Z2289 u106 106),Z6430,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3372,Z7421,Z3372,Z3372⟩,(R Z4821 u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5113 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1494 u94 94),Z5828,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2575 113),(R (R Z6706 u58 58) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3793⟩,⟨⟨(R u76 Z604 76),(R (R Z5362 u86 86) u126 126),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1812,(R (R Z6026 u58 58) u68 68),Z1812,Z1812⟩,⟨(R u88 Z2900 88),(R Z6911 u70 70),(R u88 Z2900 88),(R u88 Z2900 88)⟩,(R (R Z4276 u36 36) u86 86)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5518 u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z2131 u106 106),Z6202,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3238 63),Z7163,(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4680⟩,⟨⟨(R u88 Z1158 88),(R Z5668 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2348,Z6534,Z2348,Z2348⟩,⟨Z3495,(R Z7488 u58 58),Z3495,Z3495⟩,(R Z4852 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4857,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1181,(R Z5704 u126 126),Z1181,Z1181⟩,⟨Z2355,Z6548,Z2355,Z2355⟩,⟨Z3506,(R Z7626 u58 58),Z3506,Z3506⟩⟩,⟨⟨(R Z271 u38 38),Z5136,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u30 Z1501 30),(R Z5836 u126 126),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u49 Z2596 49),(R (R Z6714 u68 68) u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3811⟩,⟨⟨(R u76 Z614 76),(R Z5369 u86 86),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1846,(R Z6034 u70 70),Z1846,Z1846⟩,⟨(R u113 Z2943 113),(R (R Z6916 u58 58) u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4308 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5531 u90 90) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2138,Z6216,Z2138,Z2138⟩,⟨(R u127 Z3251 127),Z7173,(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4700⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4883 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1274,Z5738,Z1274,Z1274⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6590 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3632,(R (R Z7686 u58 58) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u40 Z366 40),(R Z5176 u106 106),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u30 Z1517 30),Z5858,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2700,(R Z6759 u68 68),Z2700,Z2700⟩,Z3874⟩,⟨⟨Z671,(R (R Z5398 u86 86) u106 106),Z671,Z671⟩,⟨(R u102 Z1900 102),(R Z6082 u70 70),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z3019 63),(R Z6973 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4444 u106 106)⟩,⟨⟨Z917,(R (R Z5549 u36 36) u90 90),Z917,Z917⟩,⟨Z2210,Z6276,Z2210,Z2210⟩,⟨(R u63 Z3270 63),(R Z7237 u58 58),(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4764⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4901,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1343,(R (R Z5768 u36 36) u106 106),Z1343,Z1343⟩,⟨(R u49 Z2517 49),Z6623,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3690,(R Z7815 u116 116),Z3690,Z3690⟩⟩,⟨⟨Z455,(R Z5315 u86 86),Z455,Z455⟩,⟨(R Z1655 u94 94),(R (R Z5956 u68 68) u70 70),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2764,(R Z6824 u68 68),Z2764,Z2764⟩,Z4004⟩,⟨⟨(R u15 Z735 15),(R (R Z5416 u86 86) u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1989,Z6124,Z1989,Z1989⟩,⟨Z3091,(R (R Z7030 u58 58) u70 70),Z3091,Z3091⟩,(R Z4560 u36 36)⟩,⟨⟨Z1023,(R Z5578 u90 90),Z1023,Z1023⟩,⟨Z2245,(R Z6340 u116 116),Z2245,Z2245⟩,⟨Z3322,(R Z7290 u116 116),Z3322,Z3322⟩,(R (R Z4798 u86 86) u126 126)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z5098,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u76 Z1426 76),(R Z5786 u36 36),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2540 113),Z6683,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3739⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5342 u36 36) u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u102 Z1751 102),(R Z5998 u68 68),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u127 Z2840 127),(R Z6889 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z4172⟩,⟨⟨(R u79 Z757 79),Z5496,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2083,Z6172,Z2083,Z2083⟩,⟨(R u63 Z3128 63),Z7108,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4638⟩,⟨⟨(R u30 Z1085 30),(R Z5634 u106 106),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2317,Z6444,Z2317,Z2317⟩,⟨Z3412,(R Z7450 u116 116),Z3412,Z3412⟩,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4862 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1217 88),(R (R Z5710 u36 36) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2364,(R Z6559 u116 116),Z2364,Z2364⟩,⟨Z3536,Z7647,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z320 15),(R Z5147 u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u30 Z1505 30),(R Z5843 u106 106),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u113 Z2632 113),(R (R (R Z6728 u68 68) u70 70) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3823⟩,⟨⟨(R u15 Z621 15),(R (R Z5374 u36 36) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6044 u70 70),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 Z2953 113),(R (R Z6931 u58 58) u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4322⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5536 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2145,(R Z6223 u116 116),Z2145,Z2145⟩,⟨(R u127 Z3255 127),(R Z7187 u58 58),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4716⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4887 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1286 u90 90),Z5743,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u40 Z2465 40),(R Z6597 u58 58),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3639,(R Z7758 u58 58),Z3639,Z3639⟩⟩,⟨⟨(R u1 Z414 1),Z5180,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5865 u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2727 113),(R Z6767 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3880⟩,⟨⟨(R u30 Z690 30),(R (R (R Z5402 u86 86) u106 106) u126 126),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u102 Z1955 102),(R (R Z6090 u70 70) u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z3037 63),(R (R Z6981 u58 58) u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4476 u36 36)⟩,⟨⟨(R Z941 u20 20),(R Z5563 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2217,(R Z6290 u58 58),Z2217,Z2217⟩,⟨(R u127 Z3295 127),Z7257,(R u127 Z3295 127),(R u127 Z3295 127)⟩,(R (R Z4785 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5075 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1371,(R (R Z5772 u36 36) u106 106),Z1371,Z1371⟩,⟨(R u113 Z2526 113),Z6656,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3703,(R (R Z7841 u58 58) u116 116),Z3703,Z3703⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z5327 u86 86) u90 90),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5964 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2777 u38 38),(R (R Z6847 u58 58) u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩,(R Z4024 u106 106)⟩,⟨⟨(R u79 Z744 79),(R Z5427 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2022,Z6140,Z2022,Z2022⟩,⟨Z3100,(R (R Z7036 u58 58) u70 70),Z3100,Z3100⟩,(R Z4574 u36 36)⟩,⟨⟨Z1038,(R (R Z5583 u90 90) u126 126),Z1038,Z1038⟩,⟨(R u76 Z2275 76),(R Z6348 u58 58),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3327,Z7305,Z3327,Z3327⟩,(R Z4813 u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5104 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5818 u106 106),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u49 Z2545 49),(R Z6688 u58 58),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3760⟩,⟨⟨(R u79 Z555 79),(R Z5350 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1789 u36 36),(R Z6012 u68 68),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2852 127),(R (R Z6900 u58 58) u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4254 u86 86)⟩,⟨⟨(R u15 Z766 15),(R Z5507 u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2096,Z6184,Z2096,Z2096⟩,⟨(R u127 Z3164 127),(R Z7117 u58 58),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4652 u106 106)⟩,⟨⟨Z1095,Z5648,Z1095,Z1095⟩,⟨Z2327,Z6456,Z2327,Z2327⟩,⟨Z3420,(R Z7465 u116 116),Z3420,Z3420⟩,Z4836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4867 u36 36) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1228 88),(R (R Z5716 u36 36) u126 126),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u102 Z2389 102),Z6564,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3553,(R Z7664 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5156 u36 36) u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u30 Z1509 30),(R Z5847 u106 106),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u113 Z2636 113),(R Z6736 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3858⟩,⟨⟨(R u79 Z646 79),(R (R Z5380 u36 36) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1886,(R Z6062 u70 70),Z1886,Z1886⟩,⟨Z2961,(R Z6937 u70 70),Z2961,Z2961⟩,Z4356⟩,⟨⟨Z881,(R Z5540 u90 90),Z881,Z881⟩,⟨Z2154,(R Z6230 u58 58),Z2154,Z2154⟩,⟨(R u127 Z3259 127),Z7198,(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4752 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4891,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1291,(R Z5749 u126 126),Z1291,Z1291⟩,⟨(R Z2502 u104 104),Z6608,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3645,(R (R Z7767 u58 58) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z437 65),Z5187,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5871 u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2738 113),(R (R Z6792 u58 58) u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3884⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5407 u86 86) u126 126),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6096 u70 70),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z3051 127),(R Z7001 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4504⟩,⟨⟨(R u84 Z951 84),(R (R Z5567 u90 90) u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2230,Z6310,Z2230,Z2230⟩,⟨(R u127 Z3299 127),(R Z7269 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩,(R (R Z4789 u36 36) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5081 u86 86) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1390,(R Z5776 u36 36),Z1390,Z1390⟩,⟨(R u113 Z2530 113),Z6668,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3713,(R Z7849 u116 116),Z3713,Z3713⟩⟩,⟨⟨Z484,(R (R Z5332 u86 86) u90 90),Z484,Z484⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5978 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2791 102),(R (R Z6873 u58 58) u68 68),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z4038⟩,⟨⟨(R u79 Z748 79),Z5443,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2028 u104 104),Z6156,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3113,(R Z7052 u58 58),Z3113,Z3113⟩,(R (R Z4588 u36 36) u126 126)⟩,⟨⟨(R Z1071 u86 86),(R Z5598 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u76 Z2286 76),Z6414,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3353,(R Z7361 u58 58),Z3353,Z3353⟩,(R Z4818 u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5110 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1452 30),(R (R Z5822 u106 106) u126 126),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2572 113),(R Z6700 u58 58),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3767⟩,⟨⟨(R u76 Z595 76),(R (R Z5356 u86 86) u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1799,(R (R Z6020 u68 68) u116 116),Z1799,Z1799⟩,⟨(R u40 Z2871 40),(R Z6907 u70 70),(R u40 Z2871 40),(R u40 Z2871 40)⟩,(R Z4267 u86 86)⟩,⟨⟨(R u79 Z786 79),(R (R Z5514 u90 90) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2122,Z6196,Z2122,Z2122⟩,⟨(R u30 Z3197 30),(R Z7149 u116 116),(R u30 Z3197 30),(R u30 Z3197 30)⟩,(R Z4664 u106 106)⟩,⟨⟨(R Z1154 u24 24),Z5658,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2344,(R Z6484 u116 116),Z2344,Z2344⟩,⟨Z3489,(R Z7485 u58 58),Z3489,Z3489⟩,(R Z4848 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1241,(R Z5731 u126 126),Z1241,Z1241⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6572,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3616,Z7680,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z346 79),(R Z5172 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u30 Z1513 30),Z5853,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6752 u68 68),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3864⟩,⟨⟨(R u79 Z657 79),(R Z5394 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1893 u38 38),(R Z6070 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z6945 u58 58) u70 70),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R Z4408 u90 90)⟩,⟨⟨(R Z887 u20 20),(R (R Z5545 u36 36) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2189,Z6256,Z2189,Z2189⟩,⟨(R u63 Z3265 63),Z7215,(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R Z4758 u36 36)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4895,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1299 30),(R Z5764 u36 36),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u49 Z2509 49),Z6616,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3663,(R Z7786 u58 58),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z447 65),(R Z5191 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1606,Z5907,Z1606,Z1606⟩,⟨(R u113 Z2745 113),(R (R Z6815 u68 68) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z3993 u90 90)⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z5412 u86 86),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),Z6102,(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,⟨(R u127 Z3062 127),(R (R Z7015 u58 58) u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4540⟩,⟨⟨(R u84 Z998 84),(R Z5573 u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2240,Z6330,Z2240,Z2240⟩,⟨Z3318,Z7283,Z3318,Z3318⟩,(R Z4794 u86 86)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z5085 u86 86),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1395,(R Z5781 u36 36),Z1395,Z1395⟩,⟨(R u113 Z2535 113),Z6674,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3722⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5338 u86 86) u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5990 u68 68),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),(R (R Z6881 u68 68) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4142⟩,⟨⟨(R u79 Z752 79),Z5451,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z2040 40),Z6164,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3122 u116 116),Z7070,(R Z3122 u116 116),(R Z3122 u116 116)⟩,Z4632⟩,⟨⟨(R u30 Z1081 30),(R Z5607 u126 126),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2295,Z6434,Z2295,Z2295⟩,⟨Z3373,(R Z7422 u58 58),Z3373,Z3373⟩,(R Z4822 u90 90)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z5114 u90 90) u126 126),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1495 u94 94),Z5829,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2576 113),(R (R Z6708 u58 58) u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3794⟩,⟨⟨(R u76 Z607 76),(R (R Z5363 u36 36) u86 86),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1813,(R (R Z6027 u58 58) u68 68),Z1813,Z1813⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6912 u70 70),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,(R (R Z4288 u86 86) u106 106)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5520 u90 90) u126 126),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z2133 u106 106),Z6203,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3247 63),(R Z7166 u58 58),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4684⟩,⟨⟨(R u88 Z1159 88),(R Z5669 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2349,Z6536,Z2349,Z2349⟩,⟨Z3496,Z7568,Z3496,Z3496⟩,Z4853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4858 u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5706 u126 126),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2358,Z6552,Z2358,Z2358⟩,⟨Z3517,(R Z7629 u58 58),Z3517,Z3517⟩⟩,⟨⟨(R Z272 u38 38),(R Z5137 u126 126),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u30 Z1502 30),(R Z5837 u126 126),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u49 Z2597 49),(R (R Z6716 u68 68) u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3813⟩,⟨⟨(R u76 (R Z615 u68 68) 76),(R Z5370 u86 86),(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6036 u70 70),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2946 113),(R Z6917 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4310 u86 86) u126 126)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5532 u36 36) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2140,Z6218,Z2140,Z2140⟩,⟨(R u127 Z3252 127),Z7178,(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4708 u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4884 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1282 u90 90),Z5739,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6592 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3633,(R Z7687 u58 58),Z3633,Z3633⟩⟩,⟨⟨(R u40 Z371 40),(R (R Z5177 u106 106) u126 126),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u30 Z1518 30),(R Z5859 u126 126),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u49 Z2706 49),(R (R Z6761 u68 68) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3875⟩,⟨⟨(R u30 Z683 30),(R (R Z5399 u86 86) u106 106),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u102 Z1901 102),(R Z6084 u70 70),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z3023 63),(R Z6974 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4456⟩,⟨⟨Z934,(R (R (R Z5550 u36 36) u90 90) u126 126),Z934,Z934⟩,⟨Z2211,Z6280,Z2211,Z2211⟩,⟨(R u63 Z3271 63),(R Z7254 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩,Z4765⟩⟩,⟨⟨⟨Z88,(R Z4902 u126 126),Z88,Z88⟩,⟨Z1356,(R (R Z5769 u36 36) u106 106),Z1356,Z1356⟩,⟨(R u49 Z2518 49),Z6624,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3691,(R (R Z7816 u58 58) u116 116),Z3691,Z3691⟩⟩,⟨⟨Z459,(R (R Z5317 u36 36) u86 86),Z459,Z459⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5958 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2766,(R (R Z6826 u68 68) u116 116),Z2766,Z2766⟩,Z4008⟩,⟨⟨(R u15 Z741 15),(R (R Z5417 u86 86) u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2015,Z6130,Z2015,Z2015⟩,⟨(R Z3092 u58 58),(R (R Z7033 u58 58) u70 70),(R Z3092 u58 58),(R Z3092 u58 58)⟩,(R (R Z4564 u36 36) u106 106)⟩,⟨⟨Z1025,(R (R Z5580 u90 90) u126 126),Z1025,Z1025⟩,⟨Z2248,Z6342,Z2248,Z2248⟩,⟨Z3324,(R (R Z7291 u58 58) u116 116),Z3324,Z3324⟩,(R Z4799 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z5099,(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5787 u36 36) u126 126),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2541,Z6684,Z2541,Z2541⟩,Z3756⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5344 u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1762 u106 106),(R Z6000 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2841 127),(R Z6891 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z4184⟩,⟨⟨(R u15 Z760 15),Z5504,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2084,Z6174,Z2084,Z2084⟩,⟨(R u63 Z3140 63),Z7109,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4640⟩,⟨⟨Z1086,(R Z5636 u106 106),Z1086,Z1086⟩,⟨Z2318,(R Z6446 u58 58),Z2318,Z2318⟩,⟨Z3413,Z7451,Z3413,Z3413⟩,(R Z4828 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4864 u36 36),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5713 u36 36),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2367,(R Z6560 u116 116),Z2367,Z2367⟩,⟨Z3540,(R Z7651 u58 58),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5150 u36 36) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u30 Z1506 30),(R Z5844 u106 106),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u113 Z2633 113),(R (R Z6729 u68 68) u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3827⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6050 u70 70),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2955 113),(R Z6933 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4326⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5537 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2147,(R Z6224 u116 116),Z2147,Z2147⟩,⟨(R u127 Z3256 127),Z7189,(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4720 u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4888 u106 106) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1287,(R Z5746 u126 126),Z1287,Z1287⟩,⟨Z2477,(R Z6598 u58 58),Z2477,Z2477⟩,⟨Z3641,(R Z7762 u58 58),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z415 1),Z5181,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5867 u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2731 113),(R (R Z6778 u58 58) u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3881⟩,⟨⟨(R u30 Z691 30),(R Z5404 u86 86),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u102 Z1956 102),(R (R Z6092 u70 70) u116 116),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z3045 127),(R Z6996 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4484⟩,⟨⟨(R u84 Z948 84),(R Z5564 u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2223,(R Z6292 u58 58),Z2223,Z2223⟩,⟨(R u127 Z3296 127),(R Z7262 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩,(R Z4786 u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5077 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1382,(R (R (R Z5773 u36 36) u106 106) u126 126),Z1382,Z1382⟩,⟨(R u113 Z2527 113),Z6660,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3707,(R Z7842 u58 58),Z3707,Z3707⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z5328 u86 86) u90 90),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5968 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2778 u38 38),(R (R Z6855 u58 58) u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z4028⟩,⟨⟨(R u79 Z745 79),Z5431,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2024 u104 104),Z6148,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3101,Z7040,Z3101,Z3101⟩,(R Z4576 u36 36)⟩,⟨⟨Z1048,(R Z5584 u90 90),Z1048,Z1048⟩,⟨Z2276,Z6404,Z2276,Z2276⟩,⟨Z3328,(R Z7331 u58 58),Z3328,Z3328⟩,(R Z4814 u90 90)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z5105 u36 36) u90 90),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u76 Z1439 76),(R Z5819 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2547 49),(R Z6690 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3762⟩,⟨⟨(R u79 Z556 79),(R (R Z5351 u86 86) u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1796,(R Z6014 u68 68),Z1796,Z1796⟩,⟨Z2855,(R Z6901 u70 70),Z2855,Z2855⟩,(R (R Z4259 u86 86) u90 90)⟩,⟨⟨(R u15 Z767 15),(R Z5509 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2102,Z6186,Z2102,Z2102⟩,⟨(R u127 Z3165 127),(R Z7134 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4656 u106 106)⟩,⟨⟨(R u30 Z1096 30),(R Z5649 u126 126),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2330,Z6460,Z2330,Z2330⟩,⟨Z3463,(R Z7467 u58 58),Z3463,Z3463⟩,Z4838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4876 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5725 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R Z2397 u106 106) u126 126),(R Z6565 u58 58),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3572,(R Z7677 u58 58),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z341 79),(R Z5165 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u30 Z1510 30),(R (R Z5849 u106 106) u126 126),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2645 u116 116),(R Z6738 u68 68),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3860⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5381 u36 36) u86 86) u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1887,(R Z6064 u70 70),Z1887,Z1887⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z6942 u70 70),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,Z4360⟩,⟨⟨Z882,(R (R Z5541 u90 90) u126 126),Z882,Z882⟩,⟨(R Z2157 u58 58),(R Z6232 u58 58),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u127 Z3260 127),(R Z7199 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4754 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4892,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1293 30),Z5750,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2503,Z6610,Z2503,Z2503⟩,⟨Z3649,(R Z7768 u58 58),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z440 65),Z5188,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5872 u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2739 113),(R Z6809 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3885⟩,⟨⟨(R Z719 u70 70),(R Z5408 u86 86),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R Z6098 u58 58) u70 70),(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨(R u127 Z3056 127),(R Z7007 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4510 u126 126)⟩,⟨⟨(R u84 Z952 84),(R (R Z5568 u90 90) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2236,Z6312,Z2236,Z2236⟩,⟨(R u127 Z3300 127),Z7270,(R u127 Z3300 127),(R u127 Z3300 127)⟩,(R Z4791 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5082 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1392,(R Z5777 u36 36),Z1392,Z1392⟩,⟨(R u113 Z2531 113),(R Z6669 u58 58),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3716,(R (R Z7850 u58 58) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R Z485 u12 12),(R (R (R Z5333 u86 86) u90 90) u106 106),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1712,(R Z5980 u68 68),Z1712,Z1712⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6874 u68 68),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,Z4044⟩,⟨⟨(R u79 Z749 79),(R Z5444 u36 36),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2029,(R Z6158 u116 116),Z2029,Z2029⟩,⟨(R Z3118 u116 116),Z7056,(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R Z4621 u106 106)⟩,⟨⟨(R Z1072 u86 86),(R Z5601 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u76 Z2287 76),Z6416,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3357,(R Z7387 u58 58),Z3357,Z3357⟩,(R (R Z4819 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5111 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1490,Z5824,Z1490,Z1490⟩,⟨(R u113 Z2573 113),(R Z6702 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3773⟩,⟨⟨(R u76 Z601 76),(R Z5359 u86 86),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1800,(R Z6022 u68 68),Z1800,Z1800⟩,⟨(R Z2881 u24 24),(R Z6908 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩,(R Z4270 u86 86)⟩,⟨⟨(R u79 Z787 79),(R Z5515 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2128,Z6198,Z2128,Z2128⟩,⟨(R Z3198 u58 58),(R Z7151 u58 58),(R Z3198 u58 58),(R Z3198 u58 58)⟩,(R (R Z4672 u106 106) u126 126)⟩,⟨⟨Z1155,Z5659,Z1155,Z1155⟩,⟨Z2345,Z6488,Z2345,Z2345⟩,⟨Z3491,(R Z7486 u116 116),Z3491,Z3491⟩,(R Z4849 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1247,(R Z5734 u106 106),Z1247,Z1247⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6580,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3618,(R Z7681 u58 58),Z3618,Z3618⟩⟩,⟨⟨Z349,(R Z5173 u106 106),Z349,Z349⟩,⟨(R u30 Z1514 30),Z5855,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6754 u68 68),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3866⟩,⟨⟨(R u79 Z658 79),(R Z5395 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1894 u38 38),(R Z6072 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),(R Z6969 u70 70),(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩,(R Z4410 u90 90)⟩,⟨⟨(R Z888 u20 20),(R (R Z5546 u36 36) u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2191,Z6260,Z2191,Z2191⟩,⟨(R u63 Z3266 63),Z7225,(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4760⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4897 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1300 30),(R Z5765 u36 36),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u49 Z2510 49),(R Z6618 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3665,(R Z7793 u58 58),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z449 65),(R Z5192 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1631 u24 24),Z5918,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2750,(R (R Z6817 u58 58) u68 68),Z2750,Z2750⟩,(R Z3994 u90 90)⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5413 u86 86),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1977,Z6104,Z1977,Z1977⟩,⟨(R u127 Z3063 127),(R (R Z7026 u58 58) u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4544⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z5574 u90 90),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2241,Z6334,Z2241,Z2241⟩,⟨Z3319,Z7285,Z3319,Z3319⟩,(R Z4795 u86 86)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5086 u86 86),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1398,(R Z5783 u36 36),Z1398,Z1398⟩,⟨(R u113 Z2536 113),Z6676,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3733⟩,⟨⟨(R u15 Z530 15),(R (R (R Z5339 u86 86) u90 90) u126 126),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1736 u36 36),(R Z5992 u68 68),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2826 63),(R (R (R Z6882 u58 58) u68 68) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4146⟩,⟨⟨(R u79 Z753 79),(R Z5453 u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z2050 40),(R Z6166 u58 58),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z3123 u116 116),(R Z7079 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩,Z4634⟩,⟨⟨Z1082,(R Z5614 u36 36),Z1082,Z1082⟩,⟨Z2300,Z6436,Z2300,Z2300⟩,⟨Z3375,Z7429,Z3375,Z3375⟩,(R Z4823 u90 90)⟩⟩,⟨⟨⟨Z261,Z5124,Z261,Z261⟩,⟨(R Z1496 u94 94),Z5833,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2577 113),(R Z6710 u58 58),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3799⟩,⟨⟨(R u76 Z610 76),(R Z5365 u86 86),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1814,(R (R Z6028 u58 58) u68 68),Z1814,Z1814⟩,⟨Z2912,(R Z6913 u70 70),Z2912,Z2912⟩,(R Z4292 u86 86)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5521 u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z2134 u106 106),Z6204,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3248 127),(R Z7169 u58 58),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4692 u126 126)⟩,⟨⟨(R u88 Z1161 88),Z5693,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2351,Z6538,Z2351,Z2351⟩,⟨Z3498,(R Z7577 u58 58),Z3498,Z3498⟩,Z4854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4860 u36 36),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5707 u126 126),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2360,Z6556,Z2360,Z2360⟩,⟨Z3521,(R Z7630 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R Z273 u38 38),(R Z5138 u36 36),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u30 Z1503 30),(R Z5838 u106 106),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 Z2598 49),(R (R Z6719 u68 68) u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3816⟩,⟨⟨(R u76 (R Z616 u68 68) 76),(R Z5371 u86 86),(R u76 (R Z616 u68 68) 76),(R u76 (R Z616 u68 68) 76)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6040 u70 70),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2947 113),(R Z6920 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4314 u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5534 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2141,Z6220,Z2141,Z2141⟩,⟨(R u127 Z3253 127),(R Z7185 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4710⟩⟩,⟨⟨⟨Z35,(R Z4885 u106 106),Z35,Z35⟩,⟨(R Z1283 u90 90),Z5741,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6594,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3635,(R Z7740 u58 58),Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z5178,(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨(R u30 Z1519 30),Z5863,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 Z2707 49),(R Z6762 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3876⟩,⟨⟨(R u30 Z688 30),(R (R Z5400 u86 86) u106 106),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1911,(R Z6086 u70 70),Z1911,Z1911⟩,⟨(R u63 Z3024 63),(R Z6977 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4460⟩,⟨⟨Z935,(R (R Z5559 u90 90) u106 106),Z935,Z935⟩,⟨Z2212,(R Z6284 u116 116),Z2212,Z2212⟩,⟨(R u63 Z3272 63),Z7255,(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R Z4767 u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4903 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1366,(R (R Z5770 u36 36) u106 106),Z1366,Z1366⟩,⟨(R u49 Z2524 49),(R Z6628 u58 58),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3696,(R Z7836 u58 58),Z3696,Z3696⟩⟩,⟨⟨Z469,(R Z5323 u86 86),Z469,Z469⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5960 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2768,(R Z6827 u68 68),Z2768,Z2768⟩,(R Z4012 u36 36)⟩,⟨⟨(R u79 Z742 79),(R Z5419 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2016,Z6132,Z2016,Z2016⟩,⟨(R Z3094 u58 58),(R (R Z7034 u70 70) u116 116),(R Z3094 u58 58),(R Z3094 u58 58)⟩,(R Z4568 u36 36)⟩,⟨⟨Z1027,(R Z5581 u90 90),Z1027,Z1027⟩,⟨Z2254,Z6344,Z2254,Z2254⟩,⟨Z3325,(R Z7292 u58 58),Z3325,Z3325⟩,Z4802⟩⟩,⟨⟨⟨Z194,(R Z5102 u90 90),Z194,Z194⟩,⟨(R u84 Z1429 84),(R (R Z5788 u36 36) u126 126),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2542 49),(R Z6685 u58 58),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3758⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5348 u86 86),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1765,(R Z6008 u68 68),Z1765,Z1765⟩,⟨(R u127 Z2846 127),(R Z6896 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4186 u126 126)⟩,⟨⟨(R u15 Z761 15),(R Z5505 u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2086,Z6176,Z2086,Z2086⟩,⟨(R u127 Z3162 127),(R Z7115 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4644⟩,⟨⟨(R u30 Z1093 30),Z5639,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2319,(R Z6448 u58 58),Z2319,Z2319⟩,⟨Z3417,(R Z7452 u58 58),Z3417,Z3417⟩,(R Z4831 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4865 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5714 u36 36),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u102 Z2376 102),Z6562,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3542,(R Z7659 u58 58),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z331 79),(R Z5153 u36 36),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u30 Z1507 30),(R Z5845 u106 106),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u113 Z2634 113),(R (R (R Z6730 u58 58) u68 68) u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3830⟩,⟨⟨(R u15 Z634 15),(R (R Z5378 u36 36) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6054 u70 70),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2956 113),(R Z6934 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4340⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5538 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2149,Z6226,Z2149,Z2149⟩,⟨(R u127 Z3257 127),Z7192,(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4724⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4889,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u30 Z1289 30),Z5747,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2492,(R Z6600 u58 58),Z2492,Z2492⟩,⟨Z3642,(R Z7765 u58 58),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z426 1),Z5183,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5869,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2732 113),(R Z6781 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3882⟩,⟨⟨Z704,(R Z5405 u86 86),Z704,Z704⟩,⟨(R u102 Z1958 102),(R Z6094 u70 70),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z3049 127),(R Z6999 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4496⟩,⟨⟨(R u84 Z949 84),(R (R Z5565 u90 90) u126 126),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2224,Z6298,Z2224,Z2224⟩,⟨(R u127 Z3297 127),Z7263,(R u127 Z3297 127),(R u127 Z3297 127)⟩,(R Z4787 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5078 u36 36) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1388,(R Z5774 u36 36),Z1388,Z1388⟩,⟨(R u113 Z2528 113),(R Z6664 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3708,(R Z7845 u58 58),Z3708,Z3708⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z5329 u86 86) u90 90),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5970 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2779 u38 38),(R (R Z6860 u68 68) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z4032⟩,⟨⟨(R u79 Z746 79),Z5432,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2025 u104 104),Z6150,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3109,Z7041,Z3109,Z3109⟩,(R Z4580 u36 36)⟩,⟨⟨Z1063,(R (R Z5585 u90 90) u126 126),Z1063,Z1063⟩,⟨(R u76 Z2277 76),Z6410,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3351,Z7338,Z3351,Z3351⟩,(R Z4815 u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5107 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5820 u106 106),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u49 Z2548 49),(R Z6692 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3763⟩,⟨⟨(R u79 Z557 79),(R Z5352 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1797,(R Z6016 u68 68),Z1797,Z1797⟩,⟨Z2859,(R Z6902 u70 70),Z2859,Z2859⟩,(R Z4263 u86 86)⟩,⟨⟨(R u15 Z768 15),(R Z5510 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2107,Z6188,Z2107,Z2107⟩,⟨(R u127 Z3166 127),(R Z7136 u58 58),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4658 u106 106)⟩,⟨⟨Z1129,Z5650,Z1129,Z1129⟩,⟨Z2342,Z6464,Z2342,Z2342⟩,⟨Z3465,Z7479,Z3465,Z3465⟩,(R Z4842 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1236,Z5728,Z1236,Z1236⟩,⟨Z2401,(R Z6566 u58 58),Z2401,Z2401⟩,⟨Z3578,Z7678,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z343 79),Z5168,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u30 Z1511 30),(R (R Z5851 u106 106) u126 126),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2658,(R (R Z6747 u58 58) u68 68),Z2658,Z2658⟩,Z3861⟩,⟨⟨(R u79 Z648 79),(R (R Z5390 u86 86) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1891,(R Z6066 u70 70),Z1891,Z1891⟩,⟨(R (R Z3013 u90 90) u126 126),(R (R Z6943 u70 70) u116 116),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,(R (R Z4384 u36 36) u90 90)⟩,⟨⟨(R Z885 u20 20),(R (R Z5543 u36 36) u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2159 u58 58),Z6244,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u127 Z3261 127),Z7200,(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4756⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4893 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u30 Z1294 30),(R Z5752 u126 126),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2504 u104 104),Z6612,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3651,Z7774,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z441 65),(R Z5189 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5890,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2743 113),(R Z6812 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3886⟩,⟨⟨(R Z720 u94 94),(R Z5409 u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R Z6099 u58 58) u70 70),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u127 Z3057 127),(R (R Z7008 u58 58) u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4512 u126 126)⟩,⟨⟨Z969,(R (R Z5569 u90 90) u106 106),Z969,Z969⟩,⟨Z2237,Z6314,Z2237,Z2237⟩,⟨(R Z3316 u126 126),(R Z7271 u58 58),(R Z3316 u126 126),(R Z3316 u126 126)⟩,(R (R Z4792 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5083 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1393,(R Z5779 u36 36),Z1393,Z1393⟩,⟨(R u113 Z2533 113),(R Z6670 u58 58),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3718,(R (R Z7852 u58 58) u116 116),Z3718,Z3718⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z5336 u86 86) u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5982 u68 68),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2806,(R (R Z6877 u58 58) u68 68),Z2806,Z2806⟩,(R Z4126 u86 86)⟩,⟨⟨(R u79 Z750 79),(R Z5447 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z2038 40),(R Z6160 u116 116),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z3119 u116 116),Z7058,(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4624 u106 106)⟩,⟨⟨(R Z1074 u86 86),Z5604,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u76 Z2288 76),Z6418,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3359,(R Z7395 u116 116),Z3359,Z3359⟩,(R Z4820 u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5112 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1491,Z5825,Z1491,Z1491⟩,⟨(R u113 Z2574 113),(R Z6704 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3774⟩,⟨⟨(R u76 Z603 76),(R Z5360 u86 86),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1808,(R Z6024 u68 68),Z1808,Z1808⟩,⟨(R u88 Z2889 88),(R Z6909 u70 70),(R u88 Z2889 88),(R u88 Z2889 88)⟩,(R Z4272 u86 86)⟩,⟨⟨(R u79 Z788 79),(R Z5517 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2130 u106 106),Z6200,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3237 63),(R Z7162 u58 58),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4676⟩,⟨⟨(R u88 Z1156 88),(R Z5662 u126 126),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2347,(R Z6492 u58 58),Z2347,Z2347⟩,⟨Z3493,(R (R Z7487 u58 58) u116 116),Z3493,Z3493⟩,Z4851⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1248,(R Z5736 u106 106),Z1248,Z1248⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6584,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3619,(R Z7684 u58 58),Z3619,Z3619⟩⟩,⟨⟨Z353,(R Z5174 u106 106),Z353,Z353⟩,⟨(R u30 Z1515 30),(R Z5856 u126 126),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6755 u68 68),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3868⟩,⟨⟨(R u79 Z659 79),(R (R Z5396 u86 86) u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1896 u38 38),(R Z6078 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R Z6970 u58 58) u70 70),(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩,(R (R Z4420 u90 90) u126 126)⟩,⟨⟨Z889,(R (R Z5547 u36 36) u90 90),Z889,Z889⟩,⟨Z2203,Z6264,Z2203,Z2203⟩,⟨(R u63 Z3267 63),(R Z7226 u58 58),(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4899,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1302,(R Z5766 u36 36),Z1302,Z1302⟩,⟨(R u49 Z2514 49),(R Z6619 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3668,(R Z7794 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5313 u86 86) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u88 Z1650 88),(R Z5942 u116 116),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2753,(R Z6819 u68 68),Z2753,Z2753⟩,(R Z3995 u90 90)⟩,⟨⟨(R u15 Z727 15),(R (R Z5414 u86 86) u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 Z1978 40),Z6108,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3068,(R Z7027 u70 70),Z3068,Z3068⟩,(R Z4550 u126 126)⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R (R Z5576 u90 90) u126 126),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2242,Z6336,Z2242,Z2242⟩,⟨Z3320,(R Z7286 u58 58),Z3320,Z3320⟩,(R Z4796 u86 86)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5087 u86 86) u126 126),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1401,(R Z5784 u36 36),Z1401,Z1401⟩,⟨(R u113 Z2537 113),(R Z6680 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3735⟩,⟨⟨(R u15 Z531 15),(R Z5340 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1737 u38 38),(R Z5994 u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2834 127),(R (R Z6883 u58 58) u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z4148⟩,⟨⟨(R u79 Z754 79),(R Z5454 u36 36),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z6168 u58 58),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z3124,(R Z7081 u58 58),Z3124,Z3124⟩,Z4636⟩,⟨⟨Z1083,(R Z5615 u36 36),Z1083,Z1083⟩,⟨Z2312,(R Z6438 u116 116),Z2312,Z2312⟩,⟨Z3378,(R Z7431 u116 116),Z3378,Z3378⟩,(R Z4824 u90 90)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5127,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1497 u94 94),(R Z5834 u126 126),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2593 u116 116),(R Z6712 u58 58),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3800⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R (R Z5366 u86 86) u106 106),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1815,(R Z6030 u70 70),Z1815,Z1815⟩,⟨(R u49 Z2932 49),(R (R Z6914 u70 70) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4296 u86 86)⟩,⟨⟨(R u79 Z794 79),(R (R Z5525 u90 90) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2135,Z6212,Z2135,Z2135⟩,⟨(R u127 Z3249 127),(R (R Z7171 u58 58) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4694⟩,⟨⟨Z1167,Z5694,Z1167,Z1167⟩,⟨Z2352,Z6539,Z2352,Z2352⟩,⟨Z3500,(R Z7596 u58 58),Z3500,Z3500⟩,Z4855⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22588 ok22588)
