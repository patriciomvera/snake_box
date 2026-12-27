import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s36211 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375389) (lf 15570206824) (lf 90117)) (node (lf 1564827) (lf 954876381639639118) (lf 1564827) (lf 1564827)) (node (lf 118211393151111) (lf 113262583201856) (lf 118211393151111) (lf 118211393151111)) (node (lf 1597603) (lf 91268592222216) (lf 1597603) (lf 1597603))) (node (node (lf 756683911430455428) (lf 3293515) (lf 936856482417868868) (lf 756683911430455428)) (node (lf 127554691580040) (lf 1080949679992307736) (lf 127554691580040) (lf 127554691580040)) (node (lf 1712209) (lf 1080983764853276748) (lf 1712209) (lf 1712209)) (node (lf 68727060930661) (lf 6789203536828359393292) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 114908697043081) (lf 3449251) (lf 114908697043081) (lf 114908697043081)) (node (lf 499733) (lf 8264925057125391384604) (lf 499733) (lf 499733)) (node (lf 121510330785989) (lf 1004406080929234964) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986896951) (lf 8560090972305744085012) (lf 7986896951) (lf 7986896951))) (node (node (lf 6107144219) (lf 1080953531236483100) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 138549740404776) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057741) (lf 1004413780195098684) (lf 68725987057741) (lf 68725987057741)) (node (lf 115457138689183988937637950) (lf 11409457194) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335443) (lf 3326245) (lf 990889782341763122) (lf 1335443)) (node (lf 4362346513) (lf 1135039058432458864) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385788735498) (lf 8043735284817523802176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129757943210180) (lf 127552476479496) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 13624270987) (lf 3178841) (lf 945866980207509578) (lf 13624270987)) (node (lf 15906201741) (lf 100060658843672) (lf 15906201741) (lf 15906201741)) (node (lf 132506252353681) (lf 9298167937122211463254) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194347) (lf 8560136003903971360780) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 92369916026920) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 10469605404) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1004410480183771174) (lf 135804116164807) (lf 135804116164807)) (node (lf 16510681272) (lf 8707745989688981749780) (lf 16510681272) (lf 16510681272))) (node (node (lf 51129237069837) (lf 100066497495094) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472861) (lf 7822239238048180518958) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103322218709) (lf 1062957271447494724) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105473) (lf 108863999754296) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 8707773031077955321912) (lf 10000375941)) (node (lf 30239724216359) (lf 8264925050528321617936) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 117661569302606) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 945830696323792904) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720901) (lf 3440993) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971431) (lf 14362001432) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211795902611) (lf 1004410478170505224) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132323209296) (lf 8117504218126684389388) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 117108525670547) (lf 954870333050617872) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543129) (lf 8043735265026314502172) (lf 4362543129) (lf 4362543129)) (node (lf 67626206978123) (lf 13154902084) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250171) (lf 990873289667346452) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730843) (lf 107215269232704) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705568800) (lf 981880382318805038) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1827035) (lf 1062963868517261392) (lf 1827035) (lf 1827035)) (node (lf 17248821441) (lf 108864805060676) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 8117504244514963456060) (lf 11208417415)) (node (lf 2751782921) (lf 119856431841296) (lf 2751782921) (lf 2751782921)) (node (lf 44535523139655) (lf 138553095848026) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742795) (lf 91268860657676) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706439) (lf 3260781) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376620322978) (lf 1080980466318344216) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7852433491) (lf 936825694683004940) (lf 7852433491) (lf 7852433491)) (node (lf 7852679251) (lf 103364025614356) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429642899) (lf 117660831105048) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648923) (lf 7084387486198430908456) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 1564788) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224522429) (lf 7231952430489609371686) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8117414157133615890572) (lf 14631329882) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 8855401025763917086774) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 7231754255613330292744) (lf 942183) (lf 942183)) (node (lf 3195149) (lf 127556905664586) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 8117396152626348228658) (lf 1106053)) (node (lf 1826967) (lf 1135020366734786638) (lf 1826967) (lf 1826967)) (node (lf 1035945575395639430) (lf 123158187999296) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 8560036922513145774088) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3408207) (lf 8560280149878373056580) (lf 1138699)) (node (lf 58827831894059) (lf 92364077334552) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192783) (lf 9298113889528636407886) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788191944845590604) (lf 801717707270930444) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7674566190327676371080) (lf 3391869) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1499191) (lf 8855256896282189807644) (lf 1499191) (lf 1499191)) (node (lf 120960574963908) (lf 1004411578487455764) (lf 120960574963908) (lf 120960574963908)) (node (lf 2023639) (lf 7674674278363839266836) (lf 2023639) (lf 2023639))) (node (node (lf 10537361555) (lf 864783498371137576) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 981877083783921704) (lf 68723570860061) (lf 68723570860061)) (node (lf 51132995575837) (lf 1062952873400983612) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105567) (lf 101167015591986) (lf 2105567) (lf 2105567)))) (node (node (node (lf 872488965) (lf 3309863) (lf 7674692312553558081592) (lf 872488965)) (node (lf 12953329821) (lf 79169937670160) (lf 12953329821) (lf 12953329821)) (node (lf 129207314768011) (lf 8855419045659984740416) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449927751) (lf 7231952413996934955016) (lf 7449927751) (lf 7449927751))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 8560280156475442823248) (lf 7453250302387237781643)) (node (lf 15839084684) (lf 12482723864) (lf 15839084684) (lf 15839084684)) (node (lf 1080987069898670224) (lf 122606687084582) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040943823) (lf 7674728317161321299980) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 131952334995523) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 119857237147676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 11409285162) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615723) (lf 8707754996888236507156) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569869) (lf 1008906383028650038) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 105564793733166) (lf 516155) (lf 516155)) (node (lf 1135030266232520916) (lf 990900776048754758) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8657969249) (lf 120958627840056) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1105927) (lf 3391803) (lf 990893080876646456) (lf 1105927)) (node (lf 96218610196615) (lf 102264245534736) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132727140421) (lf 138552290541646) (lf 51132727140421) (lf 51132727140421)) (node (lf 1621357445551800420) (lf 6272559594774731063308) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 702640716170477700) (lf 3539297) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260774) (lf 16912449560) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361377491) (lf 990866691188293640) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192074449) (lf 945832895347048460) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 116558702747794) (lf 1080953530431176720) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953526455) (lf 8043744272225569259548) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357895706) (lf 14966931530) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732019293) (lf 97867675353126) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 103914654638221) (lf 1008911880586788928) (lf 103914654638221) (lf 103914654638221)) (node (lf 1153027620231151800) (lf 9298113871936450363438) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510321745) (lf 1044950569250971730) (lf 6510321745) (lf 6510321745)) (node (lf 3219847) (lf 120959433146436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3293509) (lf 990895279899902012) (lf 1122313)) (node (lf 57727112241161) (lf 981863889644388368) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858300615) (lf 954876376337989708) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846266603) (lf 97865930522636) (lf 16846266603) (lf 16846266603))) (node (node (lf 18143082815497) (lf 3375473) (lf 18143082815497) (lf 18143082815497)) (node (lf 466995) (lf 1080987063388209176) (lf 466995) (lf 466995)) (node (lf 46734814781461) (lf 1044940126306500620) (lf 46734814781461) (lf 46734814781461)) (node (lf 7718199347) (lf 114359142055956) (lf 7718199347) (lf 7718199347))) (node (node (lf 963870385950048390) (lf 756694358065217564) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001394393243) (lf 105564391079976) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555817037) (lf 1004410480989077554) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153060609606779068) (lf 8560226090190170095654) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 221207) (lf 16107724912) (lf 221207) (lf 221207)) (node (lf 97926681115943859833552900) (lf 8265006138411358617658) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 630578722407284744) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 120960238452816) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 7674692309255023198258) (lf 1597573)) (node (lf 1318945) (lf 1008923977362178134) (lf 1318945) (lf 1318945)) (node (lf 58829174317131) (lf 954868679756578880) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315693637) (lf 101164197019656) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033271307) (lf 3211601) (lf 1044942873474957380) (lf 5033271307)) (node (lf 11745452171) (lf 1080956277062172696) (lf 11745452171) (lf 11745452171)) (node (lf 53331750395921) (lf 8265123246295321624660) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175177957) (lf 7674674273965792755724) (lf 16175177957) (lf 16175177957))) (node (node (lf 936836693155217544) (lf 3506557) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 65424633159703) (lf 9297996768450533867548) (lf 65424633159703) (lf 65424633159703)) (node (lf 990909030104334484) (lf 945837291984273428) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781975) (lf 7231970434992514236436) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 981877088682983464) (lf 12550627475) (lf 12550627475)) (node (lf 8389107741) (lf 7896161319033439420456) (lf 8389107741) (lf 8389107741)) (node (lf 105181121531399715726983196) (lf 909834883244310596) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2056415) (lf 114361155321906) (lf 2056415) (lf 2056415)))) (node (node (node (lf 106501) (lf 3244331) (lf 7674728341350577111096) (lf 106501)) (node (lf 15101075617) (lf 8264843985735028801552) (lf 15101075617) (lf 15101075617)) (node (lf 1053962173196812426) (lf 13825065036) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040927463) (lf 8117414143935113560072) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3539291) (lf 1044950570056351826) (lf 42333143965709)) (node (lf 1433647) (lf 105558217064472) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 1004384089891045384) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 8707745985290935238668) (lf 16040714415) (lf 16040714415))) (node (node (lf 1220629) (lf 819744752043212816) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 927827290380402716) (lf 1515577) (lf 1515577)) (node (lf 5839167513) (lf 1062942977796333610) (lf 5839167513) (lf 5839167513)) (node (lf 8255135803) (lf 8707773011286746021908) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280076) (lf 102265520750650) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 9298023799943902789678) (lf 1564859) (lf 1564859)) (node (lf 1135028616763703452) (lf 945866978798223434) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050865) (lf 107764756545596) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 7674728343549600366652) (lf 2617434119)) (node (lf 127005875364007) (lf 8043645186436697161744) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140365) (lf 131955623329876) (lf 51132727140365) (lf 51132727140365)) (node (lf 1621357445551783976) (lf 7231790286609372577804) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 5301985295) (lf 3309923) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 119852807847960) (lf 1466419) (lf 1466419)) (node (lf 8929206034056162730178) (lf 1004400582834143244) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 141303419314385) (lf 8707908114877520871436) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1237015) (lf 100066497314840) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9298140883638609985564) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 14093639762) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658288700) (lf 108862791794726) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572181645) (lf 1597516) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 7822284278442500816950) (lf 565315) (lf 565315)) (node (lf 1153045214564942032) (lf 1062970465587028060) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293443) (lf 114362497499206) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79790579942186610048679940) (lf 3227975) (lf 7674755369545411149892) (lf 79790579942186610048679940)) (node (lf 57728185999369) (lf 756690501989793816) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858267791) (lf 981901273039798348) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943787) (lf 108861046964236) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389073414974177288) (lf 3506545) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 958515) (lf 756690504405811228) (lf 958515) (lf 958515)) (node (lf 6241820693) (lf 1062972117002059788) (lf 6241820693) (lf 6241820693)) (node (lf 16846315699) (lf 129752305074196) (lf 16846315699) (lf 16846315699))) (node (node (lf 3825410069) (lf 10940022812) (lf 3825410069) (lf 3825410069)) (node (lf 138001260044443) (lf 9298023796645367906344) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718605909) (lf 1004418177570586674) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056891) (lf 1062940779310055462) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 113260637044812) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125357547602052) (lf 131953878499386) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990887) (lf 6567707497755597504520) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 120960372670546) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 882803391284674610) (lf 1597575)) (node (lf 6509830173) (lf 1080983768276009050) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385855918146) (lf 1080969471202000960) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 827461) (lf 111059801817096) (lf 827461) (lf 827461))) (node (node (lf 10403029131) (lf 3195219) (lf 1044943972986585158) (lf 10403029131)) (node (lf 15771984011) (lf 1008901980485435416) (lf 15771984011) (lf 15771984011)) (node (lf 12396716465226540220432) (lf 8265123247394833252438) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1957999) (lf 828739305035202572) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 3408255) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957927) (lf 8043645193033766928412) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151127) (lf 1062930883168428052) (lf 5839151127) (lf 5839151127)) (node (lf 17248886969) (lf 7674728321559367811092) (lf 17248886969) (lf 17248886969))) (node (node (lf 14698373275) (lf 13087653934) (lf 14698373275) (lf 14698373275)) (node (lf 16980091067) (lf 8265105207707556298792) (lf 16980091067) (lf 16980091067)) (node (lf 123709890977949) (lf 945863680263340100) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 129754318340146) (lf 2023615) (lf 2023615)))) (node (node (node (lf 565253) (lf 3457327) (lf 8707746009480191049784) (lf 565253)) (node (lf 1466531) (lf 8855193839290336739344) (lf 1466531) (lf 1466531)) (node (lf 59928820162635) (lf 15033172044) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911047) (lf 8117450172732132589576) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797112474236461060) (lf 3342685) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11142328850567594852366) (lf 1135012667535654936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020455122562727954) (lf 1004400582565707784) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129722695761) (lf 7748542315054057996300) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5704458261) (lf 13087408144) (lf 5704458261) (lf 5704458261)) (node (lf 35737953558569) (lf 1008892084881031196) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549291054145634328) (lf 12819300408) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980598971) (lf 8707800032884510294036) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186389) (lf 1080966176089964602) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806208975238779568160) (lf 123156980039726) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 778331) (lf 1062972121162809418) (lf 778331) (lf 778331)) (node (lf 2105569) (lf 120958896275516) (lf 2105569) (lf 2105569)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 882808888842813500) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 9664299024) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551661581) (lf 131955757547606) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241449) (lf 8117234002149041668108) (lf 15638241449) (lf 15638241449))) (node (node (lf 13892722831) (lf 3309929) (lf 13892722831) (lf 13892722831)) (node (lf 133603213631667) (lf 954876376337989656) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 1004410478438940684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011731837136) (lf 8707610881700160389140) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5838675991) (lf 10939367448) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665770) (lf 7822203205952626606120) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003407855771) (lf 14967079004) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067180221) (lf 127554489745446) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117288054694580748428) (lf 14228676692) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 123157516910646) (lf 1614019) (lf 1614019)) (node (lf 1153045214564843680) (lf 6124949611188743929864) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211529) (lf 129755660517446) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92918464454791) (lf 3162443) (lf 909834884653596740) (lf 92918464454791)) (node (lf 128104447402121) (lf 864776894657298456) (lf 128104447402121) (lf 128104447402121)) (node (lf 8191291231262545068174) (lf 981902372551442508) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224444023324234301610) (lf 120955675049996) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724190736521) (lf 3277173) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852236857) (lf 9297915703657241051164) (lf 7852236857) (lf 7852236857)) (node (lf 64327672045637) (lf 12819005460) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566549) (lf 7231925398996240449556) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269787) (lf 954852741669879836) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 117659019165736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605853) (lf 1062950674377728056) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 114360618450986) (lf 1007735) (lf 1007735))) (node (node (lf 1564833) (lf 119857706909772) (lf 1564833) (lf 1564833)) (node (lf 12027664488512300269574) (lf 8265096210403906191418) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925315) (lf 7674512142180183867400) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 127558113624156) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90119) (lf 3391773) (lf 15838642284) (lf 90119)) (node (lf 1826971) (lf 981897979403911246) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442498) (lf 116561118134336) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8929278100447367282850) (lf 6789149491433807593480) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92368171745412) (lf 3342667) (lf 8117513256112264724548) (lf 92368171745412)) (node (lf 127555698237576) (lf 1134992876326060056) (lf 127555698237576) (lf 127555698237576)) (node (lf 53331750412365) (lf 1135026961187029068) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930637) (lf 6936777489418304241676) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114909770817677) (lf 3187075) (lf 114909770817677) (lf 114909770817677)) (node (lf 958525) (lf 8855220867485170778140) (lf 958525) (lf 958525)) (node (lf 121510330785941) (lf 882786897200971796) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986667575) (lf 8707664924895688933396) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959644179) (lf 1134996726765027356) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311931) (lf 927833887450169384) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555702301) (lf 936852082962071612) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105595) (lf 7231952432688632627242) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597587) (lf 3162407) (lf 1044932977870307378) (lf 1597587)) (node (lf 6509830161) (lf 702640708586242064) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 8265096213702441074752) (lf 129207314800843) (lf 129207314800843)) (node (lf 1892455) (lf 129751499767816) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3211609) (lf 8707854105766852788298) (lf 11476885643)) (node (lf 15906349197) (lf 954863182198259736) (lf 15906349197) (lf 15906349197)) (node (lf 131956429430990) (lf 9298239994716249522262) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194343) (lf 8707709956493916209164) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 102265520676922) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 113260167282716) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 1004411579695415334) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999036600) (lf 882786898610257940) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 33537050976269) (lf 927841589735833654) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 7084387489496965791790) (lf 16980091037) (lf 16980091037)) (node (lf 123709890928797) (lf 1062972120760156228) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067569) (lf 111063023042616) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 936849885348102200) (lf 13221601413)) (node (lf 25841275035655) (lf 8855220860888101011472) (lf 25841275035655) (lf 25841275035655)) (node (lf 59929625469003) (lf 119860592590926) (lf 59929625469003) (lf 59929625469003)) (node (lf 9076870068535266164902) (lf 8707854069482969071624) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731940485) (lf 3473761) (lf 9731940485) (lf 9731940485)) (node (lf 131403384971407) (lf 14630469656) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361361107) (lf 1004411577682149384) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132188991568) (lf 8560226075896518934540) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 117108525670533) (lf 963859940119330832) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825541145) (lf 8265096193911231774748) (lf 3825541145) (lf 3825541145)) (node (lf 51133398212635) (lf 13154115652) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846119099) (lf 1044916485195890708) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521223348365) (lf 927847087293972544) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557171361) (lf 1008901980485681198) (lf 106115557171361) (lf 106115557171361)) (node (lf 1827031) (lf 1062972121565462608) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 111063828348996) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 8707800054874742849596) (lf 13355901063)) (node (lf 7046766631) (lf 123154966773776) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465358) (lf 131956428636256) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742763) (lf 6789149493632830849036) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892968591) (lf 3309933) (lf 13892968591) (lf 13892968591)) (node (lf 1089971177395601554) (lf 1135023662652096536) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5704933397) (lf 1004417075508805644) (lf 5704933397) (lf 5704933397)) (node (lf 7852679219) (lf 107762072190996) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159239) (lf 123156241842200) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 102265856147496) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956382669815962) (lf 950367) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104127525053) (lf 8560118003799113007142) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 270363) (lf 15033720928) (lf 270363) (lf 270363)) (node (lf 11953940565911115702338) (lf 105565599039546) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 13060808272824844976194) (lf 8117197971152999383048) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3244301) (lf 129755928952906) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 8707691962986127622194) (lf 1138821)) (node (lf 1564815) (lf 963886881576763476) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 131954281152576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258181) (lf 747672312719130632) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3457359) (lf 8707854102468317904964) (lf 1006739467)) (node (lf 1342130966160039946) (lf 954855485616750616) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 53331750412305) (lf 8043744299713359953998) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429788193594314358860) (lf 6936804511016068513804) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 936828446616682632) (lf 3416479) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 30239992635415) (lf 102265050841116) (lf 30239992635415) (lf 30239992635415)) (node (lf 990909030104334484) (lf 909808494965243924) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023607) (lf 7748461254658811691028) (lf 2023607) (lf 2023607))) (node (node (lf 10537361547) (lf 11275624488) (lf 10537361547) (lf 10537361547)) (node (lf 4362575901) (lf 1008898681950797864) (lf 4362575901) (lf 4362575901)) (node (lf 68725718556701) (lf 105015977869372) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105535) (lf 103366038880306) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 8707709980683172020280) (lf 1409359877)) (node (lf 15100813469) (lf 1008885487810838544) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173398212802) (lf 9298140903429819285568) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986798663) (lf 7674674271766769500168) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 3391835) (lf 1044949470544724048) (lf 1155085)) (node (lf 129754989936780) (lf 1080966172666970136) (lf 129754989936780) (lf 129754989936780)) (node (lf 1080987069898670224) (lf 122607492390962) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040943791) (lf 7748515293456293724172) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 89619861536784) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 123155772080156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 882798991828877354) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615707) (lf 891794097865015316) (lf 8389615707) (lf 8389615707))) (node (node (lf 85835946946058649289785356) (lf 1080963977066709046) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516151) (lf 7822284274044454305838) (lf 516151) (lf 516151)) (node (lf 1008927827197329564) (lf 122608835002438) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8657969217) (lf 127555697705016) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1543577607) (lf 3440955) (lf 1044936276405190712) (lf 1543577607)) (node (lf 127005338443943) (lf 105562780467216) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928820162629) (lf 117661971955796) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282160193960349040680) (lf 81373255860236) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1171471) (lf 3162467) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 113254932774936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410953375891) (lf 122604674252808) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303419347177) (lf 8560280119092047478796) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 116558232961156) (lf 1134996725959720976) (lf 116558232961156) (lf 116558232961156)) (node (lf 12416639145) (lf 8265105201110486532124) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439179) (lf 13960208464) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 101166210285606) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682637) (lf 1080969474624847936) (lf 121506840682637) (lf 121506840682637)) (node (lf 9445602264933595545760) (lf 8855446057362144362542) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 106390194929471084095471648) (lf 1062964968028889170) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227907) (lf 127556503011396) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13745036271623) (lf 3342661) (lf 1044938475428446268) (lf 13745036271623)) (node (lf 3825541129) (lf 9298113855443775946768) (lf 3825541129) (lf 3825541129)) (node (lf 131405666967755) (lf 981897974504865868) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906726091) (lf 101164465455116) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361882121) (lf 3408241) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825623061) (lf 1135039055815114776) (lf 3825623061) (lf 3825623061)) (node (lf 64327135158293) (lf 1044912086343999500) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 115458653700116) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301653) (lf 819744752848519196) (lf 31337759301653) (lf 31337759301653)) (node (lf 102816351084699) (lf 864783492532666408) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057755) (lf 1004411580500721714) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513899808129212) (lf 945847188998209574) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 221199) (lf 16912769148) (lf 221199) (lf 221199)) (node (lf 125908377182341) (lf 12482871354) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876163) (lf 6124985639985762959368) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 127557308317776) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 8117414167024857743410) (lf 1138823)) (node (lf 2214830105) (lf 1080981569252753494) (lf 2214830105) (lf 2214830105)) (node (lf 58829979623499) (lf 963875879145537600) (lf 58829979623499) (lf 58829979623499)) (node (lf 893029) (lf 103363220307976) (lf 893029) (lf 893029))) (node (node (lf 2885902347) (lf 3244369) (lf 1062957271984472132) (lf 2885902347)) (node (lf 15772016811) (lf 1134999473395925016) (lf 15772016811) (lf 15772016811)) (node (lf 62127843418129) (lf 8855446078252865290324) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980517101) (lf 8117396131735627300876) (lf 16980517101) (lf 16980517101))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 105563585773596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 120960574849172) (lf 1004418175557320724) (lf 120960574849172) (lf 120960574849172)) (node (lf 16577781943) (lf 7674692292762348781588) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 1008898686447255592) (lf 14698111123) (lf 14698111123)) (node (lf 12953559227) (lf 8265096200508301541416) (lf 12953559227) (lf 12953559227)) (node (lf 105181121517887267174711324) (lf 1004413780731969604) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2056383) (lf 115460666966066) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 7748515317645549535288) (lf 4630618117)) (node (lf 1008911880453062800) (lf 92368640737296) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8634058124478159274122) (lf 14227767372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577798375) (lf 8560136001704948105224) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797105876965343236) (lf 3178845) (lf 1062964968565866578) (lf 9887797105876965343236)) (node (lf 25841409253391) (lf 954868679756480536) (lf 25841409253391) (lf 25841409253391)) (node (lf 63227757748243) (lf 1004393985495842824) (lf 63227757748243) (lf 63227757748243)) (node (lf 8855513644349823500462) (lf 882782500563746828) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1946329107) (lf 837759150552727568) (lf 1946329107) (lf 1946329107)) (node (lf 4362543159) (lf 954848888547278876) (lf 4362543159) (lf 4362543159)) (node (lf 6510272537) (lf 122606955954218) (lf 6510272537) (lf 6510272537)) (node (lf 16980599027) (lf 909808496374530068) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663780156267462668) (lf 927843788759089210) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 11677564974) (lf 1564855) (lf 1564855)) (node (lf 1135030266232471708) (lf 990902975072010314) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249050849) (lf 108864268189756) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 8117450201319434911804) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 8265006115321614434320) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928820162573) (lf 138552693194836) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145191) (lf 7305577262904345001996) (lf 16175145191) (lf 16175145191))) (node (node (lf 9731956875) (lf 3342691) (lf 9731956875) (lf 9731956875)) (node (lf 3959873587) (lf 123151745384472) (lf 3959873587) (lf 3959873587)) (node (lf 8043744303020015894674) (lf 860288693293219852) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9445818464107210014928) (lf 1044912087149379596) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1677910035) (lf 105564055535640) (lf 1677910035) (lf 1677910035)) (node (lf 33539064487979) (lf 8855446047466539712540) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733373595) (lf 14966997074) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672121417788) (lf 111061815083046) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730837) (lf 13825761358) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 12214435894) (lf 581699) (lf 581699)) (node (lf 1013431976714698912) (lf 127556167565416) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3318163) (lf 115462009143366) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061023700435124228) (lf 3260743) (lf 7748542345840383574084) (lf 9740061023700435124228)) (node (lf 10920940896786378440712) (lf 783712100156669976) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 131405666967695) (lf 1008922871206674508) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250187) (lf 111060070252556) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035389081661512728588) (lf 3539313) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 7852154901) (lf 7822176177757792567324) (lf 7852154901) (lf 7852154901)) (node (lf 7852433477) (lf 122604942688268) (lf 7852433477) (lf 7852433477)) (node (lf 16309182643) (lf 9933062164) (lf 16309182643) (lf 16309182643))) (node (node (lf 2214797321) (lf 13087506460) (lf 2214797321) (lf 2214797321)) (node (lf 7010609527555859234970) (lf 11274911784) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294557) (lf 990889780932476978) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056887) (lf 97867943788586) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 116559171977292) (lf 1319067) (lf 1319067)) (node (lf 1026937276495052932) (lf 138550948364346) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 6789068426640514777096) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 127557442535506) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 891810590539431986) (lf 1204363)) (node (lf 2214797329) (lf 1135026963804553306) (lf 2214797329) (lf 2214797329)) (node (lf 99739700883462732043010058) (lf 1135012667535753280) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906709733) (lf 114358336749576) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3227987) (lf 8117504252211544850506) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 1080959575597105176) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353743) (lf 8855419057754612645974) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211023) (lf 7231970430594467725324) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570453523) (lf 3473791) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 8265006121918684200988) (lf 101717107957911) (lf 101717107957911)) (node (lf 7986667591) (lf 122605479559188) (lf 7986667591) (lf 7986667591)) (node (lf 17181884648) (lf 7748515297854340235284) (lf 17181884648) (lf 17181884648))) (node (node (lf 8043618171440365453450) (lf 837769597188259894) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 8265123222106065813544) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053766869) (lf 1004418178778546244) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958111) (lf 11946328114) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9463472261) (lf 3506479) (lf 882806689819557944) (lf 9463472261)) (node (lf 335877) (lf 7084333429808762830864) (lf 335877) (lf 335877)) (node (lf 44535388921869) (lf 16107044940) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911015) (lf 8707745983091911983112) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720907) (lf 3318163) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328850567594819598) (lf 622616) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222074355730) (lf 860290892048072712) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132323242088) (lf 8117477196528920117260) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1946329093) (lf 89619861962768) (lf 1946329093) (lf 1946329093)) (node (lf 35737953558553) (lf 1080949679992700956) (lf 35737953558553) (lf 35737953558553)) (node (lf 189121772027928) (lf 12348809272) (lf 189121772027928) (lf 189121772027928)) (node (lf 16846315739) (lf 936830094138802196) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230805) (lf 1135009371618508858) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601592) (lf 138550143057966) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 778327) (lf 122609103437898) (lf 778327) (lf 778327)) (node (lf 2105537) (lf 127555966140476) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 7674755365147364638780) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 113259361976336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625468941) (lf 138552827412566) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175145129) (lf 8559955859918876213260) (lf 16175145129) (lf 16175145129))) (node (node (lf 11745222795) (lf 3178861) (lf 11745222795) (lf 11745222795)) (node (lf 133602945163411) (lf 1008919572671741976) (lf 133602945163411) (lf 133602945163411)) (node (lf 1744981) (lf 909832137485139980) (lf 1744981) (lf 1744981)) (node (lf 1153054011731804368) (lf 93468420816916) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3691175955) (lf 13086851096) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 100066832859176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 15570821224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067049149) (lf 129753513033766) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117414157133615939732) (lf 14362632278) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 131953610063926) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 76974940848136) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 13288505414) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92918464454789) (lf 3195211) (lf 8117504248913009967172) (lf 92918464454789)) (node (lf 128105521160329) (lf 10469212184) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092566125297806) (lf 1008923970718318668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941613) (lf 127552744914956) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 3309941) (lf 114908697059469) (lf 114908697059469)) (node (lf 466965) (lf 7084333436405832597532) (lf 466965) (lf 466965)) (node (lf 51132995510293) (lf 9932890132) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 7305712375291212873748) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1946378259) (lf 963877533110681628) (lf 1946378259) (lf 1946378259)) (node (lf 9224227823600260169882) (lf 119858042454056) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555767885) (lf 882808887433527356) (lf 53332555767885) (lf 53332555767885)) (node (lf 1007727) (lf 115460130095146) (lf 1007727) (lf 1007727))) (node (node (lf 1826977) (lf 123156241842252) (lf 1826977) (lf 1826977)) (node (lf 12027736546106338197510) (lf 8855392020763685584954) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925283) (lf 8117233999950018412552) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 129757136912476) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155655) (lf 3440925) (lf 6936804531906789441586) (lf 155655)) (node (lf 1237135) (lf 1008919577168183374) (lf 1237135) (lf 1237135)) (node (lf 963883583311200390) (lf 117660629778496) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876069) (lf 6936723444023752441864) (lf 1876069) (lf 1876069))) (node (node (lf 92368641532038) (lf 3391821) (lf 8707809066472044118084) (lf 92368641532038)) (node (lf 1400875) (lf 837761893560287256) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 1080987063388209228) (lf 62127843434573) (lf 62127843434573)) (node (lf 13429734148749317144652) (lf 8117369110137863028748) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 114909770817673) (lf 3219847) (lf 114909770817673) (lf 114909770817673)) (node (lf 958485) (lf 100066027552796) (lf 958485) (lf 958485)) (node (lf 117112149942421) (lf 1004410478975811604) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023667) (lf 801722105317441556) (lf 2023667) (lf 2023667))) (node (node (lf 6107127827) (lf 819747502097350696) (lf 6107127827) (lf 6107127827)) (node (lf 4094124061) (lf 954855485617045544) (lf 4094124061) (lf 4094124061)) (node (lf 68725987057693) (lf 1004418178241675324) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 7674692304856976687146) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 1062947376379822130) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 864770297587499024) (lf 6510092321) (lf 6510092321)) (node (lf 120410416439435) (lf 9298113881832055013440) (lf 120410416439435) (lf 120410416439435)) (node (lf 7047274567) (lf 9127755784) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624369291) (lf 3227993) (lf 8707908148962381332554) (lf 13624369291)) (node (lf 12617859212) (lf 1080963973643681816) (lf 12617859212) (lf 12617859212)) (node (lf 123159329751184) (lf 8855446081551400173658) (lf 123159329751184) (lf 123159329751184)) (node (lf 16175194319) (lf 846753703544717324) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 113260637044803) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 116558702215196) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 1004418176765280294) (lf 135804116066455) (lf 135804116066455)) (node (lf 17181769912) (lf 7453376399873705295892) (lf 17181769912) (lf 17181769912))) (node (node (lf 51129237020685) (lf 963870386754863158) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898730652) (lf 102266258800686) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103322218653) (lf 122608700784708) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067553) (lf 114361557975096) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221666949) (lf 3506487) (lf 945857084602859576) (lf 13221666949)) (node (lf 10847144912192706764806) (lf 100065222246416) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 51132458688525) (lf 123159127523406) (lf 51132458688525) (lf 51132458688525)) (node (lf 1908841) (lf 1044909888126124040) (lf 1908841) (lf 1908841))) (node (node (lf 10537279629) (lf 3490145) (lf 10537279629) (lf 10537279629)) (node (lf 131403384938639) (lf 15033171992) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410819158163) (lf 945830694914506760) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507192107241) (lf 8707800028486463782924) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85771907383428) (lf 981874338628845584) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953443865) (lf 8855392004271011168284) (lf 35737953443865) (lf 35737953443865)) (node (lf 104575551798932480008470554) (lf 13288333382) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9298289549712696230074) (lf 1062930883705405460) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914654638229) (lf 963875884313002048) (lf 103914654638229) (lf 103914654638229)) (node (lf 141300197728441) (lf 1080959575597350958) (lf 141300197728441) (lf 141300197728441)) (node (lf 1827023) (lf 114362028032080) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 114362363281476) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 936852084371357756) (lf 13356032135)) (node (lf 31338833174537) (lf 131951059927056) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 138553498501216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7181262891) (lf 8560036924712169029644) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 3342701) (lf 1187857) (lf 1187857)) (node (lf 1089973376418857106) (lf 1080981565829988376) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327672045651) (lf 945832893937762316) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896979) (lf 108861583835156) (lf 7986896979) (lf 7986896979))) (node (node (lf 14429642887) (lf 131952334995480) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 7822257249148155150376) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 1826932) (lf 1810525) (lf 1810525)) (node (lf 1153060609606910172) (lf 7674692302657953431590) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 270351) (lf 15033983072) (lf 270351) (lf 270351)) (node (lf 11953940561512599404548) (lf 864793388137316410) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892581) (lf 8559919828922833928200) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 13556940874) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 828760195756130354) (lf 1204357)) (node (lf 1826959) (lf 981901277938794580) (lf 1826959) (lf 1826959)) (node (lf 1663051) (lf 138551351017536) (lf 1663051) (lf 1663051)) (node (lf 860261) (lf 765686711228645384) (lf 860261) (lf 860261))) (node (node (lf 1812045835) (lf 3490127) (lf 990899677946413124) (lf 1812045835)) (node (lf 1342130966965346314) (lf 963862685005709336) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 62127843434513) (lf 8855401038958056620110) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177963) (lf 7231952416195958210572) (lf 16175177963) (lf 16175177963))) (node (node (lf 936836693155233932) (lf 3441021) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 65424633258023) (lf 7822257242551085383708) (lf 65424633258023) (lf 65424633258023)) (node (lf 120960574963860) (lf 1004413777510744084) (lf 120960574963860) (lf 120960574963860)) (node (lf 16577880279) (lf 8707691946493453205524) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550643867) (lf 11274838056) (lf 12550643867) (lf 12550643867)) (node (lf 8389140541) (lf 1134999473396219944) (lf 8389140541) (lf 8389140541)) (node (lf 68725718491165) (lf 122608163913788) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056439) (lf 107764085456946) (lf 2056439) (lf 2056439)))) (node (node (node (lf 73733) (lf 3424553) (lf 846777892800528440) (lf 73733)) (node (lf 12953329809) (lf 7084252365015470014480) (lf 12953329809) (lf 12953329809)) (node (lf 981897982089117834) (lf 8855446067257749012544) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986798631) (lf 8560117987306438590472) (lf 7986798631) (lf 7986798631))) (node (node (lf 15944059559947) (lf 3473755) (lf 1062963869054238800) (lf 15944059559947)) (node (lf 129754989936780) (lf 1135009369000722456) (lf 129754989936780) (lf 129754989936780)) (node (lf 131956429430928) (lf 630578720997998600) (lf 131956429430928) (lf 131956429430928)) (node (lf 16040911055) (lf 8117450174931155845132) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 734172510832263184) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 131951865233436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 936842187357421610) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615675) (lf 7748542319452104507412) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127537679366701088780) (lf 1135007172595253302) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516143) (lf 8265006131814288850990) (lf 516143) (lf 516143)) (node (lf 9298167940976811344028) (lf 936859779543466058) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8657838145) (lf 129754720993336) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 1062950674914705464) (lf 2617319431)) (node (lf 100616656707719) (lf 864770298393133072) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535388872717) (lf 119860995244116) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621353597059760168) (lf 6567707499954620760076) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 3154255887) (lf 3195235) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664227982) (lf 116553870311448) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605092909203) (lf 666609717040283660) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507057856721) (lf 8707854071681992327180) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 954848892909928580) (lf 92369915805720) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526441) (lf 8855401011470265925660) (lf 12953526441) (lf 12953526441)) (node (lf 138003542139091) (lf 13959422032) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 103365233573926) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719763613) (lf 1135012670153392192) (lf 121508719763613) (lf 121508719763613)) (node (lf 1153027620231151776) (lf 105565330604086) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 141302345474257) (lf 122609640308818) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260675) (lf 129755526299716) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13745036271621) (lf 3162439) (lf 1062952873937961020) (lf 13745036271621)) (node (lf 7046897705) (lf 8043744265628499492880) (lf 7046897705) (lf 7046897705)) (node (lf 114912858300559) (lf 1008919572671742028) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726059) (lf 103363488743436) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035172900632860393480) (lf 3457393) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 499763) (lf 7084306414808068325404) (lf 499763) (lf 499763)) (node (lf 6241820741) (lf 1062954524816015372) (lf 6241820741) (lf 6241820741)) (node (lf 16577880243) (lf 120956211920916) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910025) (lf 837759151358033948) (lf 1677910025) (lf 1677910025)) (node (lf 138001260109995) (lf 7822284270745919422504) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555816989) (lf 936853737799548978) (lf 53332555816989) (lf 53332555816989)) (node (lf 1139548160517701820) (lf 8560280133385698639910) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 778267) (lf 16912449603) (lf 778267) (lf 778267)) (node (lf 125358554259650) (lf 116560715481146) (lf 125358554259650) (lf 125358554259650)) (node (lf 1876131) (lf 6272559592575707807752) (lf 1876131) (lf 1876131)) (node (lf 3440913) (lf 129756331606096) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 846774594265645106) (lf 1204359)) (node (lf 2214830097) (lf 1135024764781297750) (lf 2214830097) (lf 2214830097)) (node (lf 58829979639883) (lf 981890277923455040) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852564549) (lf 107761266884616) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033517067) (lf 3293521) (lf 8707773038774536716358) (lf 5033517067)) (node (lf 12550758539) (lf 864786790262095896) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192721) (lf 9298167936022699835476) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484325) (lf 8560117989505461846028) (lf 16980484325) (lf 16980484325))) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 864776895462899740) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 990873288258060308) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 846758101591228436) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627467) (lf 1134999476013858856) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472891) (lf 8855392010868080934952) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709890978005) (lf 936856481008582724) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023663) (lf 120958225186866) (lf 2023663) (lf 2023663)))) (node (node (node (lf 172037) (lf 3326251) (lf 8117450199120411656248) (lf 172037)) (node (lf 1368227) (lf 7822176171160722800656) (lf 1368227) (lf 1368227)) (node (lf 44535388921925) (lf 14362001484) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257863) (lf 846751504521461768) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797112474236461066) (lf 3244381) (lf 8707908158857985982556) (lf 9887797112474236461066)) (node (lf 61026049810471) (lf 1008911876090232856) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222141603906) (lf 12818907144) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974385) (lf 7453376395475658784780) (lf 1974385) (lf 1974385))) (node (node (lf 1946361877) (lf 864780748316999696) (lf 1946361877) (lf 1946361877)) (node (lf 3825655849) (lf 963856087936237596) (lf 3825655849) (lf 3825655849)) (node (lf 6510256153) (lf 12819251250) (lf 6510256153) (lf 6510256153)) (node (lf 16980599019) (lf 8117504222524730900500) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736230924) (lf 981886984287633466) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 113261375242286) (lf 1564847) (lf 1564847)) (node (lf 1826911) (lf 1062960575552520266) (lf 1826911) (lf 1826911)) (node (lf 17249050817) (lf 111063291478076) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 8560172059089269456956) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 8855301925681393827856) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59929625468997) (lf 119861129461846) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638257833) (lf 7453151215494289850380) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731956871) (lf 3178857) (lf 9731956871) (lf 9731956871)) (node (lf 3959840787) (lf 131948912148504) (lf 3959840787) (lf 3959840787)) (node (lf 8929188018558074372242) (lf 1004406080392364044) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011731837160) (lf 1062926485658894348) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1677910023) (lf 1335320) (lf 1677910023) (lf 1677910023)) (node (lf 32439015923739) (lf 9298167905236374257692) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139035) (lf 14765514844) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792886373586534460) (lf 114360350015526) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719730829) (lf 13826023502) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 116560447045686) (lf 614467) (lf 614467)) (node (lf 1153045214564941984) (lf 129757338304620) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326211) (lf 120959567364166) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740061028098481635332) (lf 3293511) (lf 8117477227315245695044) (lf 9740061028098481635332)) (node (lf 101716168335497) (lf 819740897712504856) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532717255) (lf 1080980466318344268) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250155) (lf 114358605185036) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389081661512728584) (lf 3178869) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 499769) (lf 8043537106642709839900) (lf 499769) (lf 499769)) (node (lf 5704818709) (lf 1004393986301149204) (lf 5704818709) (lf 5704818709)) (node (lf 1126035163082014898) (lf 6789203541226405904404) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 3825410057) (lf 89620667269148) (lf 3825410057) (lf 3825410057)) (node (lf 9224227824150620029098) (lf 113260972589096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605901) (lf 122607492825138) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056879) (lf 103365502009386) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 116561319460940) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 954865381221695546) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 6936642379230459625480) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 129756465823826) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335435) (lf 3260709) (lf 936846586813218866) (lf 1335435)) (node (lf 4362346521) (lf 1080987066810892384) (lf 4362346521) (lf 4362346521)) (node (lf 99740291179273090748661770) (lf 7822347334334842257472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241477) (lf 115457848393736) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3277139) (lf 8707800062571324244042) (lf 13624254603)) (node (lf 12684976269) (lf 1135002771930857496) (lf 12684976269) (lf 12684976269)) (node (lf 123709085573265) (lf 9298140915524447191126) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584210991) (lf 7453331359479384997900) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 8855301932278463594524) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839052823) (lf 12819152934) (lf 5839052823) (lf 5839052823)) (node (lf 140753999036600) (lf 8117450179329202356244) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1286173) (lf 864791194952532022) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 8855446054063609479208) (lf 12953559197) (lf 12953559197)) (node (lf 121510733455517) (lf 990899676537126980) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958079) (lf 103366441533496) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10000343173) (lf 3522863) (lf 7674755362948341383224) (lf 10000343173)) (node (lf 160535408869380) (lf 95667175669776) (lf 160535408869380) (lf 160535408869380)) (node (lf 51132458688581) (lf 16912449612) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577781959) (lf 882780301540491272) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731940491) (lf 3375457) (lf 9731940491) (lf 9731940491)) (node (lf 91277957943849737030778894) (lf 13825064984) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120410953392339) (lf 1004406080123928584) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577312605488510992464) (lf 8707773006888699510796) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5704491029) (lf 927831143100301328) (lf 5704491029) (lf 5704491029)) (node (lf 31339772715033) (lf 1134992876326453276) (lf 31339772715033) (lf 31339772715033)) (node (lf 1794139) (lf 12819333180) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 8117513229723985657876) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386186381) (lf 12886237248) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788228421268288241696) (lf 954858784151928878) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 778319) (lf 945870277333106768) (lf 778319) (lf 778319)) (node (lf 17248952545) (lf 129754989428796) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 8117477222917199183932) (lf 11208351879)) (node (lf 1384489) (lf 116557896908816) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947084) (lf 123159932829786) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110461608) (lf 8707529812508821061644) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13892706443) (lf 3195245) (lf 13892706443) (lf 13892706443)) (node (lf 133603213598867) (lf 1080977167783411736) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241820755) (lf 909804096918732812) (lf 6241820755) (lf 6241820755)) (node (lf 1153054011597586640) (lf 97866467393556) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5838921751) (lf 113260637044760) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 819747496258879528) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 15570108511) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224653533) (lf 11141021734) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414157133615939724) (lf 14362894422) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 138550679928886) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 6789032397843495747592) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 114362765934666) (lf 3326217) (lf 3326217)))) (node (node (node (lf 756683911430455428) (lf 3244363) (lf 8560226106682844512324) (lf 756683911430455428)) (node (lf 101166412513416) (lf 954848888546885656) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092566125265038) (lf 1135024762163740748) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930667) (lf 129751768203276) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 114908697059465) (lf 3342709) (lf 114908697059465) (lf 114908697059465)) (node (lf 958521) (lf 95667980976156) (lf 958521) (lf 958521)) (node (lf 64327672045589) (lf 801722103908155412) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 7453286327881157722132) (lf 2023543) (lf 2023543))) (node (node (lf 1946378251) (lf 981874339434151964) (lf 1946378251) (lf 1946378251)) (node (lf 1548349) (lf 123156577386536) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 1004410481660166204) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007711) (lf 120957688315946) (lf 1007711) (lf 1007711))) (node (node (lf 1269911) (lf 131952334995532) (lf 1269911) (lf 1269911)) (node (lf 12027736550504384708614) (lf 8855401027962940342330) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990851) (lf 8707529810309797806088) (lf 1990851) (lf 1990851)) (node (lf 3473689) (lf 14764900444) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 3473693) (lf 7231952437086679138354) (lf 9518817189505810874372)) (node (lf 1564823) (lf 1080977171206242382) (lf 1564823) (lf 1564823)) (node (lf 1035941177349128326) (lf 119859653066816) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315726437) (lf 7674593206973476683784) (lf 7315726437) (lf 7315726437))) (node (node (lf 92368641532036) (lf 3359055) (lf 945863681672626244) (lf 92368641532036)) (node (lf 32438747488267) (lf 11274616856) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535523155985) (lf 1135030259721961548) (lf 44535523155985) (lf 44535523155985)) (node (lf 13429788193594314408012) (lf 8560090967907697573900) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 720655664502898824) (lf 3375485) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11363716799950966112276) (lf 7822239228152575868956) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 121510330671253) (lf 891794096455729172) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023655) (lf 7231952420594004721684) (lf 2023655) (lf 2023655))) (node (node (lf 6107389979) (lf 837761900606865448) (lf 6107389979) (lf 6107389979)) (node (lf 8389107771) (lf 963862685006004264) (lf 8389107771) (lf 8389107771)) (node (lf 68725718556749) (lf 990895278490615868) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105583) (lf 1062942978333311018) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1089541) (lf 3227943) (lf 7231970454783723536440) (lf 1089541)) (node (lf 10805813393) (lf 9663873040) (lf 10805813393) (lf 10805813393)) (node (lf 129206509461643) (lf 8855401031261475225664) (lf 129206509461643) (lf 129206509461643)) (node (lf 7047274535) (lf 801715508247674888) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3277145) (lf 1062960570519355466) (lf 13624500363)) (node (lf 15839232170) (lf 864793387331960856) (lf 15839232170) (lf 15839232170)) (node (lf 131955422773392) (lf 9298240000213807661152) (lf 131955422773392) (lf 131955422773392)) (node (lf 16175194287) (lf 7453367388276404027404) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 123156241842243) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 117658213859356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 122606687518758) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056315) (lf 8560181044298291658772) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569877) (lf 981884785264377910) (lf 51131384569877) (lf 51131384569877)) (node (lf 532543) (lf 7822257252446690033710) (lf 532543) (lf 532543)) (node (lf 139103053717661) (lf 945864779774967878) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067521) (lf 115461069619256) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 882786900221427845) (lf 3359035) (lf 8707854095871248138296) (lf 882786900221427845)) (node (lf 100617059377319) (lf 7084387473004291375120) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710733) (lf 131955220676686) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129454227497) (lf 1062924286635638792) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10537246853) (lf 3514795) (lf 10537246853) (lf 10537246853)) (node (lf 855780147877691534) (lf 16107044888) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133604958691475) (lf 1004418174752014344) (lf 133604958691475) (lf 133604958691475)) (node (lf 132507192107217) (lf 936825696092291084) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 954848892909928580) (lf 1008895936393117712) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719529) (lf 9298113862040845713436) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608357357961242) (lf 13556768842) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 93469628776486) (lf 2072701) (lf 2072701))) (node (node (lf 121506840682645) (lf 981890282822516800) (lf 121506840682645) (lf 121506840682645)) (node (lf 869299194305118368) (lf 7822347324439237607470) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1843297) (lf 990907373118521426) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 115461874925636) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 8707854098070271393852) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 138548129792016) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644899552838074382) (lf 138554572243056) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040960235) (lf 747674511742386188) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 3285391) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 1080983764853276696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158341) (lf 990868890211549196) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896947) (lf 111060607123476) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429905047) (lf 138549404860440) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 8264979106917989695528) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555817045) (lf 1004406082942500914) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606910140) (lf 8560136018197622521894) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 778273) (lf 16107462768) (lf 778273) (lf 778273)) (node (lf 11953940565910645915652) (lf 7822284280641524072506) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925349) (lf 8707493781512778776584) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 115462680232016) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 7231970451485188653106) (lf 1335429)) (node (lf 8191210140627507527822) (lf 1008922875703066708) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081294923) (lf 927847081589702720) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852630117) (lf 97865662087176) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3539279) (lf 8707908145663846449220) (lf 2885787659)) (node (lf 12550791339) (lf 1008898681950502936) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192781) (lf 8855401042256591503444) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980484331) (lf 7453313345080875483148) (lf 16980484331) (lf 16980484331))) (node (node (lf 936836693155233928) (lf 3473789) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 65424633258007) (lf 8264979100320919928860) (lf 65424633258007) (lf 65424633258007)) (node (lf 117112082825364) (lf 936830092729516052) (lf 117112082825364) (lf 117112082825364)) (node (lf 16577880247) (lf 828743703081713684) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698127515) (lf 92369916100648) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 8265069178910537269288) (lf 68723839311901) (lf 68723839311901)) (node (lf 105181121531399715726983244) (lf 1004411581708681284) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056431) (lf 111062620389426) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 7453367412465659838520) (lf 4630585349)) (node (lf 15100813457) (lf 85771570872336) (lf 15100813457) (lf 15100813457)) (node (lf 1053955576127045770) (lf 9298239982621621616704) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 6912794663) (lf 828737106011947016) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944059559941) (lf 3490139) (lf 990907374527807570) (lf 15944059559941)) (node (lf 15839232140) (lf 12885426200) (lf 15839232140) (lf 15839232140)) (node (lf 1728595) (lf 666607518017028104) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 8560172032700990390284) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 756694357259911184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 138548935098396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510272597) (lf 990885382885965866) (lf 6510272597) (lf 6510272597)) (node (lf 8255332443) (lf 8117477200926966628372) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127663781805736280084) (lf 864793393975787578) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 8855301942174068244526) (lf 1581247) (lf 1581247)) (node (lf 1135030266232520860) (lf 1004417079669555274) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105597) (lf 12348981304) (lf 2105597) (lf 2105597)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 7453367414664683094076) (lf 4764803079)) (node (lf 100617059360903) (lf 7822284257551779889168) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625501773) (lf 123159530176596) (lf 59929625501773) (lf 59929625501773)) (node (lf 1621357445551800360) (lf 6936642381429482881036) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 5301739535) (lf 3228003) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 117653516156952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361344659) (lf 9396019212) (lf 133605361344659) (lf 133605361344659)) (node (lf 141303419347153) (lf 990868891620835340) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 116558702747780) (lf 92363473354776) (lf 116558702747780) (lf 116558702747780)) (node (lf 105565532897448) (lf 8265123215508996046876) (lf 105565532897448) (lf 105565532897448)) (node (lf 121510733439131) (lf 14094426194) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419772) (lf 107763280150566) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386137229) (lf 1335372) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231119008) (lf 864791189114060854) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123709890896033) (lf 1044956066809110620) (lf 123709890896033) (lf 123709890896033)) (node (lf 3285391) (lf 13154287684) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666230281) (lf 3211591) (lf 7453376426261984362564) (lf 22541666230281)) (node (lf 7046766601) (lf 8265105194513416765456) (lf 7046766601) (lf 7046766601)) (node (lf 131405666967751) (lf 1080977167783411788) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943819) (lf 107761535320076) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907356971112272592904) (lf 3482023) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 417813) (lf 92369446043676) (lf 417813) (lf 417813)) (node (lf 7852499029) (lf 1062926485121916940) (lf 7852499029) (lf 7852499029)) (node (lf 16846315731) (lf 127553281785876) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677893641) (lf 864780749122306076) (lf 1677893641) (lf 1677893641)) (node (lf 138001260109979) (lf 8265006128515753967656) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398294605) (lf 936846585403932722) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153060608667254972) (lf 1044926380800540710) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 188431) (lf 16913031292) (lf 188431) (lf 188431)) (node (lf 116561454579844) (lf 123157785346106) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925351) (lf 81372987424776) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 13959594064) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 7674728338052042227762) (lf 1335431)) (node (lf 4362346525) (lf 1008926174237950042) (lf 4362346525) (lf 4362346525)) (node (lf 50033081278475) (lf 1008911876090331200) (lf 50033081278475) (lf 50033081278475)) (node (lf 958565) (lf 108860778528776) (lf 958565) (lf 958565))) (node (node (lf 9597722763) (lf 3162451) (lf 8560280150977884684358) (lf 9597722763)) (node (lf 15772115115) (lf 11677319192) (lf 15772115115) (lf 15772115115)) (node (lf 12396716473473078771788) (lf 9298239993616737894484) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1135039063399416036) (lf 8707691942095406694412) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 7822284264148849655836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839151175) (lf 1044916484390510612) (lf 5839151175) (lf 5839151175)) (node (lf 16577798329) (lf 7453367392674450538516) (lf 16577798329) (lf 16577798329))) (node (node (lf 14698111115) (lf 11678277678) (lf 14698111115) (lf 14698111115)) (node (lf 12685107357) (lf 9298113868637915480104) (lf 12685107357) (lf 12685107357)) (node (lf 139103322218715) (lf 1004417079266902084) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 127555295051826) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 8560172056890246201400) (lf 4630683653)) (node (lf 1400995) (lf 8264898028930557345808) (lf 1400995) (lf 1400995)) (node (lf 51132727140427) (lf 14630469708) (lf 51132727140427) (lf 51132727140427)) (node (lf 15638257831) (lf 7748515291257270468616) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797112474035109892) (lf 3277149) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11142328850567594852390) (lf 1080969471201902616) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438002440724053245970) (lf 9127583752) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856913489) (lf 7674755338759085572108) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190542357) (lf 10939924496) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655833) (lf 981870486714155036) (lf 3825655833) (lf 3825655833)) (node (lf 189122443133012) (lf 11946156082) (lf 189122443133012) (lf 189122443133012)) (node (lf 16980599003) (lf 8560226080294565445652) (lf 16980599003) (lf 16980599003))) (node (node (lf 86322065875085) (lf 1008908582051905594) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 116559910174766) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 1062960569982378058) (lf 794719) (lf 794719)) (node (lf 2105585) (lf 114361826410556) (lf 2105585) (lf 2105585)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 8707746011679214305340) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 9298023783451228373008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132458639373) (lf 123159664394326) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175145189) (lf 7674512144379207122956) (lf 16175145189) (lf 16175145189))) (node (node (lf 11745239183) (lf 3211625) (lf 11745239183) (lf 11745239183)) (node (lf 102816619585683) (lf 138546787221528) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206032956583854226) (lf 882782499154460684) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1085498367919587536) (lf 91269397528596) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3691192343) (lf 1597464) (lf 3691192343) (lf 3691192343)) (node (lf 67623924949035) (lf 95668786282536) (lf 67623924949035) (lf 67623924949035)) (node (lf 120410684874907) (lf 14764728412) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180253) (lf 120957419880486) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6936696433977169445004) (lf 14228414548) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 117659958689846) (lf 680003) (lf 680003)) (node (lf 9445746397716005126304) (lf 5460866824533992112136) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3350935) (lf 127556637229126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061028098951421956) (lf 3342663) (lf 8707773037675025088580) (lf 9740061028098951421956)) (node (lf 128105521160359) (lf 837755296490422296) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125297862) (lf 1135023662652096588) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 115458116829196) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389081661512712200) (lf 3195253) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 4094107669) (lf 8264898035527627112476) (lf 4094107669) (lf 4094107669)) (node (lf 7852433429) (lf 765693306889125908) (lf 7852433429) (lf 7852433429)) (node (lf 8389566579) (lf 6936777493816350752788) (lf 8389566579) (lf 8389566579))) (node (node (lf 84626873552489231146975240) (lf 927831143905607708) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150620029082) (lf 116559507521576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398229021) (lf 909832140437930040) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056863) (lf 108863060230186) (lf 1056863) (lf 1056863))) (node (node (lf 1319055) (lf 117658683621452) (lf 1319055) (lf 1319055)) (node (lf 12027736550504854511682) (lf 1008908577555447866) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990891) (lf 7231790284410349322248) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 14093811794) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597579) (lf 3309861) (lf 945853786067976242) (lf 1597579)) (node (lf 6509830169) (lf 1135030262339436640) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233316286277107722) (lf 7896161332227578953792) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906676933) (lf 120955406614536) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3342675) (lf 8707809069770579001418) (lf 11476787339)) (node (lf 15906349227) (lf 12214255640) (lf 15906349227) (lf 15906349227)) (node (lf 132505178595473) (lf 8855446079352376918102) (lf 132505178595473) (lf 132505178595473)) (node (lf 7449731119) (lf 7674692288364302270476) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 9298023790048298139676) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 1004406082137194534) (lf 65426780905495) (lf 65426780905495)) (node (lf 17181884600) (lf 8560172037099036901396) (lf 17181884600) (lf 17181884600))) (node (node (lf 15944730714125) (lf 12215148598) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980123837) (lf 9298167911833444024360) (lf 16980123837) (lf 16980123837)) (node (lf 139103053766813) (lf 1044942872669577284) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 107764488110136) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 8117477220718175928376) (lf 13221568645)) (node (lf 1368103) (lf 783705505100316688) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 116562057658446) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 8560226073697495678984) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246859) (lf 3408225) (lf 10537246859) (lf 10537246859)) (node (lf 96218744414351) (lf 14227767320) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092925651) (lf 882780300131205128) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132323242064) (lf 909804098328018956) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 83418980732527781374738436) (lf 954852740864573456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362543145) (lf 7822347314543632957468) (lf 4362543145) (lf 4362543145)) (node (lf 51133398278219) (lf 12617244732) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 8707854076080038838292) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230797) (lf 105564055633984) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601568) (lf 963865983540887598) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1843423) (lf 990906273606893648) (lf 1843423) (lf 1843423)) (node (lf 17248952513) (lf 12617416764) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 8707773033276978577468) (lf 13355835527)) (node (lf 3825541159) (lf 117657408552976) (lf 3825541159) (lf 3825541159)) (node (lf 1695823) (lf 131956025983066) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 666609718449569804) (lf 1925227) (lf 1925227))) (node (node (lf 11745222791) (lf 3244397) (lf 11745222791) (lf 11745222791)) (node (lf 837769598262853778) (lf 1008922871206674456) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704933445) (lf 1004413776973873164) (lf 5704933445) (lf 5704933445)) (node (lf 7986913395) (lf 101165002326036) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282159251) (lf 117658683621400) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 8264961092519480180776) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 15838576735) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653501) (lf 6936804525309719674918) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117414155484147122316) (lf 14631067738) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 1008906378532192310) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 6936606350433440595976) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 120959835799626) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79174032212100) (lf 3260747) (lf 8707800059272789360708) (lf 79174032212100)) (node (lf 127555698237606) (lf 1008892084880637976) (lf 127555698237606) (lf 127555698237606)) (node (lf 8781650092016033906830) (lf 1008926169741606988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722712141) (lf 9396191244) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 88520417976457) (lf 3252619) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852204053) (lf 7822203199355556839452) (lf 7852204053) (lf 7852204053)) (node (lf 64327135043605) (lf 1004400583371014164) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896983) (lf 7674647256766074994708) (lf 7986896983) (lf 7986896983))) (node (node (lf 3959660571) (lf 1008895937198424092) (lf 3959660571) (lf 3959660571)) (node (lf 4362575931) (lf 131952670539816) (lf 4362575931) (lf 4362575931)) (node (lf 53332555767837) (lf 1004411581171810364) (lf 53332555767837) (lf 53332555767837)) (node (lf 974959) (lf 129753781469226) (lf 974959) (lf 974959))) (node (node (lf 1269903) (lf 138549404860492) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 12885524544) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990819) (lf 666607519426314248) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 129757942218856) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p36211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3afe21f84591d7d47ae3c2878d0ec947a63d886930ecd479e7e78ef309d23fda8f2c3dd0cee180a00cc5f3003209621bbc3b106ed20d64288834a3c7048c26b51e180b209628efc63f0c761e7a26ac3df024613528eec73906ed45563d89154a3b71ed41e551d987be13528ebca9f06722aba3edc8bb0fb5441611a863704a920de88288368faf033415d46e78c5a1b9c18685e3048a1f5c469437987620de28eac3b10e720de28e9c227018a0432166c3b5059947461d78229078d473e305864ca3970b24355c6af0d56180a29dc5170a754726047828c879f1f041e74ecda392472c756843f1d99472e8e491cb087a3ac28e6c60b07cd472e22191c99d7a3aec22a8ea6a38f1144226843b20e946a6331808f23520a3441787dea38b3b7c0b78e10a3871e343c18722a1ef0f5433290f7237d422e22284412115470601991bca37f025414651bd8c220fa2434c8bb10d11fd645d87f49bcf115422b8de6a37717bc2f88744a1bb179c2f48744919f190486e4831827a06ba413c61b0c6e45fa3f7c3af0f8208c41e5415b892a088c3d485b70d3a0eb40668351117a230c48b88ef101a20dc48a87ef11da46dc15d80f301ea1afc36082850c4e013404780290cc6181c1468833106222ec47f87d1119e209c00385e3048a056c38081f10f0205e43938378a3731f0411883cca36f1a741d680cd057123ae3d1872b0d0615d43a986bf1212242c47551b581ae04328d9c3a123631ed41e651af8f4e0ef28d6c5b70f5212542e551ab845a0f323b7c0c5017e1dbc02e8024a353023c89751a7905e205a8d2d17f0f5e1e7a8bdc22f22f517663e085d885171c5c38c879e82230254145410b822207dc08551a382de3b8a2ecc5bf046217628d0c0d90211467e30b86132125467609684d8862b0eac18a47d98fb2218a8aec3a722b9466e01783e4a3330f6c02f80e30815465e18c90dca32b009487182db0655464e04e842ca323063c0c5842ca31f170c87280250312083a8c6c8532317245c41b518984c23b5a8c3c5b70b9606b48c2c8bf2307242c4015181a20a221a8bfc7350e66180a8bec22d22f7035c08751799eaa098470d4257846a095a8b7c09d085d437611a90dca13b3fb421f8fdca0ff0ebc3dd8349079d3b16762907f22de41c2762d09d088210fc762509da13a116475b51778ce610bc215801d0e76180a8bac3af079d45ce0f580f2a2e306042a4516f888e10fc754516d8d3a1b028b5c69d04820aea23dc5c501c611ea8b4c09d0861459e39d84c30abd45962cf83a30ed9458e2db822522ba172c8b0c85b118b231c462515f845a043a8aec2250781456e020910300494566398818706b5455e1d8874122ab1a843cf51538b7e168c2ea51518b820ec43a1879e87e301141f8514f8de604b4171514d81ae0786116810683bf077c0f981e0a25b178c8968688979f0d1419e8bcea29718bc02983fca29309848a3c23d228b01cc8a1c8190fb324143ec51418202020289fc6a70db144f60208144a2770404064513982421c9602081cf02891c8639287850e4144de3d887648933114c24c513591be206a24cc0eb0d721262899c26f047944c63a5845b0d1144be014845301d602ca896c8db1206232a895c6610d0944a643288df91fe237a893c71502ce0caa43cc87912062182892c6b5094d448e00f800b07e1448630a803709fe0fa288fc6cb0d8a1e7a88ec6f10e860b9288dc71502ce14aa88cc0b7222f21e448187dea22b010c1f851138d4a1b62888c1f703ea0b343ca832c829f1a9c16641498e6e157a043c14f001a0522042c08700120212886c5bf0bb11a2e1ee910c8d0f18dc13b831f00c209622eec68b0bba1a1a36ed10302891b5e36b87870db9443e33084430d11443633b80a7085d442e2ef864aa207047c08e820e904719348818822a2130f6430f83f088f71ac423d42cb876a0b2a85fc5c50d6211fa3b7c1b7038602fc107811d217d1db63b687830edd42fe11a80c9004a06dc0e190be9057171423d47d78fae20aa43ac8bb10e9441e3c086c1122a441648b88e890db240c43c47c58f8a21b2881c90311a920be481882ea20321bc43d50f98cc643e287fc4431f91227646a88f521f51f3e3e7889ca1fb18941fd48d78c9a1f263e488d6a1f719342f086fa90df1f2443750f991b61a2287bc41d0fa620ca87ac68921e721e448188da904b241441250f187b218741f842c7876a0b1a440c3d907e11f4e3e98880a1df240c41150ed8c4e1932875c21f0b6e124403785cb01ee43a646190e791de1fba872c16102ca0092871c16302be00921e6c3af0799438606680f4a1bf1b6430d86daa1bb019412c43bf874e0efa86dc12105c5436603c807b004940fe86c9035088240fa86cc44508ae40ba86bc18b031e10c2820d0d72082116481750d7888e110481c50d588b2413a869c1f703fe0772806c2350be20b6412d5005a01a3a9686990049d073a0c1788ea4a1a70bf41749014a01b0bd4806502d85ea40b2868c2f11f1540168069004a19f048401285fd05c9403618182ed201940b61818faea00b4014178902ca19b3ef435c8fbaa1973e6435c8f96a18f431c86190c99872125452c50c798764316631849114c9430e24784851889430602e90bf80c2083a85ec041029942ee26f84ed1e7942e601680350062375a85bc2250779) (ReplayFast.packedGroup 6 0x494e0f78176a4a323c4360524f83321d0c2b0524d826e06ba361c35d050a0b2a35ec6c30eea1af2925c2190b95492610b92478f560efa922c7f110b5490e06b82caa4831694915523f8f5a0efa91ec0d7244548ee3d683bf22c345842e55239819e118a91bc8ed0d8148d67e4844d1cf148ce2258e6ea46306c48c285ca91e72174479522f845e17523fcd1830ff148b6117910c8fff1ffc42d522b84561752914c5cb244f23144785225910e1fa2911c6a70595488635882caa43f1a7c15d51e7a3ae479a90ec61d07d9486e0d880f721ce201a90cc7cf10cd485e3958546a42b1d4c909c8f9117d20d68d690e901e90f3e1d783ce902b20d440a5211845245d28fac05500ae083a8e6c7d11025472e0f888d0a38303cc35f91bd8fe623ca8d7c6a508f91b4e35286d2a3371cac4815195819e03d28c3c0db058d45de47686bea2e31a9c1645163825a1bcc1725155801200540a651498156042a8a0c7510c1e1d4a0adc3b102b51dbe020876e858b0ed416251318766465287dc60921f544461da91caa1fb08648c350f7805a452244ec609113943863079130a19f0e9c8b150b78472433a845c5bf23e9247e223908a923b11648e0491b805e473248cc73522a9245e04a90f68faf0eb43eb4827846a209a485c3a7235d24261e891bc920b0f448cd41118cca0442481c5b922e124060fc911091ff0f4c87e48ef87ba45da463c03b228122ee3d7876887830e9c1e042b9875a0ae2210c3d5084122be11090e08b9716dc2e543f787a60fda1fec3d307f90c5e1d5831685770eb415d441d87aa1072189c3ab06250d661d48358857b0eb415e42b7875a0ada42fc3a7216d0ef61d383bc87770e9c1dd43b9874e0ee21f2c3d107c90f8e1e883e287d30f441f444b787ae12da1fcc3d307f10fee1e983fa896b0f5c25a44bb87ae12ea2a2c5b90a8915262dc854888c716f4231480d90be203242ec85f10b920f642f883c8fe7217c3f941f1918e07c2404c8c710112236463888c90a3231c45747f1918e1fc23ffc8c70ffd001e42880069043214441047e790a21f9a3eec8510fb91f4645d87d0912b22ec44a47e591761f92476c8ef11d9222e477888a907323bc41c483f920220fa47cc90b121122ae48588aa910b242c442484992162122466c91711991f5648b87d49153245c4544887922e221a423c917108d210648b884091cf239c47c48b791ce22da453c8e7114d22d647f88b4912723fc449487d91fe21f23f1c8ff0fc5228e48288a29123241444848cb9206232a3e1c9030f85225e48188968f03246c3c04915923e1e02469c9190f01234648e8780919b24543c045e3919a178a465c8cb0bc5205646985e2902723442f141f1902607c2408c81103e1203640a81f08fab20340f840078faa001a3e8c7d1000d1f363e680068f971f2c00347c78f8e001a3e1c7c3000d200e10c85b70b9622fc485880302fe06bc484872d0ea222f448b884705e60d6a8fdc0450a0e0fca1adc3a906b50d761d4835c8a8f16e42a344678b7a119a232c5bd08c9106e1ea841a883f0f5420f441987aa106225cc3d7097142ee27a90baa3f30f648fd4e31876238c20a4c5c10291476e1d791da879f08c41e751e1846a47828f2c23723c947761d891dca3c70f7c8f151978c82465a8d6c223235945763d6915ca37f19948df51b5845a46d28c8c3dd2321464e1ee9192a33b1bcc8ce516987ba45a2890c3d12241454e1159152a23b08e488e5159875245628b7c3dd22dd452e1e9914a87e30f641f8511587b244528b3c5c122cd053e1da814e85930ed416442cf876a0b3a23fc5c508fd156e2e0855a87df0f641f743f387b20fca1f6c3d907d910ce1ee8432885b0f74216442b87ba10aa86dc23921b511e62e2847888ef171423b447d8b8a11f2194c3b306510cb61d9832c865f0ecc19744d187be13421bdc3b106f50dd61d8837486e70ec41b94259846a096212ac23504a9096e11a825a85bf08e416f42e384720b8a26cc3df09b1134e1ef84d284a708d4129440987b61022296c5c30a5914ae2e1852a864f0ecc193432b87660caa173c23905cd0b8611c82e085cb08e4172429b846e0a6a205c3db0815101e1ed840688070f6c201440587b61012217c3dd085d10c61ee843089af0f7c26b45278b86149a294c5c30a510f261d783c887970ebc1e543c7875e0f1a2eac5bf0ba9158e2e085628abf17042af455d8b8215722b0c5c10ac1435e1ee90d68ba716fc2e945d18b7e17422ebc5bf0bad18061ed91f88033180400c51b3845246ca88dc5c32235453e11c914ea24f0ecc893520f808643c2343c2350d0d483635386daa417043c02e82568ff724043fd520982460532903c2c701be035c03e480f901e07c2416c9011059210e4808842a40b1a9c36a520380de3842900c18d03ad23ee43488faa3ff08a41e651fd8c7e18dc38e51fb8c3e0fca162c79f058a083a8fcc0650c82102a8fbc0df01b600921f3c3d107cd47d62d085d49f733bb47dc81a31cf1475e27084f709e63c6a19ec33d23ae2a1c19d8b5aa3af0d148eb51f38e6e167c3b4433d955e2f3419e8b68a3e30ed406b814ea3df085c1c0817f035d47b610c88c9035e202e42f880a9c631ce41ba46a38d461a843014dfb818a077a6efcddf1bf6069c0d48dd69bf737ec0d18de29bbf37d46ef81a51c61)) (q (ReplayFast.packedGroup 6 0x4ff631291cea7f718d420453f98dd2046c25b53f78246052a9fac78b0f321c7a9f9c03f11014fc61d983af069d4fbe3c587990e354fb602c8252a7d71a7435f530389364c0a8d7c49f235d4fa61d4872d11994f9e1c3838d17c521061c1815d0e060b4c19983151216210442952858f56088494253e580720f8c950d2a104794f8e11b823505914f863db865b0da94b7637892dca7bf1cb43a953dd9e120c148215333804a47dc99953db816208540d853d985960b34149824b0c054f5e3c2852ca7ab08bc2509302a7a744340fb882aa7a319b434b53cf83fa158a970c0d125c14f363c287950da9484e2b5872b0f4a086495e839124254f2e0cc87430abd4f263d7871ea78f1ee438f53c581a6035401253c38b464f063dc922aa48b49141e053bf82fe4ef6396835aa7770e648ea53b98e260cba9dbc7a50ad6172a9dac7b92767129c88653b1873a0f329d7c22309164c2a9d6c70302ba0c5a9d5c22d273b0d349ce53a98b0a06c29d3c84310954e962c69274a74716345c553a18d062a229cfc61907cd4e763dd9174a4eb0e2493a539b9c2209bc7d55399a1ca14b28adc09b046e456a851c72b24d141d6766891f20ea116485153978256049c1074b518b02160c2b48b50a72b00fc0415393897a149a9c8c47f09454e3e2c085830af62d1a9c5c21d27154e3611585a30ba54e2e1c687a727130d041de53878f4e1cac2ba92aea70b0ec40c6820ea70716642eb52f7831a0de2806d00d25ed4e0635880e308f923ee47d86faa67b057499e537f838a440a9bec35d1093212442a537ba31a0ae291fc225247d4de6241849114b54dde0c691dca6eb08848db87ab2316214c1e04831830215cc41851778b1a1a0c3d18219091e4af48bb9268a60b08543d180b126094bd646692f4a2e708543f8880922e54dc6058821509224dc29b9c0cf042a122c9b8d2bd26df43a407953078f52088c983484582ba1c0c0f8884506294db606f824f0599204640880f2a6d712f42955353a6a6064c16f5369809a091299fc6b1267d4d9e1639365840a0cba9a9d14f26a60b829b1c7c10ba94d861ce91b8a6bf07a40bb535d826a084c0d7535b8e561d4a9acd335035d4d5e1788e24a6ab0e4c8dc53538de2157a9a8c03d00fd4d3e0af8326a69b222c461534b831205040ec515985a645629a4c2d306b54d1e09082dea68b059c2965213a4261d42934c7a524d14d0e8fb82cca6830f7c1ee855ca67f038c166533d8e060c5299dc8bd0b954ce600a81449e831be409e8f40a66f244c0d853359012213a93ac17f0e5a49d40d8517791861dec8bb48038b0a200a999c29105954cc612382c9058e1e5499847d388ca118c31287d3083d4cc6102832ca65f12f488d52b987264ae2996c28f2443038c910532b81664ca63f3886aa5270a3402687d1106504ce0999292a64f1f2443153258d4e0b2c150913ea56b08ac95a5323808647e296fc3b125bd4c8601e91f500494c7e0ff810ea63b00fc1f7531b8d261b6228cc85103021cac0f885190a8d4c660c7859903b948ee112923aa62f04840a5509da13a3f1271fc22f0f664432703ce3f04c6381a98ac5cb21d24afa989c8ab117d4c461df930f83624c36404885aa617033c0795309a5420f9a983c69b019e4702982c683258d16963d985a4a6071ef488652bb8f621a4c89f52b18d4a4ac295cd2bb051e0f340f981f725714c063df91aaa4831ecc920418b8312062c86c52ff8182463a97ec285256f05fc95b52fb8312062c01252b787124ada8d8c22d23614be60c781dca5ef0c8c1714811a1ce2042444c8ab11114bd647486bea5e706240a081da8ed71e143c6876aa5e31a24977c7e711c94bb673c8e6f087a39ca975c40f110e118a974c28f05494b9e2208fcca5cb1c343cf52e3881e4b8634f8462a5bf1cf41bb92dd8dda1e7a96dc7bf07994b6634f82b8a5af193496ac7c91031204e86b847e8fa71f4c40952d3806602da968c05b00fd4b3e9678457088a3f0a967cfc908823f7a966c67505354b2e3a08378a5931cdc2cb876aa58f033434e91c0a58b0a3c93e81ff23a94b0e0bf838103614b061c787a7077d4afe06680f2a57b16143d285caa5770a3c3c1878706f207fc93e516d918623b487388bd2316033434e916d0fae09a407a52b9a4fa1e3c1bc52b78e5a0d7295ac7bd0bad4ace3d392aea5631efc36d52af877e4ab63a992ab91f22152954c0d923a51f8605b864d0f921f82361c0cb03d61b0a90ac7a9242a46b2953c04307dd49e63d59278a54b08c42ea52a383d64a12950c82110d54a7e8c587e8a53b165c2ea529b8e62103c2a4529980f6030c085529781a2119294ac7430ac54a4e0bd81aea5231a44301528f818602f4012528d8ac6158425e85b2a517125491d52398d3648e2944c0cd25094a1e02080c8a50b0efc92280f2a5071cf40c882dd06f54a0634e9278a4ff035c93ec28f059549ee8a7837aa4f3492447986bea4ef1a0c3d1858d03021cac207875324ae1522407d183101d49d63a989139016244a939c1870e620d72938c1870a9149be14d82a8a4db035c8e9526b80b2095a934d2150b9545ce8b981b0a4cf18dc12b52658c3e0fb22d2c22b0b4a175a931c22b221949860c785608ab712f42ad525f8d36118a92ec6410811496e0c0857924b31cac2a4525790a2244292ad1350d11) (q (ReplayFast.packedGroup 6 0x10ce053867708652b56241848915a92b76565848f15b94c463c487970e351d3e955874ea5db170c2e08f86a5b3115c1f452cf81a24b6263ec5c30b8231e42b58c7ca55f228c43152a38f561a6c110848d24bb46741e052278f5212548d692270d8148de9948412a33b48dc42c512fa5561d4203bd14300ed449618c834ea0db170c2e0812309a53e1e1ef919c9ee317042e28f338cd610aa794c05b08093c963d287549e1b163424980b1042a1e8c1c792a326213bf63a1819906f13b663d3872b255d3a26330861128e5399e96792ec9ca708d413f4e4f80ca4972726c7b70e45192e993864a9c93099c3264e478cba1a941454e358c6e20926f8c2f1060a37c2706c6cd0d2e19a4333828a9c1718d42034dfd86be0c6416f413f827e0fb26fac5f104b137b6335842e9baf1bec3418648902b19dc21844118c0e51941f5d2d5047904fe021803f008a009c00580090c3e0fac30e813f09c6104225cc3a3055d126633084471bd6104c89286848827024422380b28823523c20884e11bfd10462f386050bca104420984b909c23ccc137842f047a117c40b881f0f8a22546f48f2b08d2126479d467f8b52063c2d944bb831e158a25ccf451e621b841379133086210bc40b881f0a7a117c3e288970fb637a4794840908d2145479c84bb01d600140394413882613847a24413888e1984048826f047a205c40f881b10da1f9446f8deb083e44bc05980b70d0a1a2422f853d0ae203940ce86b50e8e129c2d88f348823138472f413f8bd2179c30285e5004e0034005800907ae12bca49813f102a104472e8e5f0dc2104c40b882f0f8a225c1818e4f0972395433088cb0c4a394c20482f11c9a19fc72491bf22360d44173467f8bd200341af911b05cd12e6218842f0a7a117c25a8de90a2a1024729441384de181411e44118bd2179c30285e507ae12e47a286e104de104c7948c330822205c11e44118c4a1f144658de90822117c2178f30882709bc37084090a2a0bc4781823d0826205c79888971bae10c2209c26f0dc20f5c11e8817112e30cc25a84131196189c76c82fd05c60c6478644b98bd2179c30285e51bda527c137823d102e1f1425c8f3b29423ccc217846908be37a479544b984de08f440c87c9102e0f5c37084b9294219fc2578f25081223fe88d82e289731b84137823d102e225c3e28431085e14f422f84b9096a001428a840911fe3b926f6c6051bda205c8994ded912e179c6f68f0528fe528429e84311e6537b6302826f047a20643e4886d293e0f5c37082f11dfe37b477d867f8c4a232c619867f0c9537b62f284072916117c77e8deb81221984a4e4dd78a7a12d240ac3d71bfa37fc6eb86e10bd21814178830305fa37c46fa8df305c60b9418c835106be37ac6f686270cc62054a01413f860a04fa6f4c625009e0fea412c31904b11fd639c87668613189c9b4413f8bd21814013800d027e37a418482ef1d111f1e312864c86130bec74c826f05c60c2418c8e670c4e01341229487047904fe08b85e9004e00341eb813f1c8e09bc17d904d05de409418082e305ca41b4184831906be3dc47c38627009a023c12288250f8d04fe2f48605004e003409f82ef0602389c71a87f505ca382c1a8835f04c6526470647f585f60b8c18c8e2e827f045c302802704de08f440f87f50fb605bc6198077016204faa50c4471865527e2298c32a93b111c20e549b86320b8aa4bc68318a1524e2f485e5001a0024a498f43292e145420485171e4d525ea4b8c4aa933198c11e91a72391525e257911b05e20b8c7805495860a3b4aa49cabf292305bc1828e44a91f138c2708f42a91b11641f2548b8bce17942348407002610ba87ac0910cc2111c87a841ca913186401c823ca90f209440c54858a96478aa41c039273d33b621f8ceca903085c988547f82361ba425c547d887e1984344547b8cf60a9aa3cd46b28ef33e41828d60a84b00eca125475801a006c064547387d244a4342547187ce486425b546f87620ebc06283a4a8db006c16f546b87620ecc9a354698d064702a33c5f705c1438633190e0a26b44d434254658c4a1ae4325546381221072977c0b725de443aa30d1010839516641987e5280d512e1d883b528b5347668e93ef28b20ba4a258d34a8bf0744064530980724c2411e545d805e0f9c3ec8072a8b70abc152866d053551661d983b5220a09dc69c54578cca20548df54558bde1a5a41bd3eb106e1f5aa29c66b22dd51462a584d0a89f013c03a544d801200540a5544b87620ecc1da944985c20b7c2f8801504b5511e04d829aa88b07541535443811e02ca950d2a107c94b5e312802d25ad51061d883b5287f19dc053829aa87b198c465543b8cca1072a1cc00d07e550de2f7842e8bc30ff42f084b6a86b1eb42b490cea287450c11e54338c1a4b5e96b823ca86316f406881f0a24b117c0729124a85f205ca16c7c511fd4de69bc8c45090e298aa15c64100ca096aa14c66b22d1509e30e83f0a84b01fca11c0130191508630e91faa83f024440f87e5016d5076234868a87ef18941fb541b8a9645a2a0cc05b0811505e04a8665083d505604880b6a82719ac34b54118c3a4fcaa07c7e30165503630d8880a817127c0875409a5de02daa03c08f016d501600d814aa807198c8e447e38fc6206aa00c1d121794ffe312804f07f9) (ReplayFast.packedGroup 6 0x570625f852aab43162cad0414983fa0522adfc23504720ca2adec32f22c6446aaddc58b2b734efc1c4817f26b1451601691452265536635694d8aa47417ca919056ab6f08c49ce4e5f827a02c472f55b58a56149c0b28406ab670f7c1ed8526ab63059c197911b2b5f08e41ef86f30c0524061238900ab5b00ec04155ab80c60cbaad4c237046a54a2abfc225071655faac3c52d2b0e149aad3d29b2b4b222497155a382722bcaad0c7511227244c0d7559f890630021acc72d06b11d562c386f90ea956764218314ab37114c21c844b20f245bc759520ba4d6482a8b0c7ad043a16048b0938aab3304dc0d9459f8b3e49828c2c1352309565e0e98efeab2b086c09a80b12309564e0b3832ea30b0e448c25591826a04e45a2558f80d20a028f6d1ed0b9556360f9855eab17089c4b055898b42144aac3c16109ad56160fe832eab070024203557f8b0655faac0c7ad2aff458442f557d8b2e1582647c533191d55ee24e922c80ef00b403b55798252083a820d0411d2e3a3421f8e8eaaef10fc48451a7a34e08f2abac02d2266013c8a2557382ce0cb2ab8c01500fd4a8601c92a0a1d343a4077556f83ea4432aa9c1292aa555b610b838f12155546083955102154d6e4558854a66f4e5c26b47e380621f8ca214001806200043f1c7e3047937fe0c0933726b537c609a817683c737c46ff82ef1c4d06ce0d981e3036955ae01a823caad315949b151858b0a4af48c281b490071e944015567880e037c1635565aa8a019435894f0a39f473c99383e2aac7064486c556180c20962aafc59526c555768b1832eaab700fc03f5559950e04d457755578a663162aaac19906f555160328256aa6b0184aa24c2d81b654d2613cc2d156e14cc61355318f1e1e1ca98555386c20b92aa8c22f0945553e3c387950e45553600580130105552e343820eaa93016402b832eaa8f24740434875a2522422414c82910ea452aaa2c31f04b1550e2238462aa8311bc0328406aa7f210c9d6553d809e5172a9dc8612a731f141fe553783a6021aa9ac09b058d461e235868b230d54ce1028106aa6316843b2552f845a45d2a96c04f00e554ae9cb84d881731e1c3ca871a816b11ac34540018172000405a4073805e01ca91bc05b1c151f66019923707a101ce03987d9120954a606b82c6aa4f0b043594e9d9d3a10fc74d5525844e043aa91c4411d4554860f981ff020d429e84990a708823b528c3c6b3230e10baa8fc22703ad5476235916eaa37016c203464b8c960f92a8cc227020d545e2f485e50632209400a82e68edf08d43b754e5805a5392a2bc3d528ad4cce9f19332a7b31aac9ec48458b762112898c5fd22613d0e1108f42a96f183ca5b54a580665292744c43f1d11428e2b590a2906f1a7441b500d80c24032983c48d260d4ea610c93a8a60b124c98252818f564a02944c22125113d062c58f4090070e1c401551589e65422a79c63129e5535e11194d6aa2700c411e54658066519296cc03325b151f6308947ca8630eb4a1852e381a24b8a94dc18725354afe11092bea517088c945516b875a45aaa88c6192a2153ae0b194eaa26700b4899430984d20c22a06c04328194efe1c493bea70708ac9c152c1842e4b0298cc22b26314af610c92bc923b1ecc84543d187a2247248dc3d11235217e3d6885ea35f03648d7551180720f92a87c1f303fe0432a86d50d2a1e26ec1c08982aa1f0e0c1c7896caa1b26bc4e6838912dd542e27a83e6aa1318541f355078a9610c29a2c7152689541631886330f3d540e2c29214a76308a49d854fb8b3a53eaa80c3971dfb0a3c77e54ff8b324ad2a7ec09b012e0b2a9a6c5cb269a1192a7dc4bd29f3063c2af54f78456174aa7ac063080953ce333861b0c0553c631c8406a9df1e743ca85c302ca14b4a76c05f041d53ae126832ca9d3124424a8c3aa9cf319480dcc530a6a2b227a1c3b9231a1f5a795c22701aa083a77fceff05de0c1480e4eff9e760bc477f4efb9df60bc41778f2a9df73bec182901a9e033d0c81183051e013d0e17882ef1e855396130914300e132d668e82611969538e96e82e492c3171406c820e92bf257c4b08602a9c3085c110821d1445537e45a889a9567537c09e81351565537e53c8139162d537633b80a70b3e10c2a6dc39f236153663548602a9af033424a936f2359433e3d690cea9ab033c246869b08c94d8e1189362a9a702942a98430a9a31e1c3c78764a99f1ebc38d43cb84520f2a913c69b244d533610c81aea99708640d852c3842e4b0a699cdbb26d234caa38c03928e1532628b93f8a98f31542078c34a34f469c08854c5851e4eeaa61c35f05952e3e2428b8ea27700ec04d913aa983073c85e54bf86320b82a5ec61f222950f6303943ca97719f432454b9a64e473aa5bc74b0df552d61e884f921c244a448e54b38036051287bc04d21ed52c643587e7288552be0908144a95b128c6cb54ab894636ba1fdc46107f552a64368deaa267183489954a78c1a08f2836c50320d9529622083e4a6534ca41f2549d911a118a3e6c3d5293a046c3e654a38a8615048e554a1807a09d4a4fc059010547e602291f8a93b14fca3f549982420b92a49c78903f60f341a743fb80a618bc1fd548f989614cc62747cd8f9e1f32a43d119083d50e62f49438a8e7187c8fd546588820fa29b4c5c10b8a)))) (q (q (ReplayFast.packedGroup 6 0x113483b4eb19d6210d475e56e196fe2df42478b72adbf003c00b8082adbb12244f34c938c621aca647cc8f19255b6e21a8fb0adb313bc276908085e73ff47ca82f31dd95b5e30f93f28fff1ffc1dc56b580b25ad2b6ac1fd0abd5b4e45a88649d6f10f475b4c918aee160c64856d1974e2eac1c08afead9b5b347dd4b8f88a2115c7e24b8396fe2e0c2478b8e89fb13f477984f91dc513f627e84fb1f9d5b3e7f582631ea95b361318f4cad971b2408556c983022112b63c21711e55b165918b2d090a2c82b61c22f093a4682b60c0d7020d3db613782611ed95afe31d8254991f323c57096bd8a5e2b92647c535191d48a63d492290d7d549e08595212a66583a479c8f32d192e662988b989bcb18eca934dd996d2433c5be42679bca099c6ec4b5d95122dac19d8b5cad7709bc7114b83971612245c156b98c7211bc35956b791e6491ab45d68b187523ce4799688a8770254a1d51cd89c613c48574f3d89ee13bc2708f3c9ec7014c8e64f0b846e0a9a646c53319192e1e5c3853315113c1e7838f0f09ce3c2a716c26b1c01382630b90029c073d8c701826d04be3822701ce031c593d8e135826f04c23d8ab5ac63b04ad5ace80184ff1de1380e1318e0289d7185c30c8fce89d313ac27f84e9208913ae81d84eb20655ac67e784f71dc55abe0208503241138ceb568e331c415ab613782611eb13d9e1368e209c6709bc1318e009c0b3d9c71982631c093d9e130826f1ecd5aae31896a98c361972b53cfd708c23f82a72c04d29c95a965b98b7f090a2dd2b51cc570a622b12b4dc3812d355a56b4a8c38a9df2ffc1a28aba9ed31aa48b4961c9c0f3da47034c478906311a2ebc5a10bad42ce20194f12d325a8c2a794ee9ed309bc1308f689c83137c2798e40a10b42cc84984e1210942ce26f84f32165558e11c9562ad4753c4b4c801509ad3d46027804d1ea15936379964c9bef00d46fb52f18cc6023c97880b2abff10e42258fc294ff29fcaff56a198162ffcb4fc48f181146763d5919d24915a762b68c70ad3705fca405615890a4b8aaffd6152bfd5a663ca86392b6a5822b4bc225043a2b12b4ad0c318c54b0e59592c317dd5a4e10e8962a66f1e743cd9336ad23087410b8a7aad1f06042b694ccad1b1eac1e052a18c324a82b45c48918615a263d586bead0f1eac35d56858f561aecb41c8f3248d5a060fa82050211417682e8449086e413a82ed05d086a414a53fd615043a085c53f567f825a143a92bc57524ad244e396817f122559f605582a49227244c3a9567b820248b2b3cc3df00220f64011850b828a142ab3bd36b0b5d586e0c9961aaceb130c2d9503d888240f2b39c5810b9559c6337846b085548c63ce879b0ce20a6cb14809f041d41d62cd87649d9b088c918491f9d9a41d448f845b08ae41dab37d35b253559b62cc922aa4af1e9c1c1929b24ae4f7aa4ed49d10b548c60588583246159ae03f8280acd308dc152424580a60912b33d43f055149362c5924ca5fb211c97e56658d064f7ab31c5a10ed149862cc9260abf704d4afd566181360a9a0dac213026a0e442c681b52715597e0ea922aacbb0c0479d565b843a084c5165659842604d4b1a56578cce1a5a5d1cbb1070e2e8ab2ac18d072e0ddab29c58327b5594634a8602949b293452a5563aac60092abfc7ad2afd43a687485caac9f51d489e564d825a135ab25c5970ec959261d282a6ac8f4de452c5645892a124460c5643807601faaddc21505a656ea9a6c7a5269959062d192b4ac7f07cc2eb563da846101a526c48f1499450e8a18074ac77048c2845639801e00740645637870e2c2aa11c00928450af606882bcac6b0b4cadc56338ec648bab18c38517c558bea6d8696aac71e743cd81252af106560ca9562ac5b08bc06c849d021958ae3d583bcac53028cb0856278bea17ec35956258ada305280ec2ed2039588e80882f120c90c4e0ab8312ac431104790561bac36158ab0fc68324d1587606c84789e070bc4781561b8ac213142d9561981aa019a267c4cf0de9585e3c7829d06ee58428a3c02d228d54b621f952cac2b089410c821f14f1584e3ce879b0db95846338829aac1f2584251560d844e0314083560ba45e128ab04c639080554ce0fa9532ac0f03540b18066abf31794afc5605802e004c004824d21c6019a5ebc15902ae2f5a898d4eb22614e66ad9939896230dfc1c5838d162157160fa95c4ac0704d4adc560185520abc1cb829aabff2ad41098b1aabfb08dc15455fb8716574c0dad30d0369303e6058c090912123c60755f98bce1acaafbc58d0af231faafac2170716574c98681aa898f1e3c3ca85fd0dea131c01255e78f3a1e3c3cd87872bcd57ce1bd83a4abe319bc21755ef81b2128a04cc099012e083aaf6c12906c20b7aaf5c05f080d530609194c0abd3160c5c255e7a3be096aaf2c13d14fd4c7e0f9931eabc756bc287559f9812567c5ff55e183fe0deaaefc2370472271caaa89aeab8707d4ae155dd82a20cbaaedc18103e1482e905832e960f04d409c8b06a1fb160c87e55d9866209f29b3c237046a08e49b34831871620c2aa0c6392a81575e318865cabab005c20355d3842e0e2c1de55d1846a09f2ae7c5f10bee1acaae6c59b22cd572e0d781ab08a2111497055c989064b8aae3c32b0652058c12b55c5840a043aae1c2050219) (ReplayFast.packedGroup 6 0x1814bbbc0390b7616dc2799775aee20f9abb9c5bb0b6e13cc1f19771a55e14da20dc5bd0b72106abafc867114e5d7abb7c50323c552162819484aed316e42db9768a43348641f3576d8b7216ec37084b4aed703fc4b054df8b7216ec37084e52ed6537c25a576b8b7216dc3a584e50b1d5d9e04e8024921316e42dd84e70dc25d9c48457698e96163abb3d21909695d9644b88a0aec7229c4395761812e027441544198b7a16e43308418aebf05bc29c43f78b7a16ec1fb441b8122106abaec4db07dd5d6e43688b2aeb3048c01257578f7a1742369cc3b186230e43de86d2aeab187c1f857538a0e5c4a0c1c82f01260a340c187c2ad931ed41e45647802a093416f441f8cc2107aac0c82122654de62c2838f25154d663d485caa66b0894ac052b7ac8e4de461c848b18614a46a1f882aa3af0ecc385879ea1831a349484815814e205277cc52312c11fde03287f69d0b195c329860294bf1c2438e4a45a182096a403c30505e23be200cc3cf069a0062077c21b026a02c40d98805100e1fec873817703de03ba088c2f11d0900663df86a7079e46e40889205053e0b24348868d27c600623fbc641080d00661a480192e8e1c6a250c7110a59044635385d90d9a4f840884499a5ba0b82088c6a7079e12843df92b9022216fc1d784990c3a220400694e326c618748fd975289430a4c25044998f7e4ec48dc839f0d4e0f3c11893630b7e0ebc3fb86870c6e29142d88a5f041e037c24c4a5f8aaa0a2a522c3cf0d0e4ec495c9363046216fc1d7859509420a4415f820f0336047c9cb850e8fef195c3fb47fd82fe4adc99a93da8fef1a9c3df93b123720e7c1e7936302224f8c2df83af0fee16c414586532a6e1cec2a691d713b2180a3fbd1b927aa17643df93b10d4e0b24142814f040a032c118930325720e7c1e792a526c61594240837d0b7e165419887bf075e0d24145972f0e8a529428781310fee1ff45f98bdd1592316c6308b2f07520b4c10d96c88fef1ff43fb8a5f148a2f5e577806f14f5291610a8a4494bf2d8c0378aa8948b05fc9ac92b68ffb29245308a2f14be289c52283a9030e084c16988448fef1fdc53d8aa9153e0854b1a47f784362f5c0bb87f70ffa211c87380ef2eaa4adc0588beaaeab2c1458591591651552eaa5814e9e433cfc790843d1e615d4e182975185e23b72ba7cffb1fbe111c73c54a58dde1bac3cf40db9bda1a2c06d82caa803140493252a59c1618d4af58065029d3a2631b825889430b24165805d04ee18dc24cc34904b104463df86b5022244fc902849b0942179c30e8fcf200600e495284990b2a136c2158e891fc9128608886a727c21efc088913f094250040428e24a803044480187bf227e128424d920528023f3c90783ed110239fc00591a708b6111c7fe8fe50b2a10b2a00c11120061efc89f84a10936469c22a8459087e3ff473f8fe5093216548c951a794b22dcc0378aba822346e435382b10f7e500436d849b2e9e0b2c06d8ded0d2240047f28f81234e3f3c15181111cfe20cc43494a4a34f18349f994bd07e2389485c826f234d5d3e14f91b8a8031b342ec4499ae9a46e41e786a70f7e44fc90284a1093239fc0ea942328ea0a74a0082c91de60bbc13b8637104a3e6a24cd21d20063f3c01984590c2230cc1f296b109be218443588651fee21b43f388df03a616c42a584991fc95d361cf91b8a54b1efc952574b8f6e44fa90fc0d1243d5d2634f82410fad5d1e38387050c0559463479650ae8b4c0414e923cae871a6c24686bea48b0884922555d8e2a5572adec70b02ce56f2ba0c5a10ba15cfe384871aae7b104c88b8deaae7708840379245a48a03d2b9cc49b0d4a1ef436d57378f7654bab9ac7af0ec95cce00e8430ae63148c0318408ae5f1c2429656ef9ffa13b47e75565adde09b61369564ae5b18f43cf571da7ce5c72b95ce4f059a1ac4b0457298f721752b93d3e3004a47dc02c82ccae4b08d41675723801e005c040572184425adab8fc221077d5c76606837f17e557562fa95d4ae3717c4af544fd89fa3f247fe84ff1dd95c662469284addf5bbc7d5571780b60202b8ac39d23555c4e02283eeae230e343d3912f27155c3e339842aae1b169c3b6570b8f1e1e0c36a555d82ce4d1488d951d2ab95c2605582aaae0f1e0c3c6871aa19b43347db57058f1e1e0c36c57038cae194c8bf57018f724432b7fc7b70db55bf601f949eadf718d432e56f98cd20a2a33fc67f2a3e16cab7bc1a503523b825b8c61f0d2d2d865b18aef07022da2576caed16e20e245b056b585825ad2653c7a90f4a30ba652cca5194e15e45a956f598ca30241c78b2aaa173f2c73d84411fc100ae015950aa94b182ca52500d824a40326f2c6711bc95abe0e896ae8baf1ecc2eb565b8436596aae0c70d2b8155f639b957ca52f1a7c94b5515805e5452ab9c6132a25167e39b859eaa8b1c54ab9551d8c8255129bbc66f2a390e6e1cd9376a94716e4a5145198b721462706c61b1c19391e2e28e46aacb097c7ac463b8c765592b79c46f29e15aae36296aaade3318c62f856d16595bbe1318f4aaddb3eb47cf84591cd53b167628eb19d62112c22984391d4d52c6a5883e4add7003400a8082add3098c7ad56e78c62187432e56e58a9e066ab58d6b12dc713cc27a8ef2a0ef04041574ebd905a215a758ceb10876)) (q (ReplayFast.packedGroup 6 0x367e38485268d5f0ed4357879e9af318d42014cdd8f66165c2e84c43832e35e2609c03b2ecd27d61ce92da928308b41e3477d845e174a3bbd2ab077d1cfe595813515890f2e1a483ca8da71cec30184230ac119260cc874306ed125e1a095fa884b18d4a0c41ed946e124c5ce41e78902358c3248c43084a079c60985d1221a165c2ca81f503ee1cfc0f68d9f07da20ac23c87950d5a1aa4352965707b614ac36984c9139e180a0f6c73f084a1204609910d03f207dc0fa8c430ba2165491681e70c9216d43bb81ed13ea27cc24b4777928224fc24bc4970eee1e54a6c84c90a551dde39d879f10561c34211860283db1cfc21284811826310c2e885950b2e159493185d909262c946018c530efa07b43bb838f27b6202448887530cf6444c628473f884a310c2408c130ba216542de8c3f084a1204609910d03ea079cb97873f0c92310c21284811826079c1ed8cdd084a1204609910d03f2310c2e8859503ce19242da87092f2e5e142a683ed223e1b4a66ed10d03f217442de85b513e21c24bcb854d09921a8c3cf473f884a1204609910d03f2310c2e885950b2e079c32485bd0b6a1c24bcb854d0f3e595c1f68c310da7358c3248c43084a120460985d10e7e152cbb986d298271ee421244978be217d41ff8496966b314ca4b8c3283cf10943dc85bd0b7631042128c43090217442ca85bb18961094240910d03ee310c2e885950b2e498c2ec86491ac652cc1f686d310561aa4352869703ce1cfe39f8cdd1b21079e0f681e70b76304c59a8acf071e4b04986924ca96710942408c430ba2165c2dd8c5a9b3f367c36953cf89ee345a6cfc4db07e6011427797870a9613dc2708d109af3064c012489589de5e1a369c4f309de13846ce854b1b31149600594b2884b16f42db8c45188619242da85b7090210941ef88950992278ca6c84970a420ffc39d8603084620ac10580d90f3e298c3db8c63092630e224bd4d908ee11f421182050942180a212c5bb0b6e315c62184812f3210943ca878f08ea4f3c295442589025e641ff83db188619242db842513c61cea212cc4309025e3c102882b084a0584bcc840107b6125c3248d630a4a3724369976d0f9e219cbce84971ac616dc6cf89e30c2a0f9c01380248a4b1204bcc978f0a4a16d4103879f040a20ac1ff83db223619242db979b158a2f6461c87b718c6469438c87bb2d3e3194a09833b1af15e762db8c39158a0fb41f8911527e653ecb408b2b14c602c4666816f19595e6e2db89e2af3314a429382050f2a11f2621c5b90b6e317462185b90b763152621c48118865e5e384852b03ea5c02956d2ad07795e4698683bcae675ccc301578f8e1214aaba0c7b32e8135e63418d7898875e3c3dc8c432f1e12042ec85d1245a498cba085650b7207b43bb8c0718c230dc5948a61071e02c4a404c43af1e12043dc9263188616c42e84c438b721204bc797952f221ee488681f907be16f42da85bb18aa310c4ef87092f0a1a94b81879eaf23317cbc88c36af2b1ee4916579189262982bc7c5b90b6e3172bc5d3f302151b4e26d86d2a52b066494a563f8f66165cb1f957c99bb10e46d0473f8892139c226843509fe36cc66e8d0b2d5e36c239dc73b0e7e180abb7c0d908f947e602283f2912b16ec2db8c569127029421848918c661c3430146d39b920fb42738d9e892f358c44a91f90d7216f42dd85b70da65e2cbb78891089e13bc24b88930a6d5e2e2dd85b71b321384bc58536aedf1b4cbb7578380860274064576f8c92358cbb7977389ee13848fd8d10aedf358c32488d91142225cbb691fb2f1922466e384e12f1d1b4e44a86b9112219ec32284810da5224644a86b91122358c8fc844f08a65dcc6c88d9d19ae152ca0d85f72ede5dde1828d02aee72254229844f0c925dcc673850107d95dce3249114a3f31824bb948a589de367244acd632eee22544529791264647e4bc157919ac6192426d97910a02236445088972eda445467257918c925e44bc9c3f10a195e466b186490a0a4454bc157818f721742452d7770c920fc4bc0489391262292bc7c8a31b8d5e2ebb2976caf035ddc44a8d632f025e2c26d88d909b6228444b976d2f1a14041828d14af1b0c14688578baeee499444a578989ee32babc3c4f71a295e062b2845124ca14342dc85bb2f0122566b185bb0b6e22546e884ef0a6e5ddc45088972eda372c32497890a0a5e1abc4c3f3008a5e1e1828d18912b5ddc3248d630b7616dc8fd8d1909ee14dc4508897112a0fb2bbbcd432eee358a451d76d1132228c46c57778c125dda210c5bd0b7202543328420aef31ecc2e8575b88325d6cbb448918b7a16dc21c8419092e224443d4649aef2187430f84810dae1922bc2c7b72e7d5df63dc973e8c935df4bbc97850d72187c30e84810da6358c2f397792efa1924bc286b9089e10e46a38d5722d25e1c2ca92a6af0f16dc63157858c3e357a46cc5bb0b6e14da369c5bd0b6e1b4a324c64911b20fbc0229783860a333246cc61f19de16e42dd84db11b2225cbb68ce50a02339c2279781986a12f461b48d989b616ec2db88a10a6d192630f86050c92357a44ac4db0a025db46e546498b7a16dc35c8453092e224444a88dd11b21a142ef8648aeff1664a7b577daef218746ae4d7b860635eabbdc6f921e95de66a197791ac55dce2259772aef3) (q (ReplayFast.packedGroup 6 0x41be839851720dd49d62499274b10b1a742479228b10756ccc404519874e146442d92c0b1032774c3fc53312ad466e207919ab0fb1c2c38f587b84c2383a0d7c217030206bac3cc72b0f4e1d42c3bc2132b7161d638593c6b0e7080c3cf58718e160ca2c37c18d06e54f9630c93e4b0db1eec8d5415b82b612548b6545f803e0044a2f586b8f760f22bd8c70b2f6161a63c687830e3d09163178244b0cf074c287586587b60f74352849b08ed618e14e92429e0b3bdc7824f638cc23d8ac30c21b00de03d2c2fd0e71186172a8edc2292f79203e0ab83ab101e4d72767c22927390e8611483a123b504460888eceb0bb3e541788ffcb0b707dc9ce5859873e0aba481c34d2f89222692f88891205568609e86f92b4107962b481e4a68316649a0585787124f7ac2ac6b107b60f74071847eb0a707f40fa81daab671c24ad958518d4a11da9a0c18f26814a7e9d7929f259d42fe07190beb09f0d241e4584d86921c2c19581f520fd612e2f285f10ca65eaac24c70b065247f4ae35847a54e5c4c0ec5845891e1a0c91453db919e4cfa86ed3db0595410e82182f520c915662ac819b07464372c21c3031e0953c699f94f1059961063ae87570f3d59deb3b85b2b07f11a46f6583da94a135ac1dc7bd245548061cb9200b0732bbc4018b62b06f12245ba5835843215b48f6583387064f7ac18c5690b0615ec5a0582f81b2127c086582daa9a0a6ac15d28d0b5d60a61b382a89b6b11642208db4b04f161410c9268ac070b4c109858d2c05609631e870928310d9e33a83670535608eaa6842e883b117c20e582180b64e52c0fc5810af62e5ac0ec05b2b5956c633386690f3d51562f29454a613186498447158e2a56c2c0dc6ab0c0619b41655819ab2204f45405817a0ba418482884571d3d605638593c8b0271ebc39154f783a253dac06d33f2be26032c08c12d2235603e0fb87870595603634582c8b01714d464f58098982601e0b0978ea3a30e94157442781ba109a78ac39d23a13c1e3dd8f06954f2ae41c38aa69e23601c78884f31e29601e27a84f720b1601699f868a8feb1ed43fa5033a066138481d58038c7a1c24205580182465e8abffc70b065d5ff62d985af0a96143abfdd61b0b5d4cf62fb933caff30364069842eacc3598415757f78f0a1e5436d57f58d260a9a213c4271055297e3dc8a5eafe71ebc3b3878d299d5fc67f784f31f895fbe06b82cc827f04fc1f757ed81b21a9424f882aafd708642b685caafd3124c9f555938e2a564abf3cf9b05de3bcabf2c54b2c995166a2c9402afc70a5c9d3c74106f54cf61499110a2b30e1c1699159274e4cf2724c6271c9112ce02783d70f8a1f0c25993feafc3145426c57dfaf5e0cf22a8c6730aa210c2beec4690fed5f6e32b9746afb3004c21657d7814211b4216570f8f1a1d9aa5dc5512e1d50de12c910500ba0b2a44cc45f0a7a10aa2f1c5170c4a0f4c27086e1113200141fe88730f8a21bc47388d50bc652ec37d4dd7a91611a44408009001650dc20348998dc218943078517096e226444b87c911ea375aaedc469080d227e1eb804f0a2e001c44f84b6a5fb1f146f452a388be37a280ac54b09ad3bde1788303060a3bda782cf0505de0c0480a4f059e2a0bb478250f3819e085c1d385bd2d1a4a8c42d95db10b223b442d888d0fe21eac11097430d36033c303846301e61984056868921e6107a93ac21501624b1a400c58d24ea5f4c33d880125fa0a9abeac33b11e55f4e0bf8389036137fe2bc8dfeaaeb09bcaba57d18c361b3434b52d989f24b62be7c39f07994b962e192e4af9b4b7417357cb89b6021c27e54698f4651a294dc5e90d2d152624696b683cb103c39881872536152445681e51116118a4fac22913e95f2628995070a1d5d660c984c50ab92b761b082e681ef00f4bac40f181e2079407b4adb8756055c40644f189e213bc7794ad595aa2ba4569848515b52b5656a8adcae331e9c0c0857929014c4e06797188a93172c9898548a1ff10fc87f537d870249240bf937c8ef31de41ad57c78f7e0f22766c4911d995f161cf96c8af871fdc9a256658f465992be0c7bf2a5d5efe116907eaf7b1eec1e657bbad7e441436d51818f764ec21e5c7bb079542b68c092e2a1270904066869d0fae4a7c07a4f4b84be09847084e2d9c5a3d2a783c3490e161c8a76ac4e91e0d3b1e8498ed51d66112c76349c19f9e39fc2268fee92b727044df802492b3256c4ac8024a127424c22684592159424e8498453210140f63358430a063195432c86029d2340c47468e91086a3a3a818d03d206210ec817503d889a40f2791d7b92bf9201e403901905de3c8a81bc6190c1a40da764c4df09e63b22bdcc5fb0bda1a5abdbc5f90bd61a5ab92c2372e495ed61159700af670ed43de86a70f3d5ec632d87b706961c8aabcc3b302be55e4bd7c70b06555eb697d81d6af571a8c36a57a989364ad2bd3c469246d44d630991352ae55e9688197a3807a052abd0c21d044228aabcfd6510ecd5e7619c82411e955e6e3318688adef5bdc72581a71cd931de5998c770b0a31cabccc5c30b8a35e2bc3c4610a2e3102995d411262124169958904aee7145c9ff5767891e4d62afdc61f282552ce2528019094d525e02180c8825f064c09752d78c1a09bc96b53dbaa3a038c3fb52ab819a2042926c1f522e9) (ReplayFast.packedGroup 6 0x1a643c78949019607fc0fb820526ce0dec9ce87a9126a089449989310b6e05740f283ab1296210419993350ad615f418643ab844a0eac1d1892d06660b4c0bf9335108a15fc2b68943061b24fc9b5894483cb0eac11c8235046e40447c2830d1ec9057649a8933127a08dc1be98a1070659a4153894b28a624ec2cf81e51289007e00f98a5240e265c11c8235046e4f8c16387870f1e07fc0fb837b02ba261c4c483cd27620e7c4b488031329118e29689a482bb265c00f815d13790e6e00b800f00fd057611b823530b60b1a00fd8a5044603942db8997312608d411b839b02ba118c945801f27c60b1c3ca869901964d9c8e589a288c70e6c1a9c239046e3e441a98f7882bb1eb4c4982371406628c0ae837d07060e0451089812cd20a9c9f1945313fa1a642cf81e5143105760678223046a08dc9f182c70f2a1a643c781ff040a4d9c4d5815d067625920aec7ad074e217c99a885b0aca2234232846307ea1034296856114262864381815d29450e6e4cb98a5073608e411a823727c645c4163878f2bc226e2501d893046a08dc8b88a068737088cc498239260e48ec00f89b31d7e280c2b6856b12ee0e6c504401fa626007c22d89cea60f624c11b837d2e4a26ccb3482a7015619ec98358a5a766265cc498a05240e264cc518a1d0d3616f411c8235046e56a49f182c7128e62743ca878f019607fc0fb936706f626a44db91cb273a27228e5c3ab047208d411b87ab04423e447bc8f55061b0d54185c35706160c348e558a3846a08dc8b85207932e08d411b9171132e624cad498a3240e62744a4848b140d481e4cb8237046a09740079206b147265cad4825d276608d411b800f143a6274903d20722f127164e489530a662712922c0cf248962769d989973126628cc4e8946b1474ecc4cb9893092a123450258a1926a24cc1c0892cb13f1a6c479528ba51648ecc4ec4891279283e2c2923a941b1364286497992f2285c4bf8573141d25e6506897d0ace25e2506c56d0afe2832c4dc21d068a2782b92c239046e0dcc1ba81ff0f1e5c92c4cc93d016225dab37d2610b321e0c91552718e5a15d42079270a8d351a44bb898312de1a0ca4ec221003d51a60588215293a1a6c067931328d22732a4eca091e1a270a975c37d2cde0e64c4c949d016208549758a0914065c644e15899927a252c4a29277125959bec4c893d128a24b449a89330aee3accb379246b1335274058821525d6280c4e189b30aee1eacb4d52eb8d36033c98980f3138e4bac3f4549d92ee25f44b7869b019e103c110949d248d625e1c1971eb12b1214249893cae770d14b9d589381c61ac4b9253b3932e56a49f18235267e08dc8b882c703ee1e1c9d95891803a17ec007849b221210bc7334dff846e0a9c152867b015637fac47c67b2bf962368c188550771622e34996392bf9404e83482f12025622639b88bab10708e411b83991c61620639b8768b0df08e411b839730dd61fe05595fcb0cb123c2c1923ab0ab0314b3457cf873e5ede11b97f4a49b08dcbb2963905490ca61a48239046a0ca4193878524995d9611b94db26025bdebdc82a6ad1f086c03781768ef31eecb8a43158ef20c5275fc1991d7d59e6117891cabef0d3404255b3b00a54a2acec6b12be1478631b827923c1494e10d925301d9517e34d89e0a8170364a05534183a2497604e9286a25f3194afb8b2a8c9b189c30682630c9942ee2788eeca15b3fbc853c3051dd142563838642a10f31345f68c53189645645ea4081807e02021ddc7a7225e0eea841c38d167941e62c290cea08b43447df4fb980221cf43a08e849e9713cc27090829e5b13bc27684dd210d3c6eb7b8fb8834b3a7c83081a51e253afe11c82370e860dea759c217042a24d2420c931126a252c4998841128538b6b1c966894230e341c58b46941739cc7e184591fc52796a7083b893c31eac92e49dd8c361a5a4eac22313a312549634999869a196c13f497b8f6e48122bdc57b219d25ce34e90ad2d11257e7a58e2c92af1e3c3b449398e160cb2425c739073247a22fed03f1d2517e67fd90ff1fbd17ce3c687688bd7429c75f9079088e3aca2a4c331079d142e09a968e89631a9436a43df844e0314b6043dd84625f3a1edc1f724f90f6611f921e802356cc0084023ab3a212a00fc69b0a91004600f988107b628449e0801f00460f6400883df0a1662041ed897b0bf217cc2f585fd12be007c01183d900220f7c5058147026e42ec78e84dd1e350f6e00f83db2cf2255a1edc01f2782279200fd5b313ba61fc4f2893907ba4f54c3295b313ba007c008945f019206749a089e113a225cc1ed89d487bb56cc4cc89dc87b70f741ef84b1081e0f6c27a8f2ca06740cc27984df208941bebb284b69d73128c2568eb581b211fa4f7c7a7248924e6c41893913c927a615782a907260a6a4ecc7ab0d8124e649c89d887b70f641ed83dd07be41ba49cc99912ae27442ca84db27aa61944f0897313aa24e420780b11d6926663dc895709b616842ca97b713a227844f789e912e61a0c84a840f13aa6154abd8999260a24e275ac3db07ba0f7c75a85171d712766ad989dc92e725cc4ec5887871e4d74986938aa13f4a542d7509380de424a4abd09f12ad42561ed83dd07be425284fc53113b125ce2d18972a12b427c28b90949d573b2475584e11d65))))) (q (q (q (ReplayFast.packedGroup 6 0xc3c3c0497fa47e463415d4353937e0d4c11c823702fa38c400f83ad046a26dc4bf89a902fe211471682a72eca285433d89c9143a4a0410b87ab0d3a079c7a682b3061526fe11b8329137e27244bf8a15143a1eacb3e89fb047208dc0be8e31136e5a6c2b285773112285a4dfc9bf06a6360c1aa88449b0708e411b817d1c62360a4dfc353003e08d44df82b31e99360e6c1896c937f16dc1948239046a007c1d68a151e1619ec4df8225247e216c0f881512ffd26fe00f89bf12dd2856bdb817c848716dc00f83ad047208d43d6923f10b6214c0f8824311990d4e0be8353236238b21a9c17d003e08dc153867b0d260d4c4b789c9137f272c4df821914290d4e0be8237054e1a4c33d83531e4a007c11a8f5f1ea608941c0898112ea25a434e848f1e8e097c4794f5f9e4a08dc7af43539e4a08dc1a989c91ebf25fc1c08f7486a73c94716817d046e59a415380ab0d260d4c4b789cb137e05fc10c85832ece22fc8c1838503610d4e33d801f046a08947a98381130225d434e848f06a623cc08095d89ea708dc7ba4f25847208dc0be8e3112da26dc6c1c219047208dc0be8e31003e0a9c33d8693136226e450ac583310925f64be8585142925f64be856b12fd28562bc8a169427216c1dc499b9322266a373c85911da216c3f8801f046e5a2437392be934f1c9c395872d2bbd268e429918b10b60eb406682210fae0c440f849958f4e5c7c960892c85130d6c144835c82fb05f4010800f132a269c4c1838b028a268c4b349a7b0de26ec1bf8702932b0e34381cfbf05e2211228fc7bd22a505f60be87030a3e26544d7986f0e0625bc010800f12a605144d1c1351dc1264611c8235132126563818239046a263c4ce8991869661c24c7c2d3108b08e47c5472983ce360a28fd6690e06273428f8935018a0e444b7451f8e06273428f8387135d147e072966930de58e20bec703132205f428f89cd135e0e1c11b82a72cd21c0c4c485fb046a5b344df97d1281a5b6c7db451f82fa10344c887030bf608d411b851f0e5259a415380c52f725434bf68f4d2d9a0984be88e131f6e503491b8fb11f6610d423089f08e53147c422838d13d5147e4c8801f075a08e411a8237132a261c4d187a70a3e24bc7a68d3f1eea3e2c0668221312e0ad41aa885b10a607c49f48151061e1bf419789848a3f59a405587a7018a263c4b48217100108ee2998a1482fb2644381817d0476147c4b787031312615411a82370e51147e3818235046e147ca8689a330aa1ca6b3482a714265c8c71986cd29fe269c7a982611c31147e00e85fb046e147c11782a71f6a10bc98197b88a3f08dcb3482a71f6a514ca1496392f721664bd442438dfa577211dc99104861ca411d8a1f070626da11dc7290476147c2c0837f1375147e4ff8383136108ee39487032a1a08dcc2a82a50f5a089400f80ab0a3e0e0c11d93151265147e00f894b13fe033428f49a3932a0e0c4c347298e06543411b89cd13921e9477b8728848705f43818243139a25bc4e489a31def16044df49a38e0627343d282370e530a9400f80ab018a26fc49a80cd0446147e24882ada6de172a121c17d0486260c50f966901561eb400f80c513fe252c2489288848705f400f82350f4e0ab442d88550fe223e4121851f2cd202ac39480c51346251c066822101da37fe1308f4c9347007c0108017003a003c112858112760334076806f12b11ca64bf858112e9147e4d18992855b0efc91f969284871e9c0be8991046e090ca3d8752848708dc39689b712da48ec152823b818a26c4248893282fb2644381801f033a54344f58f5f0a3e07ac0bf817d02f626bc4c38923136e4b042c2885b10a62154404918b11f20ab43bd872905760ae4121828d106608ec3e842ad8f4e08e411b90110ea219ec15680ab036604c477b451f8e0626440ce950d13d63d7c28f884f10b6244496089af13921cb49df87a50b0a0bc43a8451f90121c0c4c8819d2a1a27ac7af82370a3e2724b3e93a88a3f202411c82372582215447c851f136e16149d494cd015604c4156867b1dee3c9228fcdff0b0a16344fd44678b7a221c9f487d50a3e119a7afca13033a4f547164dffa582215447c87a702fe08dcc1986e7290126b642d888d25c126464c889951eca26b411c823706e606344c1801f04821c0c4e6823507163d324c8c239046e0dcc0c68703132237fc1c6896e9ea750a47a94dff872226424d3c0110bfe17b42fd85f52e652646381801f134e37fc1208990934f08e411b8373031a0dd43938f651d7e26744d3896b042e15e48b84dff846a3d943818991066a0d3c7af4991847208dc1b9818d1d7e26244c889690f4e085c6ff5171ae321b9c9595011842e4aca7c2c57913f11c0ebb287029ecb08e411a823706ea0dcc3c695848e0708dc38196f6942708dcb7b4a03869a61aa4d2c17f2b4108a611492f8934716044c746e78cf65c22144c2890dcd265e49b806f12a9211600b8235001e3d3403e884184c2384a381c7bf276238b22cfc0ab311d007e4cb8235046e54a400f43ab803a17ec21789fd0ad2160c2c08a191302167c510430d867e0dfc4c341e5846a38ca0aec51b1285007e00f899731264eccc5184a8803f265cc52801f2b526274501848b3146252200fd8a5240e265c00f9893047208d411b95a927c645c4163892f0f2a) (ReplayFast.packedGroup 6 0x17d4203800f0bda22040be837d003e17fc010850f0b2a13643aa9345019a277c4b8899f12aa16e40c08215101d1d5600f893b125a24f44a589452b4a41d21add08b126e05f41d1839d002e17ec11a800f06b626d4afe875524c25f44b35526182fa08e4acb92b48eab17ec11a89892e461d5471949b58f7a597c0be435b86b605f41d189ea8eab5f448bc435b803e08842fd801d085e05f41cb837d0f4e4a24b8f80ab10b6214c42a87f1111a462c42388f9115e00a41ad89b32bfa27c43d3817d06fa19ec3aa901114021594c48964086b702ac0be8397033a0df400f92e1252e4b3c90f83d5012a199402995fd0cf626d44d894070e5a1f7c0c187c305aa0d6a4dac01f25c21e9c0be837d25c611149ef92b3136a1c9c930508b8bf600740be83a3073a10bc1cb8949140e27f44dc8a211396422c42d88512cde49c450c54ed80c653b2925c7a92495558e0589172aa1b1604bb354f381c65caaa6cc0e10049528e247957e934b1cb44d25481818e02fc8724149897a4dac2cd8148a81b50349e4547b8302485c9ad956ca81b533c145920729a1234ea8e847b0fed20d624a8223106911d6335861f0c6a2204004800b080e1024218847511221cec88f879f0f5e57ea386c527268a1c3417148ab8e560ff41fc862908c2234c4559258a7b317d431b863500ce00929e2c6571f721cec0cd53b386d20e929d4c7370ecd0af634f82bca52b45bc94a44d58a0613529b7c5950baa07d49b553678b026112414c3a303bd194602281230a0a052a122c8290489193e31b82790cb9176e32885db0c9d18e631c972ca6870cfcabf40118022606a99ec0112ca14cce008984aa64300449a1531580225f6a989c011267903de00880f6a06300448184c138022304a983c0112f3d4c0e00897328da70044369473b80221cea448c01111214bfe00897aa9887004462152fb80225eb297cc0112e4d4b6600892fea593004497d52c580225c0a95fc0112e8d3a160088e84a1830044860528f8022558a0cac0110329062e008818aa49b0044b02522d80225362903c01129e547de0089332a3db00449e251cd80224f628adc01122b51aae00886aaa397004499051c180224a3a351c0110d45444600891108edf00443b748278022209a8d2c0112349463e008918ea2ff00448bf50e38022438a872c01121c9436600890d8804b004401246038022180a18ac85710a6210c4238314a3671bbc2a684d8a337097411a96df1c6508ee11d8a1ea30b05f4c4183a312d945c61cb814493ef008400b801d001e256429989f693a7274cb6e89e2a28b25c44ef89bd1ebe27aa77ccef91c1544c63848e4ca1d30804c3950b3847208d4bff499b8bd2266a845c7a7312d3d2e2778f4aa0eb15d48cd50118f4e60ca4ecc69d13b13da61cc92c49ecb0df4c214f5f871e5c627a9c73720e93c9604d9616906317fc4184f0b8f76613a56ec12915b93bde30a92d89c630894bd04e2d84425a326e0c5bf2f6536fe38294ce994f1eb465344278d52109a687c1e71a1d35360f38d4c9b2b079c6ca4dbd83ce36fa6b7c1e71add34b60f38d2c99c3079c6704dad83ce37026c1c1e71b5932460f38dbc942f0044158801f23ed285631c90b292270e2448949d5843247b24d5c22321d1131e2ff84c6933717c4af148459ed25dba24bc21d092d20c638791308e0709bc8a243dd842646121abc4912b290d4e2c48c90861b13dc8e6430b842e20c215ac5ff004247648f389d685673bdc4e6417d942a1c0c1a9817d236608dc153867b06a60a94186817d003e08d47ba8f4d056a0acc4a4893512760c2cb5b8481091e16944a3430b86a605f41129241128d0ace1a9817d0566088c11083dc856708d41868f4d046e3dd44228d3f01560d4c0be82b306161ea43d583dc86170d4c0be89cb0f5a490450e42b3803e0acc4cd8357056a0d54186835302fa0eb418589d5139626ac94482430902169450e49d586a605f400f89d12382120424985a513f5266e11b82a7047208dc0be8e3106a626c43818933061a007c33d8693137246cc34e84932e4226ba186c30d0e0761541a946e781b220aa2bdc4910af50c3650a830c81db01bc076430d86a605f48d9835302fa4904381837f061a1c0c11c823702fa38c400f8933137226dc110869d092a1b9cb46833313350c363818239046e05f4718801f13aa24cc4dc89b704421a7418684950dce5a324eac37f0e070d4c11b817d003e24d44e59669054e02ac33d924113921ea44ea43dda48227221a9c35307ba0bbc42243dd86a626fc7704353847208dc0be8e310e0625b41a987b306fe0f744b747038e0638b24dfc021001e05124c3c13512551c0e0be83530f6608dc50a87032cd20a9c916898f045e1ecc2df801f0562008411a800f093a0404b13827d0e2e422c917814728ee6102381c703137e0d4cbb2817d0f6608e411b8e31046a261c140967b2cd1261e4c38381131126feb34825d06a628540be87b3046a263cb3d8e32931f17b42fa865c92d71ecc9644781932226721a9d24d06a608e411b817d1c621e044b78385135d1e061a98239046e05f4718878106fe25b23c0c38b06a708dc0be89bf06a61e044b5924d2fea26744d5986513411e061a98239046e05f4718898f12da1e0492689ae8f0308e411b817d1c6228544dc986513610c3e41d883903e2)) (q (ReplayFast.packedGroup 6 0x7c056869d06fa008400b800f0222256c475966f138d057609d800702fa0e7435a96391e4504ee0be839f00a205f409d83a312ed04ee00f80ad019a001c028869d02fa0df4143896f0f565c84942971f10b6223491c844712e902b6028800702fa24b405683a3129502b616a8935003e1a74056885911da5a24341893a815b4e2c4954051803e001c34e80ad00a224f44a3893301a204ec4a587a302ba007c118832912620b4c9df884d273a20e48b5892e82bb05fc00f80d10b7a05f41be8239046a3acc49a83bf10b6214ca18918b27d2054415d86fd06220cbc498413b82fe007c34e817d06fa1d1c1cf8eb3126a46743d59281077e261c303885b10a62024446918b0356572c967803125e101460be8051073e001c0ce8239022226fc0f2813512a5044600f80cd0d3a05f41be80ae80a3007c00380ad02220144504930513e101460ce8021001e01440a2824312cd01462de8215003e1a741d68239046a1e8c09d815d02fe1cb4adb892700a202acafe867b106e5d0c97a88f10dfa50c40a88311065e26a2121c239026a0796ba88ef282bb56dc4db413b803e4c144d8801f0f46033434e8017001e0ca403e813b03ca191436088f111d21fc48c598612e92254209dc19d0042003c0a28239130a2534099c2d3026a3b72088c007033a05f41be8021002e0074007946912b605f4003837d003e033434e80afae42167c94240ad833a001c0be8ebf015a0e4cc4192eb13fd02b600387a31d7e0d440ce801f0d3a05f41be83ad07263acc97580ad127a251449a85bd01a2060439585791db20efc444868110b6214c428888d2316233490b9297259e18ac05740ad9d7e3e141a88021002e007400780ad12b502be3729456815b007c06687a30d3a05f41be9721250a5c7c33e80ad015e216c42988090fe222348c58133115e46dc15d804d239220cc3e883d329aa2492003c1110276001c0ae824313c6007c066817d06fa088c1aa835b05665f3c1c989b313761a7c2c292bd269a22f445f918b110e460c970813326e6487c05680af1246007c02987d1106646fc96742b382fa0df44d78ebf3106271c4e681810f4a0aca1adc17d06fa48ec2c285830ada26c475f988314350d560be837d12da461475f8393130625bc4be923a8567484c1829834848705740038111125a251c49981859d7e25142b6818102fa0df41c99883126a252c3d6933524260bfcc1a415d800e04ec088817d06fa007c1d68185125a24f44a3821902fe05742de80d1126a48fc91d885b0aca16142b6857f111a07c44a58945127e4b8494b851d0e6e10342ad8942830b001c09d801d001e090c15983b72f9e1d540be837d0cf606143f590e7230623e44618355130625d439687a50b021d4a1aac17d06fa05fc95e965313fd0616111801f019a03d40798355030a02c440189fe86ab01a411a835485670d44003817d05660e921aad6ad0d9a45e2159c007311604ea121c11113c5061611a896f133225a20aed7cf1006252a003c17d073a04ec088817d06fa007c003893d128e24d42de869f0f5a48fc91d885b10a6159444692e1252e1034143894b0afa15ac49f8945031e3afc2ae8933097a05749f4400782fa0acc1ad80070746287a003c17d000e0e8c5044007803e05f41be87ad251248fc42d87f1115e00a4429918b111a48ec0ce869f25c24a5c967921f088a0244003854106a9001e02783d502fa0df491f885d10a61eb411185b7003e03341d689150a36452c43b8871000e21f4a0b81850faa090c4d1816d12a10d6e0be83a313990ace15989e306b626741d5c2350472564c4e2435b8f4a06740be837d003e48fc91d928910b6214c2c0856b0fe222348c588af13e20d56014801f25c24b3c04a9119282d02de3f380b6856705f41be801f0566272450287a72e3e216c42987f1231622bcba48069132608d432d82808567007c0be837d0f4a0acc91f923b2512216c42985810ad61fc4446918b115e00a44f8830fa5c24a5c967921f2e92505c441887b0fba21bca27853322950ace0be89c305660e5c4d742b3803e1a7c4d387a5044616dc06683ad047208d411b82b313120904ba48f471e920d5418742b38f4a088c3a3865b06b60acc2e5435b846a230c873958f23290b561ce817c8277044409d898102fa0b541ce89ca85ab28740be837d05a90a1e1d1817c8277044450e817d06fa04ec510828713960b561d5923a850f0e7c0be413b82fa0df42c2923b13960e4c40189b882230d6c0888a07101e28844a4898112521b7c3a889b900a202c44fe405182fe08542de801f019a05f41be83ad01e620443f487eb2316211c4439183259e487c9df92e12fa606ac143805105aa15e42c6813b0f9621f4a0b4751872605f236fca211292260410a801f0d3e16f4494817d06fa0eb41d289cb1d7e1e9c4ca8a192512216c42988550e5615e405680af10122144446918b11f223343a887530266450492d9297243e18b436f8f62901f0444503835b130205f41cc839f1372272c0bf89491302085400f869f02fa0df44b2834113ca3d0c42d87f1111a50c4457929702b2055c037824482230d6c00e800f02221a4c3aac0c92bf904461ad81108737196c1cd8280822308e4b1c8755126e273c4f589710b1a02c40884755937e58e43aa893713ae273c4f589710df2397a3aac565002e) (q (ReplayFast.packedGroup 6 0x444014895502fa08e401085ed046e003c036806b03063e6c7c097e7028a052c0e781d309b639fc7fe80eb011e3fbc9848fcf0a0a3fdc08d87cd0dd2227c7f284691fb5060e17883051dba052c26d930911023e32014c06f0051044611c80ac805308d4719864504ba007c4b289530d3a0884014833f069e27848598481092a07d4b80896280fb005c007811100fa17b411a85f50cba05ae719898a82bb08e409dcfaf05e23e22088c017001e0d3403f95d0816f27dc2c0823b12cd02be34188f280eb15e4a3d40518f724f4a014c23512bd001e0038051005201d405740ada6ae383a03ac48100ea17644e14075803a12040108017001e121c2ec895a805301440148007015a01d40288007090205f42ff80210bda003c057964129fe4ad41f9811109ae074c8f3407580a2001c057805100ea001c010800f2c7202dc088813b13e262644ae8145026a392a09dc7bd0902008400b801d001e121c4ac97410ba227fc2b28595310e06044fc411193e6121c50040b78042003c26d813d029a08e40f2407580a201d400340af815e27c424589fa815f121c2488a04815b281c24389fc80eb25dc243897480a301440148949046a2664028817d00ea0e4c499407580ea0ca44984075925e007c11c823504820b4c7a44051927a00a44a4800700ea251c3de80ad30de24cc49a8051129624f40148949000e12042f685fb001e59049c1893f07e624ec4a286f92b36495a056c92d1d6624d4056892d00a2252c3d3801f127a034400381e702fa0df41d6801d0bf610bc49d8483128e24ac057893f0b2a251483a8181115a22c4445880b10ba2034ae5816b077902beb1c893b0aca24b44a585ed001e136c09b83f30b623ac475f867b122624ca056c93d0052252400384811276120cbab894680a324f4003848100a224fcba0894700eb120c49d4051927a001c240817d004217b400e85fb001e136c217893b07e6120c4a385a52c7e24b4b1c8147128a24ac09b85891d62103c3b18f2e8053001cc4a893b091a27c2003c17d06fa007c003869d00a202b408880cd005202bcb909285251648fc4bf845b10b6214c42c87f1231623b445791b713b2198c303862704d206843444029844603343d485b70d3a223c443883d0fe622f447491b7057603d407985cb27d61b04026802908b6198c30382690d12236c471882f21de1f6c3f29403061201d4a03817f15b502be00380ad022204ec0288223003e1ea42db869d2472535405795c9016e48a42a0854302b902de00f8185082a105c1ea80cd016e46b441a94d7244e22f4014804f0c0e18944548689225a236c39781830966151a05bc5410a86088c00f80cd07ea1ea42db801f0d3a0eb411c823504861b0488388f111d21bf428d94312316054405b82ba8487191430386252336443c0d0c8d711b9061620b8223019a1ea434e91b7253e20ec8c588c50fe223a42e597eb01ea4fac36080290c0e4bba0aec3f5003e1a741d68239046a20dc35f92f511e21bf428d943102a202de188832f08c502be0888007015a04ec91c8051003e1ea434e80b7107623c48db93eb0d82181c0578443088e535a09dc13b02f902de00f817d016e04ee504839f138502de11180cd0fe203cc07a80290f5223142e585b7075a48e4a6a8091088a04ec28e852f03e206842c980b7117104ee066869d027623a48c591b70576505c880914a82771a749f586c1083e44049ff4111815a05f44a58111073e24d2088c0ad129624f4028801f000e1a740be837d251648fc11296b710b6214c42c888d231623b497092cf13b2110c3038287125a15b4057d41710da43e2056c00700a21ea42db801f0d3a05f41be83ad015a24f4057928b247e0894b5b857d0ad61d2442d8853127e2514466888d0dfa4a5c1fa851b2726250a057c93505aa24b40c28803126502b600380510f52007c34e817d06fa03341119367015a044435f89d1214623c447487f1111a462c07a8029027602bcc30916b0652254209dc5c7003e270c1d5830f133902be0288007015a088c3d4801f02222744066869d0d7e23c43f880f5005223a48c5888d245216140be837d214620dc9b385c70b6e0e741aa80af27d25354187851b04890446088867b003e1614c3f94d68223007c34e822326ce03343d480af0222494400f80cd0d3a088c9b3811110760aec8db867d0d021ea42db82350c8a057444787f301ea03cc0348269009a04ec140892082bb007c066869d04464d9c088883b057646dc33e86810f5216dc1d6923929aa0f5404a805302ba09a409d93af29ae1fa42b58749119a1f4c38086ff0489057600f883b236e48e4066869d0576189c322868104464d9c41a856b2336505c46b887a8277213c0be837d003e0eb4014826928b2501c39687df11a2060c14441118cfa088c46287f1111a4edc07a80f3005248e40489486815f05f44bb839d138502b600f80070d3a01441119367019a1ea42db817d06fa0eb49bc9721250a4a2c91f897f0d021d2442d885310b223343f8918b11da18b445791b713b200a4134808f0fc1014600f80070d3a05f41be80ad019a057402880af139101460ae801f015a033400380510d3a05f41be8111015e25ba088c15d0276001c0568111003e033434e817d06fa28244e689ff0f565c84942971f088e26b2088c5fb000e0074217817d02ba) (ReplayFast.packedGroup 6 0xff4315862903f616d4271462f87fa18ac31481fb0b6a32a4271c5370df61cac3d288cd11564cea106c5a5040635d469385bf2621044e02984b303f635643e28861022654dc31784db2905044e43988a700a6146c0898d1b1996138c0b7853a822721cc3e78517096616943cd820d060a185c37084e119624c4425b81130cfa33d418c827705be530c882467d805a21dc41085e08c5f21dc41084b30b4a080c0fd8d5903a654dc1e885071b4a33046b48617005a4c442df8d210bc3098411e451d8a0e54da104ccc30b3e4c42029c2090a3a16942e2867d0a360ddc68d931109c248dc2f08d0919ea014c317932b1a0a00e4a9d939e8cfb105c259820303f635640e9803d2a6e0514a5784db0a0e044c6ba8d711ad21b8430b94708413105c259820303f635642e185c50cfa074c01e94af07a21014104467d8a3a17141bb93110a2e48dc684451d882e1714098851d262248dca08850f0cfa145c340c3051b5519f620b851d09c6170c625462d88b24a822c9c4df261112ce6b283032622080c6b383051a0204842c985a503f635642e284e1096600f491b94af1afe052c0e8850719aa35f4018939f10c21f142318d1f0bc301642df44b386064c441828d0103f6356425994211af912ce1818cbd0b264c442d2951510c21f1425982771a3e118cbcc8d7e89670c0c2c984e10406359c2d285e1063212cc98445e1a92616922dfc2771c69164e20b8dcd0606361220bc1fb1ab212bc836837684070b4420b851b04064c421e8c0092671080e0fd8d5903a641b416882f10b2654dc26d85071b4a186401c83d1040644f400a859f1b564864a6443d183f635642838da50c32136c0e985bf0b8216bc3a387631baa11641e8886511be51f4bcd8d328b4b1e243cb871e8b3f170c2e286350815159e15782a90a870a5c1d2433f8a860d0c19f8aae8a872a1c1a08b688a8300f40a24417882e36341768d748a7f18dc32e435d98ca0d7456444b39a3e098465e44679966331c231c5172295105e17883031acd0dde2e085c30a363e1c28e8d1286bb14cc62d42099ae2145c6b5420399e60bc466841fb8aca080c0fd87911175080e10183a303f7105c0fd85c10a81080e1be81fb082e15943cd8791041a1e242e084630a860e7c2b38765044a19ec349829f09660b2c101856d16761a6cb5b420399022cdc9408bc083f7105c2df85a5182e07ec1ae85bf06ed07ee2cf85bf082e169460b85e117ee0dfc10485c118fe15940fd82030b8a07746c291930c590d762cf85bf0b82105c63f85e117ee061c2d28c17074e08242e28c6d0b8631ec3cd820d0746321c3d3835d05962f0c068869f1aa614fc233867c86bb16fc1d18c8706fe170463f81870e620a141ae88470cfb2b4c429938a8b3f105c2df82090b8231fc2b287910f1217142a187651e66167a2f0c5bf082e169460b82090b8231fc10185e10a862ce41cc93bb07164da46c2862d8a7e36022f0c5bf082e08242e08c7f0aca07ec10185c5072e07748c9859f8b3e354a104c5bf082e082460b85a58f1207ec1e693b1073e150a1bbc21d15a5082697684170b7e0ddc5fb85650f221e242d28c870ed216fc20b92ed06ee2fdc10485a5190e0dfc2e28c6d0aca1e443c4879707462ce410b87650cf61a4c642869b0f5658ac42c94cf11da191435d45a586fe0e9c2df85c118fe061c39885c518da170c63d879b0b6a2b4c0ac821d2716216c42981f12862211c3618bc286ef1e44101837707320e5c2a14209882e08242df879706620cac1998bde8b3f14fc6a445939b9a0bc46b84567ac4a2c522adcc150ad6306a2a1c4170b7e170429c8c8718fe15e459c45398a722cf42b58b368a8331f42998ad70ad62b4229cc56d0b0a320a28ec3051b99146e28d8d1b05e233fa28dc30505de35d2259c489167615b4640448b891615fcb4e448b966e159c5994463882e16fc2e085c518d631b42b68b30882f105c23185bf0b8a122c21b843d295a12cc20b848b08c616fc2e284a3088a10dc28e44b3882e118c2df85c5094612ca20bc5c10b8a3dc420b842a8917118c2df85c50916364c22494aa8917118c2df85c5094612cc6d794bd08a2337a231d3110a7217142e0848b0856118c907851b1b2636e422486cd1b5d118e2318cdf0d9a11446d745398b8a1704245842b086e1114221843d262214e43668463241e368a29cc79b0f121b646cb851da97a338a245c48b0bde17ec2fb90c089171e2420b84630916146c6dc843d1b45146e22a84431b2512ce259844f088636ba259cdb9086e370a245c5e70bf617dc90792fe88c7118c67884451b71118e22d844319bd105e2f385c10b8a464c2169123082e368c22d8cd8882f115422b8cf0882b1c1c382879521824f821d5c581219d0e6e3d8931a86b70c147814355843e04d42c2935f26b90ca62c0933486230ebc3df94a4861f54749a242d5988a31042998abc822f145c0b781170a7222843e288970bc10ace38681610a51044634e9684800f001cb918111132e262a144c39d02890a1e151817c82d708d40b54007800e08d41cd424588b63f32121c33706821e0211dc4910b0248ea0f3ce9905e23a020d0c3051de906163d186832fd1060e4a9833312a1046e384871e80fb5cfc3c194fa800f001c49b406b9f220bc47f740299cd20bc473f400780fa001c00b800f00fe)))) (q (q (ReplayFast.packedGroup 6 0x10d47394c6da3da5462635cfa12a5a3e8a622c6131c1131060b881751bdd307e17d82fd1e7528c610d8a30982f1b947424c158e1e0caa5fbc2050d0e0b325efc17f13a9053e9b2814e97831c3c1974b99958209f25c8d0e3069d2d4eb3a85ae96a318bcad64b3b845a0ebca934b37827204f453949ad86f61cf44d64b318a1e479c55f4adb813a11fa569cefb100e54f40f14ac18c6e1caa546c72f0a1d2a263dc922e917322e429c4a45858209f2510c7950f0e1c7a50fc0f728ee1aea50ec73d0e8240c24dad811224d128631a84a08b6b0ec429c85b51369286e3cc82070a59286695f871a941319ac23f4a07886a3aea38ed1fd0e3a1c2c12d4a0581764b62500cae9026a2d4a4ffc1fd30551d0e3a1955493fb0644107812506f5261e009898693f71cbc8ec49f983f2082c08349f787fa32924f9c83504a527c64ef8099033527ae314872a8ec31d6c3b049df820603ec10749d18e1e14e24e6c78d06c60caa4e5c05d04b12576009895c93932a1c5be853516ed271e544813515e127160e0891e93871ebc38049bf8d4e0ac400f83b50f6e4afc29c49bb8c5209624dcc219042a28da159d14f056526de33489b58e7a180a4aec00912b91c4697287110c0526ce60f8c230a662afa4d8c21f144926be941837b135b1d0430149a98e5e269e35d91d88ec31d8429c49a3ac423cc24cece511cba10fc72a47138c72101a387c7130e1e180a4ccc6730a71265e28692a6932b19b43014987803605a24c1c6df038a06e44a441fb83f630224c0d59130322afa4bfc7590ebe14e24becbcd066e2aba4bbc925041d25d60fc820b021d25be86c91ed015125b687294f492d34afc38e4967aa42547a4a1d05d128641424b2c23f1a3a083c871872a92c71ebc3b3495d802a4be21bbc27906ed256e3d6849692b307fc0fb81da92a7072c0df820e92a34884254494d86762ffa4a5c5c70a6d25260b4820e928741744a149478242236a4a2c3b5058218dc49f48dd91ba41924a1d061087a416a49fd2bf0b85192e305864a927b1b34085493b845a043249bc319285524d6ae79206926718a412d493182420092497c18d03b124b6621855e925707e4105810c92530a5c33c49278f0a1e5436c4925824a05a2491c29f01510d961548365055d248618297e692334f2ca1f4243a1ca14a20c1c24303052456bb1853691d7198489a48e996f22df42998a8691bb0c1478948db8dca0b8a00bc015002e004c32993c491af0c0c176901e90ab0ce4120885491a31cec2b048cd86e20a6a45cc73b09c522c61d88fb90a7122b6271850c91570c041818ef2913f5d2c16a488f8ba617440fa93d6911739bc7e2843b1f85222643e86d7241e5044085487da97a187cbc5487ba13a57fc7f184351f9921de24f911290e31edc32d9204832f006c0cb911d0ac521be06e80d3095521561398ebd22b9213e5bf8a3316fa5dbcc1b484d91224e62008c61f002120f630d96fa90770d7c8b148398f664a72300c4690c0120d6030805d041d20ce09686f32935204630490ec901f0dac107480d8c764374a8e480b8a5605840a547f3807a16923f0c739072a1da23eec0a3041d1f4e10b83411be11f36800826f1c491f2e41389dc8f3f083c96485a48f3703fc07c8467041d0c463ca863d0dce101a029c05306211e5e02994ec8c73014c31c479180a6503223ac05308e9126602984988f13014cad8478180a660f23b7c05330811d5602997cc8d5f014c357475380a65e923a8c0532af11d2602994e28e63014caa5409980a60262397c05329491cae0298a448e1b014cb7c470180a6475a37fc0531e551bf602995048dd3014c70646e580a64b7236fc05326fd1b7602993848d87014c8ad46bb80a64e5a340c053239519f602992de8c5f014c8fa42c580a60b12315c053123118a602991de8b8b014c3b7428b80a60a2a2e1c05323491706029911e8b6b014c8ab45a580a61b722cfc053220514e6029879e841f014c107452f84d63d9a28dc21707025e448f7430b842e0e2cc46830a89c7014ca52952a896f12dc2718b930a662e42271c535173112de5458a8d0a5e2a3a259d2bf0e3d119e02981b70db9105e02994ed080d0ff65a8853886ef00eca4f42d580b209e4933420d8be217a432e4209830260d2101d6a30a5e14d456041fb980a14cc557417389060b52089c6e12879014e029811326225e643408d0880a7014c08984b303f635640e983d10412044c25981fb1ab254dc28384db03a60f442d282032622167c6b58d8f0b7e0464691411380a6105c25985a5040607ec6ac81131ae20ddc66381d32a6e0f4428384db1b364c442df8d2502330984984411380a6044c9888517096607ec6ac85c30b82118c08c81d30a3608340b9804f298e0fe20b9cccb060a32c208cc11308c6105c02981190966169410181fb1ab205cca9b83d10a0e35a42df8d2082e7044c231841700a6046428b851b02e60ff2106c5a50b821714106830519ea3434bec85be841b17042e2820d2fb236ea1fecda5060a34120b9c61d0b4a170c5608b27110204d400485bf19e9046628b85c307c2137c08c850f1895046623184b30b4a080c0fd8d5903a60f441069311023232e42df84668233145c26f8039273e218444b86e1096e00149888119096a219c45388e708c618642d282030a7605cc31785bf1956) (q (ReplayFast.packedGroup 6 0x474cbfc8e9119bd26265778b81071e2da24c2c985066626226e1caef16fa55fc5b44cdf99be2ffa6d7cdaf181936e67d28f9f089a39aa5f4c0530e412c3e587838b070a2fa2587cb1b06fe2c3a64ac5890b1a32526d1c191238120066328c3918122fbc59587a71001359e1a683a4893f31946278c0917de5a5c39686f90e9d0a1e24f828699971e9c9564c7398ca30e459596f5181255b42c680b7a61a06ca029c0530cb602da485c281046a28623a7c7a70e9e242a029d3d500a6278c6d180b696631db49d485aa816f370c05b493d854624f205bc0b71661051e00b89de816f4f5402989e31ace051c14e923d220a39a43db8ccb10ee030c05e80c527aa014c639878f0d9257c41a7839322be47b4b0d8b2b190202da639c0c3018a1edc9ea86d901f6040c639946f0b4931ce90786570ca61edca3b828b0e7616bc2898db923ce2e4c64a8b4318e616346544e698f6e332c0a38d67241e030c06293d500a6040407f80f901061b6402b879d041e2cc42d28c7f0b66397e6328b2b1e82313a72ec87b1871375639d86f49acf1edc6658dba9acb38cc4e44ccb9aca051e5988ccb028e359c4fc96cb05160d3c8a68dd49acf332c0a391e12a9a47c41a782a9072658446b34ccb8f6e36ec0a3c7b727aa014c34686911cba194c38b86cd0d8a042c49588892dbe14e47428ccb0e761cbc2d78509028e479c6274e5da7aa014c72e884d046a38cc4c94e5d8f6e1a4434696df143102de6328ac517b259645f74053816e1a4c029865b1bf53956872852a816f02dc0be80531c6b1edc32d8e349c1b1bbc80d93e7128502de029865b00a602dc7068235050102de029834d066201e46908481093e38344de95d506fa171c99a8e552e5e02da72ac0212f0a05a271ac4150e3538360298da3882a368a704d3a903352f360be92c523d1014e6e1805284832da45d48241179937ee3d88dba9b87536c1a74dab987a2fac4018b209953387c1308f56967b171c9c78b3c95db32a428949db96222bb2029c5c700a6276c00785fb0bda00842ff817d1102332c1a783af072605140b586c905161d146d5851312aa14d44eb416badbe05aa6d5c5b30a9a143a4edc9db069e36acba2914c9b57014c4ed8ccb1b86195c3db8dab26661b241a783af05161cec6828717066246ac1c983af0d9208b424f8dd501f6483c06185a50a2636e4ada91e7210d375615481e101a60d9a6e6d53324620aa26e1c7b71b5636ee9e6871a9b731aec3c04b3d98ee15f42bf8b3c9b5f16042c28b209b57014c366884c9b4b1a4495f8da38f6e1c6a6cdc5810b062c7a4edc9db1662014c080954d0d921b348f091f1069e359e1d798290515276e029954d02021edc1a791ab0726213436a92052c220aa2426c7b70d1a1a4450c467f8cfe37ea029c28700a65b7caea95c52e5e255429989da80a70a1c6b387b70b8e332c029810b017a030c444884d0ca6366c3c786a72d7e57c41a791ab22be0a748f695eb2ff6586c1fe8adc9b371edc029810b0db235961518b31a6020d3a426c10b241a1b5cbdd82a31c664c045b44053aa9a3484143923700a61a8442686c5282257c443d86ee80a7348414392370ca6195ca08954d2dd6332c3db85c70db219ec34690c11bda21341a783af2356014c145854106fa0a8c2878b310e4e1cec2d9821f07fa1bbc80d8a0724d134863db97f70e35281e69091c7140d332e4fa834e909b195c426972f0186570a377cccb15750a1e3db97ed235e1a9443b8d650cd61b6c86f81f90ca61c5c2e08d9702160a1c3774d97aa9a5b7c39d84309b271c24c094d8f820a03f410747118e2214e26c6d2c5051536163db9332924304c44904d81a5aa5222420c8411e9935fe95f94ce885b0d8c17040a5814a10b26bec83504ad35d61318ed69ae302ec06080249ad75ff42894d6986c61d226b3c3b7069d3596c1791af303a502a6acd0631d3e11648284d538896114c74d4cbb9a3a098465d46ef8e7619cc981843122d21bbc00996812f1e10220a3c03d2dd6051a6a4d6eb129134ce11f82550c5334743144d23a9ea348a693d51d0c6a56ac2044d258bde45a2691d51d2772100a456c3b3061e22b24e2d19113890c3e18795929a4341ec8e38eac9a3f3d841348e2887f73dd47d88fb71e9a3ecc1fd8fb49a370b641a74d1397022df42c28aee9a1b05f40ee81df007a4b2257ac5690b062bd21bac3790322236c1ba4d098766438c012820f02520cba682d3d50b5d3406621889295bb3d5c7f48f7d1fbe3f241fd8fd4865330cc6278c530652300a21bc451086e1124753497795ba25da63fc5130a1e07042a785ae929318bc4a44b398482487a2b9c48b18fe31cc2b98b38891760c42454cff8afe57a267ac5770ada30e25cdcb9b0aee2bda297c52f273533ce5ff8c3d2d224aca668cb7319a22eca678c5af30ce16a2671d2bf1161337e5d98b732f3a2f4a12fcf5504be3e9266ccfcf05e23e3266ac3b1041d19962cf86bb0a1d192e01c862704c6192a230c67926290fee21a8665012a1184a3083fa99a309045e94ccb8a6630d2663d3150e3d330ea778b72997b32f474e4cc1950e14cc5bc4cbd888e435265cd7c32b2532ce61c8c3d16421614658cc3924762ffa655cfbb04de384a654d1b30a1d329677083051f7d321e384816899074f347264c8187fa44ba63ec88b089a) (ReplayFast.packedGroup 6 0xa1e5c08b6315de2a1caac987682e755246844017850e1a4c00b8dfa803b05fc9ae40178f6e0a1c3498877003a1c2c1d9862b2f7e005c5f482b505aa031406180bd22de483c6d58331179a0df40b981f5040a571418f90e30b4a1b244c587010ec232a439b851312f105ce65c86570ca61c2c1d9862b216624fc36494d10aca39740fd933502e61bba16ac6570ca60a1c349801d0e160eccb6595fd0b850ad632b8653003a1c2c1d982870c561a4c00b8be92a9256b4b6f954d127e0aa4353884b2c210a1e143801d0f6e1c3a143c01d17d20ad4366828702c65714ad695c2850f0ad43668889003a0ecc38585c10d8a195c32997bf002e1edc5f497af21660cbc14385b50e7643043fb972f11de1cbc16a810b263e305449e80ab14fe341440085091c190b563db801d07660ad4362865321664304397870b0b82195c00b8be92f5e0a1c477832f0fee5cbc39d83310e4e1b34444867b2f7e5524ad694a105aa2a348f3923d24da16cc14f8a7f29ce26cc50898170ae6332a15ac01d2f7e005c3db8be90766227c36488b903ea08140b3816302be1cc406280c3241e47048fb817d0b4a0e9475f8d05115a0ad2398c01d11721edc10281f503fa227c364870117d20eccafe95332a9a0aa415783670cea1cc466348b98f6e007444f86c90e02120443b86570ca61c2cbdf801707665ebc859832f06621cec3fb972f16a2031406180fb0206483c68288b90b4a144c8f383299d360ca25a8c7b710ee00743858017065e1fdcbd7972f0cae194c44f86c9216616d4bdf8be907662d44a9091d1182b0f7c37f926696a30cc4197848107665044a5080fd1b1e041415788b918fe0df48f38328913f00745f483b3113e07f40fa95c516a2570a44fc01d0e16005c329974b0f6e1b64b8297bf065e3ac444f81f3044e042c79295f3054d2c465888c149d6711547f44eb1802e2fa400e8927241536ae19595bf21c530569f38c0c940f36ac61c4327982a08d419346a38ac6158428085b28d4310dc84d8ec1088241ea21bc437140d005e35186a10f6e00741d9870b018a03ec05e82390186438c081820f0252470438787b70d92005c29c4dcd955e04d4589470f8e161c6a350c70f0f6e3ac436a9205003a1a84bdf82af1d3a37341138dfb07493ac6351801d0e161edc387823907663ac2350c6a30f6e1c3c00e870b17d20ecc75992050daa1a84aa68ebb85523a7414d4eb38f6e08e4758d3330d92195c29c86e50c063ab633a82a88d471c3c3db86d904721b5c32b86a317d25d2c350801d05b20b6c75680c5227a21dc8b7920f266656bc4cd91e710f630ca756c10b305a0aa2753c36b054d3a7e74f8e7d246639d274fce9f1f8a11647f64e9f88a611347e64e9d85520d7c1574c178d160aa2426c7b704721b1460b470f8d22007411c868d0e1e0ecc4268e850de2170274dca11184a0e4458b4e81874a47b48e9484d847221326a4c5b30b5e153c28748d1a8b6034cb0644d58ac613544684be9af6200724edc65b050527162b1850111a1150e1cc91630a1d11869078282832b1cbc2954053832a0e9200ec053003a196c72984151c99097e1998341153d00764ed8be9003a194c32b825f076a56a43538543127d097e5f4910500a600745f4825f1a92257c23086c91389118602997c1003a1a4c3d8887717d2097c06180c50736120408180fb2792262c962920f0d261ec43cc91eb23d215941be829d0b4a11845be9193266a3d4c2a58ed516d9365e9fa893e9a9304044e24cdf87320a6a12fc25f17d25b2c4fc801d0d2657f402986530cae170c49f87090a8644144a4c95f11d1097e5f4801d0d261ec4afe8053258a2714364825f1a7214e212fc053003a2fa44e280fd020a47848f897c12dd6553434995fd258a50443cc870923d6252442591e90382066c2a9904104bd271634987b11d01051e094820e803b00740628be90f6e194c32b89c5076a48f435391f10a860a8436c8e892ac2051c4df44618f6e1c7cc348460938b27144edc0532f820cf24e2cd971a922fa4882801d018a014cbe0895f19be0a9c7488481138a0a5c4ed8e689d231edc740c9270e3d337e00e80c500a65f041be8cdf090239a66898b7d266a2da266fc01d0f6e352443b8be9220a483c05e80532f821b64af8887b19bd365e00e87b71a92040449380530e3d352600e8be90d1a0a8c02989c58f6e05f4663401d80a62fa400e810b0d9a57f43688cc70a8644144d0c95f0e3e1c244744543852648f200ec01d055e2fa4365868d003a05f40298cc686732ac419c8aa0803b014cbe08be923c247c466f8be9003a1edc15486572bfa014cbe089a10a8612ca4d0d4110f6e21dc154868b1d8a03f408286c9123e47848f88397138a074c4d0982d0cea51dc29c49a18f321c246a443fd87fa4cd24c2c7b70e3d21569bd83bc84bf478466f401d80a65f045f4801d23c247c4366941110aa097c365868d00a65f044c28cc684bf097c63e8cde90ab194c366892b0d221a3442a91af1b2e60942e04855aa9a37b200ecbe928221b2c36686c50d221a348f08053003a2154740898b19c521563468e68803b2fa4a0886cb0d9a1b14348868d23c201a432280532f82097c74d8ce3003a007c75f84312fda3a44acf89e310aa268274dcbe923c21a3436694111cd2014c740d7c1074939a602991f12f82))) (q (ReplayFast.packedGroup 6 0x27de28985a118fa307a122c9f71cde09147e449f793ee115422b8e7c93ef3fec22c8e7892770bbc7c548559e76282a400d3091f61032e4fb8801010a46d4065885512752b963378673051527de04288011276034c4fb8ae4981f56445704b4d8c362d344ee4801867e20025fed2a11f8920064008fa5069e1c2c04295c32166543c7f7954d2dd6104c853485581a621524b4c75f12d12efe55f813516492006042892b2b86543c5df8961044e2004b75854115cd2f8630d96ab2df65dba5dfcbbf182e032a5dfd54d15c92e1e7988f9e969b4afc9e44ae78d46222a572cded01952156154867713d1200642a80cb0c560214495950f2b862b94400982128224fcc2f389bb30452b962ec822d12c2430c623969490030214aa68855019618ac572880115ce5dbcb558e9e95cf5bec30d8e9e9003021449595c32a1e032c42a954d2f2a2b944b08227069e5b7cb75870b0826533c4004ae59bda3a7a552c0b911b6079242ac08510aa0ebcae1950f045a258431585d91a092666337899893ef036449d48558c56215404297952dc1239647284fc90ab0d3c38580852dbe5534b75950f2b86104c42a862b1e5627dc0654a39a91e2afa4fbd4112f922226b588c3290ab0d3c38580852dbe5534b75950f2b86104c42a803f293e22224ddc0b92edd22264448c8c90ab0214bca834f0e160214b6f954d2dd6543cae1885508270ecc2094855869e1c2ca6780852b86543c1d980cb0c563414ac5885491cb152c8f34855ad625ff42898acd166631dc3efc1351dd91bde26d93088d5f3aa4222907083db07b4248848f14711a8e17d868185fa3bca311c22724010fae326860d07d512261c58ee088275284340832e87a73ca4a0c86ad0dcd0b1635795350589032e042979501950b664e1834e857b02e4bf7426da7a20a92065c0850196536c24498212822021406591b51e0e4fb4a87892b045a5cdc198893b01a61eec1e68ae52b865cbc31582a907260e741b39611093210ec5c386a32d9e09b48658ebd056b0bc4800426d93ee2a9464240cb95ca10ec042848930425874a08892b0c56032c3d782a92e0e0af413682b4857b0164b5a82b78e0226ea136c70b299d032e042848915ca0aa41578ae706fa0a14afe843b2b866084b97961d007e504449580e50c562e1c15b82b504da5b3c385832f05b2303c56a8e9d05ca08745a683a500360ee48e996111e06214c06587a1231621549678bbe856f6084a08862b24d6188c11f843b056e3fac73a8fd11fda3f7401883d30c0e198420987df0fce232c47286890dee3fba15bcf0f181e2b5410e83b910a6462c5a682b7057a2efe34e8c6e969b2efc2998bc295cf49b416dc28f07490b6619782d905b63a02572d6d709112a965a68ae5154a2bac555915915cd2d362998be119462d34b2c8bfc8913122404295c32e5e212c37748d38b8625fc0be44898912234c04295c30c56016cb7d923706225534795861b01b211ec3738a21127641841a74681807a1a04a57448991a6212c042862b16e630e461d96cf091230c45c1c0b90dcd0ad61a782b52aca2e0c7d248d390960214ae188d32e5e1bba7c7cf8f05e23f92377c6ef187141b60918540a0cb0484b3f50619d760cba82ece9d05c92e1e5c38b8a9113098c4448f5ca03f1fecb474c8d9dde0c14800492187661c2c3c441e59242079221dcc8d203e10ec73e501f88a610e47394c8d9cea3f742238fec887710ec7f144838906323280dd03f1d193bd601c8ef49f1b160c5974f899e5627727c2c77b25653dd63d789689ee3314455f8bb717aa22b46014f678f721c6a79ac1f708fd3b0650d871093a30ecc4e841a3a0c23b040d18f349ec7603472e4f578cee0a6c32488149e773cec9738e7c9e9b36fc99e4f478d2a35fa79dc43f1e753d0e9ed93809ad747648f34801909635ac4004f418b623e1c2874f3b888e39ba798cedf09fe3eba795c5ef0bce1972789c68b24853c3e56a8c0f068a2e0a574cf0f2d7a2ba2787c53130153c0e29c97ef06cd213e240884e9deb00c401a8e509d7b1ae4b744433886650fa758c4a308fe397640a8649287d383610e945e9b571e546bac78f0dea48b2219c6490865342685f84a29a0b5a2c61c4aed95da0a2a5aec50f0a2613642cd89dc8d03089c34042b5856a2d72665d6ef09e613bc7e444f189e242ec27b8ffc99731aac1664ca98e72516a64ad36d23ed31f62fb929a983f144c287859509b130563d3924497d33f3c7f284411cfd26967d18e6b08823e7a4b9c1f503ad00464c5801091631edc4584387870e26921b4c48512e504ae1b4812a915b08744564bcf82fa4bea21bc481086d25b6aea896c926b1b1449a47cb8cd21f2a5a8c6132f3528469f193209383179c989470d8b1a1c324cdc5f7133526ce4c591cc8de3262c888442d8de210b23f0c7b50fc1262ead4800692f3152c28085e70862006c2f484d68c5308fc314493d8c7e14e228cc5790a31241624690f28ab300bc482412b8256156245cc66b2f9122b634e97d48bc718242f1489f802e55423fec4db30311c361c487fc8ccf199c386488b9dbe0c147d74889860a35d477748018b66200427e8877967a32545a1484b98fa222c7ee84411ce920064e083051dd91cc618083031e1d18ae00b808486733f3c1828ee285ab307c9ee4017a7aa005a15acbcf0671) (q (ReplayFast.packedGroup 6 0x38ec22d8de09e77005c252c4a50dad39a639d85628963112c21c904e894b12c4252467d931239a2133c67d1e76099a831cfad1f3e18b4735505b88e2105a828d17f0ecd411e3cb820f082e037401248759cda3edc0758e128bbb21d42ee5035802a10223eec09f0fb9099e33e82669ec704843a44ec1b0061c8a74bcf9f1cd6115c7d44e939af2102400980e1207a20aa6eec7071bb925f612f897c9d2311b4107436d86da421a4a6c94d17a538e63db8017000e22c43a44cff933245a2663d05120b610fc8314c8388b238e256dc09715b52e260538f629343074494340a1814210c21f2d12907c92496050820e8c872684321845708b2411a321ce9708aa3a4a2dac6430b69203e492880e945708545154a23844608645114117822e2e1e39087b7002e001c3468cc6822f09f408b8c8296db004c2a845218a1e148c2904b6b95e62db45c98cff219d28365be8b6915de28345bd4af197162dac5788b89141b15b48674099813203224d0d039206a116c746489192720cf208bc9a1079e0cfc08b89a1243a483c32b8881055e0aa41e78045001a194c3de8017000e454c25985f7052e19dc33a8f51112217540f989c5141922462d083a4822f194c748801711222684760849b0b8e005c7a88d791f3e3eb4b76843f1f46464c86a9341170e152c08b50d588aa3ea27a8c709278d3b064d08927278d045e7088fa11f4e3b7c7a881169c5f18d431984a12b0e149c76081f50a9a1752448d1a71c2106562508603112206526f9ce2f060a37ca865c72f09a132563538c94a00f401c178903a9e770a5c30149a1802e001c6c289a11d233a4436487b7002e001cc34871f0e024c5479d825493431edc4d050c38e8616ba79dc293203528e69a28f3a8407080c51c50bb8c3a47e2851c7ab24e9405600a90149e130cfc7084e2b9c5605bc7844c419882471284ed1c5150d426e5198b6916ea52745bf508b887a3f8a271cc1f2b9e138a843c6750e89420e5c0927716f518f63fb863ca103051c1715075b0be4eba816c01709493a068168e8105fa3efa838d8692e69418623e903f81c2499a31ed545080653d431e832c84e31ac4138502996e628cc2488b7c9ccb61a43804ddd8e121022138c0e3059d099e965860284cb3774133827104ca3992290c50f0a261484b3b501b8c6e50da80cc00d1101405e00980152dca1e5a80ac013033620d27c5d5c722093c1e41a8d709cc74d147834ddd9d2a37741348e629e7755842964f29843a5a32787c30320513c1e46795612e5d3a9e0dc8834866b3a9c19a8343153d3af688d88cf0a4e14a431f95609d6f5cdc19f4ea98c3a5bea753ca87066e2d6a747c14705c93a068168f9c9c1b113482b479b8f3630341c88b12991f2e045b4838316c51e6e1c6838b165d1abe6068c090ad6301a350c3032cb910de21b86a10f361aba60dc78913b90d4e1a98b4297c342041789016909321249394b1586360d841074ae986060bb480c4ad58d1e3d1a51aca3518360e4458a4a358716420a4ddca35172e2db411d8b9292e7205423d479b88ae3ada1d9c1fd12e507060e681c1041d020e04183b3075e120c19e8d3889074fc4041c0832b5a015c042803b0f36020c04281012f2a120a2a7c5130a9e143a241c083010a03fcad6862f010a005c041803b293e0404ad6805b00ae5cbc4dd820d2dd642b4377848317c22ba40f249bb802e23a437796cf1376120e56a90c309065a52574c2e52aa63a9a4d7cc430ac5268e0c889ae933b07240de820e92770ecc0a3934e8dbb24ec7704147824a051a327c59f029518ae1a7870b1ecd17f609a89d4882740fc2fe901b087a3a3a16dc99d1346111c22c8f1682e72ba464740cb85520b6c1574083aa9a18ac0658173007a527cb75814b0106016c20985412786015cb97864f1e56021407e81050946016c51093f508fe435c317464faaca23a2209c1732dd615040658085020a00f40418413075e18bc0dc97bc882705ccb7585410196021407e8105007a020c02b86dd02965b7c1a7870b2a92104ca4c9163037617a49f9850882e7193c0b98b5da8221c820b9c64f27e6179cb7596d7007e504405c92f902e627a41a741738c9e032c9f9939500ae17a4b7596df007e527cb6b817301092d3629a8aba954b14c461a48b9aa0e17dc80a464f95ce5ac45a696eb0c9e22e404280cb0c560d3c1d787bb157e2d7424e922f111221542a895f105162a925aec4a318662154122855108d614e4384948e969b2b9cb5880852f7e193c45c80cb090218ac1988b5d0c8a3cac38c8b4d18662154122855108d61c025a6c42f10aa31d46348acd1c1a3042327c62b2dbe193c3908f2b1699193eb7580850c56193c1a783af0f762a9430d8f2b2c5d193e042862b07661c2c5ae861b2d563e24327828b12fe5fbc6544b5d8e160214bdf96b11172032c24094cf0e361ee455f8c33189e300c8b08c5282e7041407e83b30e1605cc6c7955305ca0dac15549f79dca0c147ed48b991725bac0f2899b20b922e6b7596df0c5622e430d8f2b2d56197495f85f116ba144c25082070ede515245cd6eb010a032c31585130a1e22e474087b92e7e27da740c0b901fa128c23f805b304a533ca2a84092e6259dc3118cd5a2c60792651c129024a3354170454f8a9e1362642c999086131be7718e4b08b23bc2505d1bd2e85) (ReplayFast.packedGroup 6 0x311e06d866d046e3d1a4a8c0db051e0ed4150829f0502092c160895118fa52fc226d71d095a11324a8c66d046e1a5449f448b9c664cfc647909a86e70a041a5942a839730cc6278c51091e0ca20e3d6951a0a123c62340c7817e031c01241bf8632512206dc33118fe036c1408e332dc22dcc5c08b6907562df206dc0db1c0a31fc63e9455018a0a8c1b981bf2e3a5c1c97b41bf895a08fc68e8951038e072c0df904506321caa1b9c0c5095a08fc68e85c503a2047c09181210282209c1b98c4f2126172480941c7838e117c910848b04ba13f44004e058662036c1518c7f1cbe0a0471996e11c09397e06d82a318fe31f43cd8e5f1d4f0cc47888f05210e4194a4d4e5fa8aa44f404383d12c9e048c0e692212486514c3c797fb0a11370e89e8d65ac9e047408f89de98ff036c151817d15a931b618193091f9d2e3eb708b4d9b862dca2b7ce4f223650aa245d51d13750d4e245856f06a526ee7dd8e131f6644cc027942e92a3488425490c71f6d21de2b48583165120a69508fce8de348843fb86f12e360b1a25dd33d22fe1bd225bcc811216413a21bc5a710510ff618792351fd10c3e5c78e6f089239d20e6c25b0696095a0b5c1ff03ee075a06dc2a5039a0c3c1cb83fd01b607940b585f1086e0a041a5964704b510de1a7955d063238cc25b416ba2c652fc1708e330502446c25b40db87fa05ac0e6830f2e0e02e416581ff03ee07640238a17244216a406d84bb0996080a1fec16b054a073418781c503720ff421b89f92a66583c0854437a7de0cc4a2a8437093f0a041a5872a886f515475389ba87fb0734152830f17560714a9b816b072e0df419892212d8219ec2548ded086e127c5a68c32861f05ac63e9455054a0734043837d06620e94b8380b9061e0a041a583fd2a4249fc1bd825b002a526a1fec233201e16cc910895101b610dc9278e5f256e0ff45ff430f9aca0d3c18c85b32d6221dc17941cd82d60c3c1408c6d21f20d2c1528397047e3474a2a8c7d297e144c63f81cd0e564884b608951256e3bfa87ccc6d061e0a940b5834b1ace31fc8834c6d861e0a0411f8d1d054a05ac1a58c6d038a05040a181b9106a42bc87c4c6d861e0a940b583a507a20d2c1408c6d21f3515412d4c6d869602e416581ff2e0e0dec63e90da861f0c3c15291231c6631b41cb9125069d31b60b5830f1c660cc4897816b061e38cc87c430f98da4fc4152816b069e0c7c187910f2a420f7c37f9110a21f0c7c1be867b221e446402e9110a2330704289510fa442426a187c34f06320a940b583a50e86443c18788e9190216bc4854c6d854a05acbdc8331069e1c2c88c8e33225a54cc197812118da44be08584810cf944b6891834f02d643e41cb9125aaba23a287cc33121f1448e05c82c8a233449488c9521223a447e0a08c6d828631b288ecb6b074944661a7831f27e20df433d9119038a05040a181b9106a1e7c06e909aa23344941e883a5221e4446a2a8256a21f02e416581ff16d5441e287970724f52daeb83837a937738cc1be96e116d6074c66589bb1709426e84d84ab218e440e7f5826f1c352dae2d98ccb16d53a9e12b8ea722a943e687c867ca15f02e450b82caa09f4a847e4500f876250aca2a84ad04b61cac009805d033240f423c884b209d242e7fc826f1c3d05ae152875f0d1e1a54485816b14312546b6089509e5b2f1c7964e839d0658dc5974e8387220e145f94cbb875e0ec45884aad9816319c1c78b2c954f32ec857437f954e0dfc1c68aac889b3a0c8078be7089a4282880d51d04a65afc02e847e9c0b19f43cd8e04a1f328cc5bf849516f943ce8678c63169e2ee206ec0dd29b143be3c496b90a7143261bf8b0aa143432461d507ba61241ea849c6a129322f9a5cdd22d094d2ba69848ae9201d255e3c3895695eb2bd45cd501d97fe0e2c5904ae9a6122ba27b5cc3b17fe2c849408bb28be71e142f94f4bac16129a764c62926793a4610d90929c4f389c7024c21a9a63a42388c7110a55307676484df09e611048504bfb9c82137c27982611ed523eea84861511f52f9e80e9622838f431c35041bb838e06ec1074bc79e9630f25d5c00b28090da65d596d106d2085c1c08bc717f52eae6108bab17ce569c60e4bc791e61a7434d8bc6a1db31446198f7109262972851cb25180631446198bb721462972857d3091a81423605490e4a0a70e0c1dd4d8b89e6362a276c4ed20a541660be869522fe1da2807d00f05e24162811d0e3065d3d2e533849318cd3cb66068bbb18ce2f744568ac89c4f0bb41818e2704de408a5a0cb5b150e2dfc5b488ad16ad11ce16f849905c2051c23995ce967f00544124369962e2d145998b3f06d22d02413cf2d1e9515ce45d8827299d0d4e24583530ae541a655f8b7700de2972276c4ed09de41627a5cf4b211a137c8575053a0d213cc8295021843a2d3e34e88f28adf15cc2b78589169d31de0c7855c90ef21dc63b5013a042404a1d6c3ad2555437e05880f0a1bb593477e9162a1af0b84ae784988ccf199c4ee50d58a1e453c782501d86064072810c30305da4082388c78d0f2a1e6438848938cd6224a651cca305c5421e6288c4f1866300ca518b2491bb1a84782914f23ce314452e8495189d1a8635088dc996728d4659504fa56e32ca71dc67322dd379e0e085b287cb0f943424de19bce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36c30d8191070e0a8c18780c513ba595c334897592ea0a2a37bc61b13ba595c7c494750cd2097437b828a92eb350465d8d8b154d1bde6a094770dee42f2468d3471c1d1f86a9b96b08977384c6ff8c7e870f036c0c8830f13f2199a187c0db03221c6438b8c1b095a3ecc6a541a9834e06a472b419183220e7c18787b523621da43f08733095a3ecc849430f861e06443da83af01b6186c3ab88d0861f0d340c8c0db0c360c3c1c3819107460314b0689f921a61d5c3ae88d08323064425d82a302fa0a8418780db0e321c5c45d895720b215cc39b863528522374ae28add2c320d4c48891c091bb03ec9c8419189760a8c1c3830f01b6186c3ab96ab0a7e0a2c0c88cb516c231fa25dc387061e036c30d89f909761ce438c88d18dfa197225dc30f021627e41c380db0c3620f4b55853f09461c5c25d4387861e036c13b838711a206461cc988307621a3c30d82a1017a030c8ea952903fa07fc98f819123824f64b0c96b9127d23461c3839901b623ec1879521070e0ec4a99810b0946258410880db07320a9414791dd09021ce4347861b0cf60cc42b2875d0dfa1c5cad790ef0a4e43cc0fd4387861e0e1c1d183df018a23421c3c0db070e237415188fa922358ec28948fb8e32195482c48dd870e036c13b830f0c3627e4085848109464cfc38c87170caa416446984ed88d613b225dc97f013d0e1e06d830f0c361d8c3ab875d02fa0e1c06188dd12ea1bf438b834b09760cc484380872d61237606d8277061e186c3b18757070e0a84a9480c302fa1a3c33d84810e2e0d2c81886550de612ee86a8503295e12ea379cf71010e479c3798f04870f27e408582a509460d2c14586b12c22002c00d82df028a3c12187c911061e0e8c3a380db0c3612b47d98387107a083429f87191fa23d547e28e1b1fde5fc48f9802f2a2a23ec43086e10dc61f147f38f91229604b4bf043879f6612b41d187190696195482c85a7070e237204fd33f054a516c143809e861f0c3c488c399095a3ecc25fcfb706063fba187c0db0c360cc4187865d0a7e12b47d987191a961bf439b917914190d1e6a08cb526110c3e1a58fb3095a0c3c151947505be2f9a187cfb3095a036c12e80070d1e0d1c26d89110ec641ec8188509097e0c3c37749119f6612b43508387a68e2f9a1a3c331210e0d1c3b196d91fd10d1e04386a0850f6014a1f409f813e11fa06dc0db167646e49b0823106fa0a8c1cf8393050e4534a909455068e3a9c7198b7f17022bbc5b18b7302fe1634b32891110124d74543428781b60d2414342c59c660c640f2428781b62cec9b091b9053e0e7c1c995b7058a0a1c7198231075e2f1c2ec428796c62d6c1699569050d0b168dc839f072608c43e09361070e344c71982e10dda0b12689d361010e07921c3ca3316fe2e045778b6316ee1e8c10a8386978f4d8c2ca9455094e488480a825a9677036c5e382a31676344a395cb8130722df21a3c3af068e1cac1404d1381b62f1c1ce8393073e3ecc1a683491a2612b48814d13950e2e045ad8aef1a2659645b142c5abda10b41629448942f285c1634fc7858247da5e3c0db30da2f1c63e8fb3095a036c7858fc721b62f9a7e3cfb3095a1a827d9d0a1218a124c2478a629ed71bc4a8e4c1dae5e080a5e3c0db0f6a1a3c34a817d143113b6151837d0cf61d8c1d18e671ed5113660e8be909c23f1a1edd199059906fe4008c0307162c9206dc4ed0546113406d867b066206fc574810b09020f6c7538e33178d0f6e11794552a4227e424f41bf81b606fc140862a837f036c31583db09da113406d8fb3072e06fc0f2900f83a64f027d9cc7d28aa0d2c12d801507a23d5ea4d81e487b713b414f9221094e036cbda84ed053e4884253844d01b60e9405c83db2e01254633682a489db254427682809e8f2edc9408c509d4f08bc08380d52221397e7df8801060a136c702c0871dc113b627689509a0b1ee450c44ed81b61134276825d18fe1e6cb8e818d045608fc68e9455093d31fe7d88fbf09e62002574c22f2d8113b64a880db048e09742268c7f0f7208fc68e80b9245617543cd81f709da49f424c8ae898ff036c22687b90e3602e43848c7f2442490c647c2cb094e07dcb804c7f848e092412e823f1a3a0a3c15f84992e3a31fc26d880098ff3c1404381bb023a05a2272cfc71f9e13947e44c47a67e5fbc2534bc7950e2da45bf902116ad26ee9108815217d113622689518c56036a41bca5918762ffc9ba8bb2889b0a0411a8ad486535ac485140db988e036c11b829f0542113419489bb106e042c24083310cfa1e6c655483781b61134623832912a208dc14f82a113760a041a59455106e0f4412d49bbaa42447ca8f495189b6097414f828f0502091c86a934715d120de3cd8c7d1d4d0ca619880db053e1134150810b0902311c25180d92c1a0ca42d9879b09d9122e11b824b058224fa226c0db05420a7c1428331089a20dc4a8848b1c6525465b48b7f14664dd45ab4837889a036c150829f0502122e41b823f0cf612b463e848b1096029c6f68f5708be24dc18c90db137642b4b50838d178d20de11f82a1053e19ec256848b07fa212c3ab875d014e20547ab94dd0c52166c18c90a304b64554472448b94b230e461d8bff21422ecc3d68836889b036c150829f051e2544623866d0cf6122c34b95170899) (ReplayFast.packedGroup 6 0x3f7a2f9d09f074909b604f826d0ae752f44a88b7084db09b404f861f0f5e17cc4ab94bd0eae220400588ad2f0215cc623475784da027c3d787690f2612b439c89570c3e22047d9800d0e9201aa136c09f297a027c30f826d013e187c47d875709ca248e7d990ac91f716841f648d786960a0416095e68eaf027ca5e809f0c3e09b430f80070d1e1ebc3ab8a19243a598c256408196562c9c2998a7a80b30164040488f919e42fc880442d885a57b44f546e3860a3b5a294c6e10dc63e4a0d4c1a90a02223a0d4c5270a521e14ab741a583520692414d265013d209670f80eb1cf1148e2918ff890034a0c1d244e7a95e139a3c5c2491f8d19fe12491f68a47387c96b8fd489cf05141d2811f274d1396baa809f813e01f4219c27b01050e1e4bf945480fb01f4041809e8323526c2f8882480fb0d3403e825d069607948a7816ba3ce4c2419c407d813e200403c83870322474c069807b02d60e5c85b81d325520a8c03e80d300f609741fe8bfd08660504bca89d321b110ce82793f709ca248c2918cd90c4a23ea0c8c801070e05ac151950f053e027c03d8191074a52bc5b5416b82fa027c400807b070e19fc12e878b018a474c95482a523da05ac0908141024610cc8228cd91096235c61984e710511e2e12e81910f36397a3a9c2df03c90e1e1a6834b070e1e2c1cb81910ea631f4170475384ba01f43a98f011df6201c6c093fc8ea7027c40080fd020a4fbc12e875309b64c2466c478b870e027c40080fd020a040403c807b0cfe01f40c882a51a1a2f3c63e895500360a54172878a92ab05f44aa90d88f172eac2d180b91d610e1e1a581910f160e941d8809f100201ec080810501fa0e1c0f28c7d21011e2e0c8809f100201ec080810501fa0e1c1a582a502fa3c143c5801b2896051a3c5d0d9052a0b7a1c3c145023a1694b09801b0f321e2c1c3944a900326f404f825d03220d2c4ba899f12ba267c12e803d0296285c26d8c6d1001285e9a88a0d838a06e431749bd813e06444f1834b133e25764ae81e48cff027c13a867f053e448a4aecc7d05c519fe04f82750cfe00ec1508a172a52267a33fc09f04ea0a9414789bd141a49b405c895d26a219fa506c275057a278c1a5899f05be3c124f1c3d126a126f604f82750172311a4cfc00d2ae12556a25859e92474c247e048fb8c16473a272c4e508924a8233fc2c9059a0a840b54523a6123f2a290cb890549120e1d882de80fb02e403e4407988639a20e5c291142d01f604f848304ea23ecbf7807b03220cc403e834d2f2a4fbcc12805b28aa5ee4203840925521b9c3358d0112aa570cbc7967720da144c27e81ca80fb027c02d848303225154bdc840708121274234834d06964fbc03e85230a42143c0c597311b1d148e08280fd2f720404240807b0cf6148c0c5867f1246463a291c5b309fa3dc203ec09f09060d2c082819118fa03f49f79081069a016ca2a840708d2127420497b9020201ec3a9879f0fe6167c0fe90e50a4601f44b782950a1233c4b8e904492ab02f4872976a91f723ec04f819109060d2c02d807f007a0034c12871b0f7231f41718fb31dfd0e1e1d283b1070d23ee04f98251ece12b2456cca90ed1064605c8191115a027c241827511f642543d78f4d245e1d8c0be48ad8322027c241834b04ea23ec05c867b29b622b484a8f4c915b007c4f389e3137a273c4aa899f091e22b20ebc75303ad27060039475182525d668e8d411ab635846c0881091f7027cc1294ce906f09d404146f78f6648ba379c0d70de3488444f4071805a01c22e8c0db2855113613b853e880b173c2e681c1070f083c9d9853886d3564c691430f8a12244426c41a7834e37ba06dd22101b5037eb9580df01c610120c8c00715a9036e37887f70bca559a04fc09f01b60c3c0c880c5070d06460c8830f013e036c00393610c3619ec4ee96571f1219a413b834b27860a2c4e08f2d21da1be46b0430f813e036c187836905460e1e4fc86e902150da606d809f13ba19a430d965712e90c3e04f819101b60c3c3dc83298e2e3e2460d83b11acd0c3e04f80db13ba19b437b82a4837f468c70a409f832249040c8974d0f661a3c06d861b0cf60cc40df898f0cba0834b55853f0c660c3c04f822f2f2a5fbc917957b123a12042b287630eae1dbc71789d1076234746a08d3d09a22d846688bfb06d1027e06d81bf0c3614fcb558191013e0a841648328813f036c0c8861b037e14fc1c3865d061e18ccb55820d107a113431987b3068e1bf43b787390ba2027c7a5444d999611343b7801b289513b67ae82611c49113626d8ccb09ae1dbc6a784df1a810c3e3d988390e6e07e437e41bf83225d3434780db0cf609dc18782a1054605f40df822f2a5240c41a59701123a120437941bf861e0a8c06d825d03225d3433d947511f644f42d081be865351d4ba6867b089a5d04194444dae9a19ec22684db2b120d1c6e1444da8ea0ca685e8328861f036c0c887b3061e08bc4fc8ae92c5a041c069963302fa516c49a873905150c3e06d827703220c3c1c3c7590ec65d343d985d10baa120425381f9267e13b4145430f84ba0644ba6867b061e5d0404381bf837e0ca48f38f1121ba3d92187c0db054a0a1413b81912e9a19ec19884a7267e20dc18790a30b4223ea187c4db1996165c40a844d17d259342798cd88323)) (q (ReplayFast.packedGroup 6 0x483c0084499899616c21e2c22f01b212740874313802e2b1c2478ac480230dac008810a82e7071c7a98844802303140088281046a05ccb8387af1b7e3b244b14173850200441cc81731b7e52fa0b9c011053a0a041b580171c7e0d2c05c924328565dbc0e38efe80234eac555828106d60f1400b97950172004449b976f038e1a82008c28115560dacbca8a7f017220ccae2978f063208fc1e282d101560cc400b801124fe490c3d08b11054243346138173077a143442b88530aca210c4238a81092e0c4c58440118502005c06b824b09320a9c04f8c7d0021126614082490632235c1478498878b2aac1b592990502571441983c5074a5e5405c978f24fe24dcbb78b710a1e080a5b8c88107de179c28692950b5d0f1618c822d22fa0f12555cf0506d64c7c14e93ab223927ae00b887d013d1bfe30f809e8ae7302c5968c5f1ebe319a1b5c6ff06d6005c04f8573106b1a3c30f817d1afd15ce00b8573013d203e0f1945d100d1bfe1b5829f05020a8ca90953310020d2c1c3c235002e027c30f829f05460e1c00a80d50dfe078456a869718fa0e94a4d93a6870f579c12d863f070d200605c92428aa70c64651442d845e005c04f94bd22124994b6082a5001619b414d8b710e72268a1b5d3ab06d50f161e2842c86d70dac555810301f60d2c3dc80b90e361c14651855324860a74782455395560d2c1b587b905025c1c499804901f60d2c08187b90e361c1465180e50aa51c0e96b8fd88aa7078c3818f0088170a74400436b8aa62aac08180fb0502030c05e834b06d601943208d0106e61aecc0394f308150dae15382811e0a0dac27282b3106a203a4b2c78f30c5154e555810301f60a0400b80c3017a0a7425192210aa6340435d856e8aa72aac14e801709464884062810301f60a0411a834b2e0e02e446e8553074a362c4fe91c100c220d40cc89650a45154e1cc87af2e6a24cc4f585532029362e06283a5053a16bc50f8199201a277a555c2af03ca0a041548aab1d3a0e94b2394bf0f5e235c3724aeb8552035c14783a50f5e3d4cb9f8cbb113d2aaea9082272a320f7c0698d8b0bde127a540c01715d62a049df8aaa984f005c613436d8dca0db429c4dff844e1bea6fccc03166a3d1c5924dd59e56263c30d96ab1f124afc3b74d8b8c4649ba684cc851a111d9e3c3878f0ecd36161af84e49b0307fcb1492909ad3188450c4d5ba57e4f1a6a9c1e304de3c0231cc6390811353e0699828880b1d842024c8f991e0e2c8644d3d89c238da691c815111d233639c89628147028c87486751199107e4368091083d344e00b84a297332e64141435b86b640941778f449a1b18648cf4d01846a019401242f982fa0be2671d30d035d3356afc95d6997b1a6c93c49d582fa45fc45d457f8afe27521cac3951c11246e0a3891a9977037c4dd4cb988024d12654cb2d1656123c5904c8fac622c4a1b5c36b09c91a2630786892252448263fc45527c931b681590270c5a3a2a48dd0812b9e120a052c55301491ab63c2970e859f1ab448d42719c9e0b3c1389608985732f4a914c13802e12048d081c6979f2f3c7578ed108aa3b2a5e7cbcf211e115c85a4bcf88b6116484444e389c6143a37dc017179e042a304c6090df5019e18c806692cb25941cc8c8097fb2cb42c68c6697f70ebca90914d13e52f9e74e94671d752f3eaf78106978f4704a994b89842e27825b5cb7f0d062e025b0cff31fae5e1c7f04b5396ea2dfc577908316e5236e71888da94a738c45a9821b14a528ae1098a2a96b70744b274b539c62236c55a444988923f3259dcd531c1a3a8a56ec455087e3cba553c6190c1a3f2a260c01b09823952159d345056526c66f7893d860a38921f1c60b07c5156e2ad85811279236e11189b08907120c46d49cb83720512164d22313960b22526d4e114f1288e7e284f51dd1287e86183a4942f1e5416549f18b1a244a4e9c69313a5279e0ee972e93a70e7c13646298c52096a49ec55b0ad230aa2e2c2552d7e46ec49e4141828217124e2c5af16a63752412c8251fd1270696b8faa937b1a3c49f49518cd6365ca0944678cae2542100c20108cd26dea1189c093471eccb314995931632e21e4c78307911fd601089a28c4703143114395872a1fd22fac5f51b0924c611c893092eb08dc4ca4973800e005c4f3415b8f52056a4b7c021143d135639d84d492cb040c4f84945846a25124aec07b12dd0d561c8835492af3be49fd49558e7627124a8c7b719c5249611a896488cf07cc2334519842e146226cc17d260d0f263c78d68878f0f24c0783c683bb07f4102908c83b74b240ee41a58286050401241a3834a068a0c4c1db0312063c26c492392e609c248bd645149923ee0b881751bf11b8e3718f5c915b087c51148938f66165cc4047699126249481e47318d560b2a2e2c23f1a3a1712356d2fd10c10bfe17f82fd20850bfe787904285f326dc1bc42f78d5a0be477982f71f7d0be617c82ff1dc11ab63988f9c89cb051c16f41ef8f560f04b9d885703de407a21bc61f06530fc421b426d813e09b42728769115a0ca223cc82b08f21ab420443298f72187c5b8945527e622041f6892100124f0c1a7825b06520a02456c769013e09b414f84e52442187cb2b8c8e89cb09b4272809f0c3e0e643b183ed19aa14323b4c4e5095a248a3abcf7d122e) (q (ReplayFast.packedGroup 6 0x195432c810100f2005c07296f3304a5e9c2ff8d411d1a40bc2e180312e7a155c81c45ff81060974950455798fa25d2213c10d0422344a17fc2ff25423e0a17fc2ff0c323e7a17fc7e31cd5043617f95c3021a48dc1088c1d010609ec13c82ff2b8624e49d5815d021a020c13d8279042248dc17f84270caa196400b85572a5224d4495950f137a504c4ae90650d41155e00b89750e0a4f2463e4427982e570cb978ec50ddd0a6633882991e050bfe213810d0106084413d82fe899b005c0e342ff802e071c17f80ff01f20b5489c87f31b8a0bc46b642ff802e071c17f442781f2474a086c08304f64fd4041827b275619540868427108a01ec03c80ff099a00942fd8659144261a4bb786e7084a609438f87af0bfe255c2ab91688bff05f42ff85fb046e14ac0fe837b11ae0754a7c930291af0e940be484584724364266ca212ec1109e04180d900f2043407f801b12de01ec32c8021084e5dbcc038424884f1e549478d74821b020c13d8a2101060434010976f084a109c2669806884f196432a86e72062479433582a8821b020c13d93ab0cb209e4ae1893902ba4364213892b0caa235c041827b0caa4eac32c82792b8624e40ae90d9108a020c86c80d9021a089c9d5891b8552598414a83a491af288449f4845884e24ac00b86970cbb28844de415d83060572273cf9f1f523ebc27c93e484235e54041827b0cb2084407e93f5010608bc11b84e721b20a646ad44e78b3e051c0f2421181065e5424e81010552196400b87b91e960a943b1807b246e504c79189e7010609ec9fa80832f2a040415487b90cb2005c24e8f4b054a1d8c34b89210cd231f4791941304f254a4a0880fd04f60f3c117807900f625dc32e88452786139c10848458b62074c0f2465d8b2a269c4d746338d2a197431993c8906b186c49f480f8c6a576a400d11b0a56285ca15470d8b2a12f49b785d50f1a5632311c02d2285150e61d8a59091a30c2271c693013d132e5468c1e898f2dcc5b18aef14661c345c0449f965e10b4590438794f616345644369a50e268491541ad842a02c40d64267ad663f32108c5950cca138a0b9d51d06d100460b989eb002205cc00b8267042205f41c38017013e1bfc152866d106a1a5a1c3c0fb0206370c0db859f1e0e0a02108c017002205cc13386490421099ea13809e84230d2c14f95212a660a04400838682e74eac008825d093e196438c83f10996042c98f8173018a010432c865504ee149404383d1295e0a9c263826682e7042cbca8017039e44e4392808707a2602448884db053a4fec1088173143d132e00884cb055e03146e144cb80221924265822703a64f0437d44cb80220f4404385250c92127c38c871704ee005c1548f030f1e5bcc26586232e6a166c1cc8d092c21132e008849f0c9254cc1e887170a4a1c6413b82a91e065bccb9795fd0ce240c432a8017230e548432c83f10996150c74e96c3138a247c3774649839e370a24fc49f0216031424f801111ae042c40797f3101e010489e811f295e02acbca93ab02620cc400b88450aca19245888c73219a329c5638c0b092e2cb2422c087122244f2407c041295e021cbca834b2756005c14e82810ba2203c3d78f53108a1a82407c041227a047ca57880e91af127c085849f0022021cbca85072e0e5cd43288045028a047c2af8c81295e4eac809880f853a44723fad7072e69127e24f8227018a1bec24f80c5055e127c80780108ea712f4640449f8022370c157849f0022370c240828106fa4eac53f953300220f44043852506960cc411f82a915d60d9ca15825b12665cbc2f287a107e21acc2b281fb077a4cd442b8c572a7e2f62359c2450ddd127e0088dc32a4208bc57487b90e361c1c24f44c781ae5fbc26389948baf0e741574575845e175a25dc5a10ed9122629c8321126510b62c68575165108469848be0802310140be80110c8a0cc400b93ab0caa196438b87190976306c3c489d50b8640c42b2869913d6027c240842d241e487437d89672a66570410881fb219e27845958a01091112ee202817d00221c6432c865520a24eac13b82af018a483c3cd84ba84cf1c640be8f250516099c33a94468c93477432485ae8d133f147ee8fef1dd23fb443d86610d11150e15480171d3a0a5414797e30d663c0a265c2a92a66359c113951907be150a202c4cb0022005c1cc8405013e43c4006834b0ea510162658399002210140858277002e57f4154862309464cfc32a865906961c5c2e1961100361d4a311c2a9073254cc1178ae90a86041a265d3ab0022101408586e92a660aa426582272a320f7c31185439a9e48c414544cb8022101408586e908e70e9474e81e4880b132c0088277053a54a406284052756195432c834b0e2e11cc1cc8543101e4c7cae288d7229e1fd246bc0ab0e8645144d6480f8a860df400b848103ca453c8f38df88a87144c287914f143d11ce00887190e2e0d2c20284cb018a09dc6b384732b8a07948a785430feb14ac10146a1838e01aa239c29d2a52005c081847303c9101615180110996343413b829d2a52031405e80c304ba005c072822f078a4eac32a865906961c5c38c97950baa03ec48d86a1074a1fd43a185b109b6203c202896d15a5203e00b80e52c4e4704024880e8d4308bc00b80e5123a20e43b095cf142a4cdc8f38ad28997) (ReplayFast.packedGroup 6 0x11f423b81f7040a1da41fec6530e75023e39392b71cea3f147bc8619011e0fec61e8c39304e04321fdc84b29760ff21a3c1f90d1a082c3938693040e1b3436586c50cf65d5c931910d0aca07dc23e94bb068e0df4151884b19e50d1e041868d0d261b3436586c5002e001c1a382a1264a508c93383fb08ce2c421a3c84b14b228d443a4241a5b607dc23e8017256e27d43c6868d0d261b3430d80070ca63ee4742884d11de3a0c50389c51285081e34682068417005c00393150b81081e30d86cd040e5d5c93285a123f61b2c93185d9002e07e4362800709660a2c7dc884d074a3c12103c68d0c36220400580172822037c93283f103f21b3436586c5000e3a14259884d0e5e0a2c286855130a24adc03541f9802e1b3436581f9221a082c362820708fa4adc6a54207840e196c21280de840f1a4c00b86cd0d9607e488682070f321b140038a1b094214ac86095c1099211d42d48d4b1aaa332c2e48c4e81bf18d430d86cd0d961b1400b800721821a4c34680df2a3a11d408b8331068e100c749873b1c8e1c0412043478662186c38a852104830ebc0fc8d1d196a09048868cd114662df42bd83468a431c1430d800705161cbc37281950e7656d4bcb8205105650a42908cf1104e14246278c5314ba30cc2c0882488eb18d430d888124ca002470584092b82081410384751055037e1da85d301be1cbc75e494d8e7a18dc4af493384ee24ca311c60d04de013c31148ab8a962052100c3d100aa002410081c30c5d1dae0e4905b13391d764558ca4859f3ffc71182cf1fb1169e1948d930eba0e8c920807d0ed6169c101475d8652604a1d9c52b02fa52041d946898902071c9548fb280fb1a4c21b832900fa1a3c34a83a302fa3dd221bc43707461ab4a67832986520e8c25c817d0f5e195432c905089c7014cb0644b9886e138c25c4437886e499225cc3a30d2a0ca425c865513a912e61d1875d0d1e1a540be84b286532534194895109720e8c15344b989720e8c3b681d122ca0314194894d248220543a384ad1f661a2225cc329129a12e44a8c4e30c650ca690e920f0c3a0ca221bd4bd086d25361d18bcc809b01341308622926b4b14b85427184e242fa499c61d0a7d24ae7908add1e3a110c78b48f38b7616e463c48458eca211439a87332061235eb6983e891a727e40084845a3861d923f1c031283e544a3cec031005a376a39ec25d010614ba392ce852e0d1aa61d782110b491a860cc8743201a083a32ec5e90bca2cfca4d45ffa29e4f2c9a9411387ae044a2e9d33f2549155ec3d8f488a3f126c88944d58e02321a267d21d2ef9128e2e985d50f7a129a213c4130a3e129a209d02d0945101e1a283c0815f1a6c24280ae81e723cc42d87f1111a550c07942ff872e49ba144c08302150426108986d01060bfca99828902465e3c660810885ff61b408485c7039e1c94043980911d104260849363026208b454787bb079a460457b82ff29b62e7a17fc21306922d7c9d1963507262d9a087c083021d0426108822d075e61b41be953703a605142d2802101b2101c17f80fb021223a2203c017080d0bfe10883af045a61b40e985a501b254dc1be801705fe101e2ca85a116a50bfec3681d30106042c24094db07261caa16ec1d11b8504261088183045a1eecc0387092f1e367c0a291ed00c635c408480530e350a6607d820113bd0a369209546842308b43dd83cd06fa00f49d5804106922fec1468211075e5484a998961229a003c00594db055227a41c98299287e17bc2f385f70e2e1c2471984d5002e2d4a146c017008a027a108c041008a005c04f85d683bb5b5c04f41838a064fda0aec66305190436019932925a5014e041807b0cb2220402940b5ad062762029c05302ba020c9d580b5021a2ac41998aa0821b02d4029815d01064eac4a640b5810609e413d954500a60844377405382ba043404186590caa084413d80170946014c23580b5282619ac0c18d96816b043405a81010551014e05a810d02020aa405a8083002e084408684a3020219649d5807900f60b7417f97b92cae3ad4152842503ba363c964805285ff0b74041815d0cb2195413d865d03074eac4c8818285bb020c13d93f4816b020c00b810d0202196432a827b046e02d46a0944105ba25d43368c7d0f3a365a16ecdb519da336a05ac0830422043432c827b016a08dc00b84a30d521e1c25940b5810601ec03c82790caa196408680170422128c05a8237020a040413d82dd084a60942e18557123e0bfc0c58957080e33c483b42ffb0d216bc621928c82bb043408080830cb2195413c807900f609ec21382ff02ba104c05ac80f016a0b72209c413046e005c82089750e0a31f451085c2882735046699441088235da0aec08304f634e408681010552057426782ff021a109c07e810101061964108807b04f6005cb2b94132f723ad420982a5084a07740e09676899f043421380830cb2040400b8795304a3ad4a0982a882bb0bfc0868427010609ec32a865902024eac00b84cf0f2a1c2cc128eb5055205744a844cf899e4104321846b0ec205f42e144cf91a611ac152876308250bfe267810d010609ec080825d01ca0bfa267c08304f609e432a865900f601e421385ff14420b7611b8eb5014e19dc8f28287102a009495f873d05ba133a2ffc237021a109c041845f04f6)))) (q (q (ReplayFast.packedGroup 6 0x3f8421f809721223f8421f8097029a0c1478f414d9fc210fc21c809720fa3504181864920a9025e7f084391342025c85592a70a0e0c1479b40979342184c0a69753254e3bcc28080972161065e6b290bc812f26ac722816f05f6412c88a85e9026226ac722809701ca040c07d94e51e02154c7b740978bd212bc0988dd300860c04780906b03aa51d406482e305ca025c0cb8b150732173c2d749ab9ba6259a0a6c30513423bbc021814c93433f842218ff8829b141c2e981d11aca053247fd80711fd251e080820184024d4246dd46b128d0b762e982dc8403174c1004407843a101a138c0e304e10ec61d889fc8983003426046c38ba61b0a468c7b311a1147e3de851e84831e5412047938696020a398ca530b8e236a10cc21914550f263c983c88dff1a4437f43c7802e0f1a337c2590be208d42f2873104a5056e111815a891719bc8c343b5876a122a1b9c373050526767058ec087cb18441f2437587620dd24cac2271409076e0be81da92df174c6e1496982fa4142489c22f11a71654b9448d18e6e592a42fc7ad0b8e087400b838b068204d424b885f266a02ac42b885b09021fec404810b299a01a49af418b83165482460c017055e0f1c152483583d63b3236dc69310691b6636d808f0db120d619487b11e751efe3528412813301040e780988e23011428292088d6f1634b1a4697802e4ada333c213042a085c51244b980220d3a1e3c3c70972014c4f5872089730f1c150810a878f19b41e389dd0d2e1bfc39043c785420f1c3ca86950cda08dc25c85a7ad56533a1e3c695054219b411b83c709731ebc95f8a190e3e014c46943c78d2a0a843368237010627e43d78d7f127e4afc37e86350ede1cdc7a588151d690ebe41b933e87431bfc34b43558caa0a0a162c33f0cf908a606b899482230444114835482230444349809f058a1a541f88c8c858b1a4c04f96d70d2a0fc4a5e81a30c8a09b44698b73058a0d3a1aac1a317fe169c59082170d2630ec3d5867b077e21644768355075e5a1c34d83a118610ebe4e786950d1e19144b48f9d03461da45ff43a189021a4c61d89cf0d1e1a6434e86b717660ed44b79221106a0a7c7dd4355842e5adc940877b0d321a6c5d98f6918622fac910828526f908a63498355013e169c1144355834610dc80e41118742068c5ff84b91642085c3228693187619ec1aa811117650e8625c822886ab068c5ff84b91642085c32286931876273c347867b076a08a4b4286990d3620d46188637267d08a680e81a38cce0ebc0d1869325b61efc61e82310452120495b86a5011e1b6a114d2db046230e455d89f516425f1c19892bd118222fc3fd918306aa280c8d341a38cce29641d7867b1876068c3f78c391f66088c3d48711045202ac15092c7078e2eca114c5650fde30e44688b21074208a461e856b186d23462b287ef1872161467a8c3d186e1ed4c4047118fde30e43d4822326b222fc46188f911da4fac5d992b91e2a5b245f58b2130ae30f20d1c09f0dfe0fc4a5e8667075e273c8dc82a51f6612b43368697086e1ed459083cd034607d4a0087110ddd199e1d78017045a46ac3e08941013e1bfc0ee91150df50ebe4688abb002e30ec1d7867b0546536c1ce8393187a51545908beb0f46084c09a89130b0a30e41e7834d0cce26745b948d186fa0e7c1ce839311a20d341e78a0709023ecc95b808f2561234661e8beb0e5a2c8452c867b134230eca818c3911a20f3a4d0cb731342023c39e49a1964223465f595f706922aec8d38bd3026a37bc16988d0933b08b41d780831c664534a908d7c8dcf48b4373493187261d1242fd62b10be318a3ffc52512611f4e10e838b0ffe1f4a4c8d4bd013d25de26d8d6a92eb0abc66f82a892df4cfc320938092cf040402b40738c1601ca233d43b222e119a369d1670da5257662c8c350d06316a01fc03f25a11566872955680e701cc001855892af183435c8453221644d24a8c25d0105250e029808485d30ba47cd48ef923a08c4136487589b64992426c0eb228d2096412858d0b022caa412cf8d18c9208e0478d2080af590ca12805500ae254a3ccc23f1a3a508c02e806112a51da61a08aba8e2b1d2c5a846e59b5611fa365c45521151b1680d86a72209174ea3c8d6105e234d22e0c083022d097e12f81fa861309a441183088af7408c19780c32a65148606b810e85870b0c15444c9888e44ac0489408894340dc9848e2921ee3d8223bc11f139511d6008828288cf00c4a2144258062503cab9440384c60faa1fec12122e24d1a1fdc1352b450d1e2c39664863b2cec6ac42418f0a0c74241420b8f5e2cc2103c08f002e001c348868d1a0907e652e8c330922313a06fd7930a11023e32d808f0106037a047c1f90d1a082c34982070d9a1b1430d8017000e19ec1a385d9011e1b342ec81f90d8a09021a3c1f90d1a082c34982070d9a1b1430d8017000e0d1c21283fb080611dc1fe9428880702ac95b916f1f8a3edc7ee8403087a119c6328a671702312460687ad219e033c13589aa88cf0e346048c011496088c3d29074880730f41c68bfe87f7081c0fc868d04160d1c34986cd002e100c95b83fb14b230f45ff8c3118722dcc3d280cf2e762aea201c1f90d9a1b1430d8017000e100a212c69303f21b34362861b002e001c33d808f86fa0a7c151808f0807) (ReplayFast.packedGroup 6 0x29742498c32835b4c8c151809f1c260bd470841a79c4605c470d8c330896114c70a92a71bb505c60b88c33035a090c33d8b35002e1ef452e81a7081e376c0588459088e2c9470a8e190b324874b3886d4881f069c121867b035a05c459a851f187e005c52e8c3318a6120405592a70ad203c470a85990fd2439c21f8b25110e216497092c1176e52cc60141a782e2090c59a81ad1c3e60ec0d34243986605c46298e2324ca38541218e1f08ae376c71282a30e9a384a121ce23035a30cc1218599189a165c52e83c512c2103c61f4597835a388c1218599189a30cc0b88c5326c2300c110838d270d090e0d68c3302e22c941218a5d0162376c1518e1323721e6a121c5d324ca38540d68c33002e258455f8e19013e110462081971bb506b6619817118a6104c62785811c3e16cc2d481ad1c46090c27ac0d92c19090e62787a5186616042408a5d095a088c36785cb276222fc4618c0311f2439c80888af17da54045db41ad98a630cc59a801714ba27d4601838d047505c62e98c3302e2104c62782431bb606b4a9095330df62afcac5822d164a300c2c1885e835b30cc52e84ad01621b6c5924171986612049208b25034e387c2cb8c4d09ea06040558569078a126c52e8c5101e25d343f590e71806460c42c8811035a05c455f4569989a30cc61f9193081d13d66268c331bb602c452e83c5113e30fcbeb840f881e38620d3cb251866069c6ed80b108b6111452e8e2312c238620d3d2a71c2a10f422a8e191c4602744b082a3250e069c7094243986613d49538e15189e090c25687bf0ad211543498e228ad3174c27a84810156297407890e711861ec411189d70b961eb43498c030daa3634be242438ba6313c61984f513ae03ec1018243189a15a470f85ab12a605944ca4243840613d42098c33254e38544eb87371126388c22a843f1c3e386406180bd0a9611a412148938ba6313c55f821f0406005c62884f5254e3854240867b078e48845db869d245210f43d787091c324ddc29c44f59c364a9c6198e15089610d47118e19054650a44498c4f03f2123c0c8c01718a1019eb9a87370e660c3a02cc9d904ba01647f0814d1ffe019c7e5950b087a3fe43cc82a12b5a14bc37f8f6b1fae13d45ad8eee80cf01640a68fff00ce5d54777406780b205347ff96d713f901660c88fff13f23f2c4ec825d00b2281477797532e26242c22d806702825e0a502c9f91f96276412e805913fb0c143e6419193f23f2cb6b861f0a5e0fc430f89d904ba2204004800d03223c024fcc25d0106276412e852f2fba3f5c27a8eef0c320ad615a8f968c33048418c90db03220b7c2f8801300ba0954ace927c89eb5244710852f0c32276427a802b05de219c7cb88a7106614ec7f9404980923bba4f3c2450ba621546108e9e8093012477949d984ba020c71949d583fe11b473449cb8d4a4e04830464b88961ae432549c5a952205a4d7c4f91de526ae04182750e412686029810a93070f1c152497990fa29624b0c66b078a5fe4a29889e926f59c42358597082524b602294ae86f30a3c16582c704921e3c9748da306f102de0ce8341026a02dc4f243098c4e0c2247fd20f055d232e309860d1ffd1efe3df84ac84c300b413083ea8ccf199cb2d8a4c917313048e0489da82209f243ac6371f151c8e37e872290231eacae9426984d22042400c16f1c251e7e04796fe8c0b28cc2438b748bfb2f5c517451b811e027a278c7a902fe17f220fc01705be57b486b812512c10aee34e82ba880b05fc28d845b2be90f5e20283d727e637ba1ebc3d7080b187420243d787ae101620f8eee87af46241358edf1de6220400482f10b7e3b7203bc3d71dde483c1eb8eef2dae33e4779861700ee2b9c3ae87630dd101de725808f1bde3ba407590f71dae18dcb54825d04ee310403b43d79de65b5c43a8def04de44cc40c87c90bb61ad43268ed725ae3b9440e88e719f2079487d82fd0e8e3b7c3ae8c7d126e465c202826d257252fa024c0490c8a188417e86ff1dbd0ace0418dee8093187c7788ef3083e0acc776874b09e217b42f383d708b6113c2218e4b1dd23b9c02192a7013a45a48b7948b0a1a131422f8ee5004a0124a16889c883f097413782631bde5bf476b43d79de6187c778864505663bb43a587f518790ace30f8ef10bd20acc1f7813f254e00347758e4b12f2135cab98ee70a7a205c223841e85673bcc30f8ef10bd2179432285011dd60acc77486d70d722dfc61d87210696178c77281e511fe40d417142b39de61404775861f1de207941eb8ee50566178c28b8c3487af181477985011dd61b84573875d03ca0f5c30f8ef10bd2375c77386610f3e3b5c31388cb11aa19323cfc7f71c9e526ca5f847102c20d7c400455f8636053422d84530f3e0c142af88b92ea6425a45ccdd72ea642a23cfd0ab1bae42622afcf371bae3c9a2a9c9790a020fcc005800d11710c6e769831b060a396a18dc0671d86113cba98eca80cf33a40a68dd7292a396c0228ed305e20bf41818e871d2a3a8411c812105660f242a985070a0a157c2fb85e927e60c6c8b385ff125a07f40ff80668637048411c97d70862004c0a281c513060c6c3cf455f82420f2486d95532932157cbeb8145038a2c522a9ced305e23a1c21cc121008a052a0a6cfe1087e111c04b8eaf13425254ba98e5a812f)) (q (ReplayFast.packedGroup 6 0x358c1e3801701ca333c694898308ce351c35b809f05fa34ea35bc66b2ff2353400b80e52dae187c6eb95fb196e54846a2875f0ec61d64aba8d5d21e21bf490e800b001e227c369903c88cf16f42338441088a350c6ab8077a8e60c1403b466f9ac60a8c1818d3e8b9b104ca5d85cd0e25174601986112919106621f841884ab490c23a825486eb2b241a28c0c85f3166c4eb42e780a65b04503424d80a6005ca5e809f04fa0a8c05e80c5018625043e5824d078e174431b817d0c36288492189bd04b6504c63e801505ce4c7c46e866f0f720dd458842e792820f1c17c82e70f363a92126c0170c6e05f404f861b1062438c126870b0c065ebc012878920ca26d43dc82028cdf3e742f5d73712f914863a8924d2381138e16f943905c111ee3c7855110550fee2f5844708b2138483943c5a88a0aa215ec7bd0da906d604f82ae83671e5c705418b83162eda0c8c1612381062e0da818b01060fec0d98191078a488423d8c4f01ae020cb0682bd068a0f1c867856506a61cdcb9a447b8d624884240847b1e86205439b89c2832306d40c5808307f606cc0c8848122f61a5a0c8c0d72c1a021c0c88413057a3ba40b78e1a857b2b7c53e93431599064606b889f015658340c88abf0f562c9424b82258aca1bda0dac0d70316020cb0681b3002e08948bd83c515d2120405582bd15c22d1464b81b518e90af61db8e9b09c62b8c56686830579138e1db8e9b164a138c2908c890b1a31a2290c69b166a49e2271c7ab092d08960d9822507f50f3656f81351685089600b8c51044a2afc62787ad080e216c46283cd18a5102e34d989a87f7062c0d9801716b22e5454580d70f56020cb068af309c62e4c5748b8501560fec5cb858d092d0fee041917b01ae583457481970156102c5798017172a1eac54583fb1dc20d04afa839902fe2d92271cb8501ae020cb06840b15e62a2c10e8017172a1eac247858326b2232442e938888170e2c5794225844a087456f43cdaa1a30ca199c9952a310af653e8cbd15b1092e1a083331545062e5db81b3076e007c125837d0316075e1be8379191d062e06b822707be03140c581d684972edc15e824b07be138c4d5424b976e0af412580d703660edc00f83cd00a620dc290840b078e553c165440b80a6035c337840b074919be0298087002e3b8483b90cd181d148602980d730261c144d9933d263a1882205d54f24f90f365db82bd01ae06cc1db801f08ea196413b89b30bee0f34460840b074a288493e440b81ae251437843cd81ae19644d9870504ee09248e093c9010e102c17b42bd976e06cc1db82bd079a0d2c25c42bd80a60af21e6c0d72fde25ec16341b398061eecb8a81b318061eec116907f079a2e840d98aff03662afc09a82131806536c1c98bc9174e1adc5de41b3980608b455f801701ae4eac3dd973720fe148404183cd0662041c1be92b929b64604151829d09ca4884a94866f047e233c03081b313022c1c09a8b4716662c3434182d31f3120163d193a4836702ac209972f2e52159459281b3100a210c5ea93ad18952bae327803d0082041a00ec3850039289606b87f701b65fbca78828f144a5a6215dc2bb231a20424e8c61324aa08f2186c30d1e7a3bca4b3c9d109050686bf382f10341078e83481e28ba7174c4b344b98ba612e2391c5d30e4502662e98098883f174c20f4ae58ba6562a327c5d30c9d11d62e9847480af174c02b4a0d8ba628323b5c5d30ed50a662e982988d43174c350436b8ba60daa008c5d3002119262e986488c73174c31c44cb8ba6132a244c5d309112b762e98dd495a7174c6c2436d8ba60db2560c5d3173113962e984e49557174c57649bd8ba626f22e2c5d30b89075e2e981d69543174c6f341bb8ba606ea546c5d31c712a062e98f62832b174c0ca4a538ba6432a526c5d319fd254e2e98952948b174c82349fb8ba627ea515c5d31d1d28962e990169437174c64246658ba619920a3c5d3028d07062e981c0932b174c4ca4a178ba62b924d3c5d3134d26662e98998856f174c15b4a158ba636324bfc5d312fd28462e98d8e8ec3174c3b04a078ba62b024efc5d313bd1c4e2e9871293e7174c4f9493f8ba624fa3f9c5d30fe5105e2e984168f2f174c3cb47918ba61e423c4c5d30f111e062e987808edf174c3b747558ba61d523a4c5d30e911cbe2e9872e8dfb174c37e46e98ba61ba2502c5d31c8d1b7e2e986de8d77174c35d462f8ba618ba145c5d30515170e2e985c28b4b174c2d2459f8ba6167a29cc5d30a71083e2e9820e9353174c4d449fda6d612f4b6a49af80de2aba27dc4fb135d27e67728eef25ae37ba3eec5d30fba0a6a079c2210d36033c0798e2c8d2f1a5c0e341978ba6065a271c0d709c50fd61fa972e93af26ec209498b87465c320e5c00b039525ee00b86b11bca2914029827e92c3593c157437981ae262c1bc493b81ae262c998824712760a44bf790d9148923e6b2182a4915f196425941cb8036072a33fc67f1421224e906808f227d217e198871e8db71a9c3cf974a8b2f1ac40e345698e124daa24cc1ad12f5103e65d841285eb0e4c50142438982126429541f98d4a4f820d6c0170d221a343db808f000e28620d3c5d31c4a02b41828f631bdd05c60d381711c3606b400b8a5d186607e424387bd187e1a9436c41ad82e2386c62881ad0216) (q (ReplayFast.packedGroup 6 0x194c32b87b70e021cec38585c30cb619d41b68e850e5e446c6938e4f07b516f62098e0680ab015423f4519819e14622ddce9d074916e629c873b143513ee27d8c7e8b6f00b46fb42d79d3a1d5200dc01b05ae0a6a250ce03094116469508fcd005a27422c7c3250c7e096400a8754803f0ac400f86aa875b1c242e1402f805e0eb20f8c02f03e113fe01787d489f300e401a8ee2889313e47f684491ff513e627c8fc5089e3f2227cc44b1d65119e7718ee7087e3bc222bc7af108911565069350887b079418c8ae6886f24d438043a3926a0ada03ec3a3065201f4bf94171a0d205c2210d04905e2402220dc34d0505106659e8c651656162c62743f792a616ba1f4c1bd0ed50f9e0318015008206dc0e18a4487c700b42f043c988d2016c2e6413f827a2c8203bc60721e900de30583e6805f04fc1e4802f0e1a3332017c13f00ee0f24677802f1ac600dc67286e107c6136c283976d19ce225c3a588f50c12509c67543e3ae2600ba1e4c02f00865d74017804307de00bc1f1850107d20f246a680771ac60fdc3868d151a32341c22b8dd71a150fa61e4802f241e358c1828d1687c70f246b188d91142225cbb6978c87930f240178d632e26136c45143c9805e0f243e286511a9a00bc4a3920f00ee358c2dd8cc51b9637249ff8da71bae5d4cb898db11b8e136c22b43c9805e35344a3920f102e00dc66291331b9100de328802f9ac600dc23383c907c600dc03b8d63086e00bc2e9841b083216f42108db7087a0fa2210c0771ac649740e783031b11106601b8437079200bc2e983e3083601dc6b18dd1083236cc92e81cf0606361a1f4cd630c2a0fa443388b710c221b403b85b90b6e16f42c78db70e9a10846c4829d1a61106e01b8437079200bc6b1841b00ee358c68a85bd1a3110de6b180771b4200dc6ce84571b2204fc66b83e3086e49740e78d7a886f5ddc6b143c987c6001c01b813f00ee358c1e48cd71b42367465f874b08aa115c6c889b7086e5dda22bc4432eb510de2dc85b7033a06dc0e185910c5e22cc4368897086e5db407b8d9888ab0f2401b866a87c700dc6b184ff08ae186422a84f907c5115630b8d4c87c704fc03b8cef195a115402983e319d518666a6813f19ce040466444ff89fe353409f80690c32335c681810301f60104b0685a48cd722946b145bd8c2a16f230ccd6309e6358c2dd85b72ee2545230bc101196d174e6b18615027e01dc6778ce70b7b115446b976889ff04c401b85b709fa144c5448c4e88af353409f8cd7020232fa21bc09d013619aa01bc437006e1c3468182dd1a9900de22b84371a9a0b7435b802f006e32ba052c469101e029420985cf0f2d115e6a685d3086f04fc1e48cd6883713fc2dd85b72ebe545220cc41910f255da1e4cd630072115a09fc13f1ac601dc6d683c91b7a106c64884ef0cde22dc470830321c20bc43948d2d107635ba1e4c13f1ac601dc6d68437015618646c1841b19220c1468782f10a060f2221bc41b1922154c6c185bd1bd6220c3f38447083632440188305282a1c4c687441b8836365421b8dbd0c2e141c1828d0e8c2f10dc6de83050606343ca9b8728886f116ca6f441b80661d8a09fcd630de204fc01984591212354430b813f1ac61bc4307845908361c343ac84371a16140c61947598066183c22c83e910ce22dc3378861105e0c0c1788d871ae6458c41d8351280634ba21bc5b90a9630da09fc13f1a861d6430b86f11ac610dc328870d1a2a19bc45b88e1060643841788ee119ee20ec67e470d860a358a21bd7530aa610da09fcd430eb2185c3788d63027e36c4bb6889b116a19bc6d99753086f0c14685413f9a86185c3788d630b7616dc6eb87cf086e04fc3868d9f18f6116c3af8da90a1a509c439475f8b7616dc2ce859b10551c366eb870d106104fe2dd921d263a04fc6e4875f19891c369c987850e1920c603b88d10de202ac4188c1690e70fdc6e748318b76126c4ae44378b7a16e42dd85b7106223cc64c8c8b0936127464d8a6d0d0602c464e8437169120c66eb8d9e8f9f21cc3e788b72eda19bc6e383052ea63442415cca116961a0c0588c9f002e29ba3acc6170de216f46f5887f114e2362389c19d0e21185e6b184db0e26185c27988952e26367230bc4db0de2358c30b84f30eb25d4c4158d91290a17dc5d59506905716f4307977a8eb3136c27984f70b7a340c90e8553263a4f3c6859789138a44ca30bc75909e6185a3b1c45912111d6626d975309ee1d623afd3ff1b4d1d6609f8d108e2713bc6b143f78b7616dc48a83f68de301dc6af46c78a0a47e235bc4571ac519be22d976888af13cc22b466b9a5610846c843e38b7616dc29b92af07c518666708d950c2a13cc20d44578b7616dc22b441b8882106c43c94648c2f13846cc446789e6229222bd7712a1101de233866f00ee358a1e4d7e51add01de0038ccf079201dc6ab84570de101de03b8d43000e333c1e484411a8e185c40f886909e6520a30bc66b0c2e35341819513060a34fc12e82fd05e233ec3b18d3b1a6e5f4430c89d88793353435b8d5700ee0c1467d83031a7e0bf41788d3b1a6e1bfc04f812107921a3436386cf12cd1ade35b86f19a86187c1f8830519f51ade6a685b90b6e3bdc27c886110ce4f9444b88b705fa0bc4bb6858f1a7634dc6a887470dd220cc4ec44678cde) (ReplayFast.packedGroup 6 0x1874440800f00160fb42d687af051615e47a98735086116b6120861d07da07e4a9887be8af3285475c9679123a3cd42534241848215e43744241848218741f886811dbd15e630e8881001e15e490386cd0016483c3d78717051625fc2e1876f0e721cdc31a8f4b1376516a2bcc61d07da1b34440800f0be217dc3828c7d0e6624fc0fc87bf278e274c4d14241860a0902180c4ad094e4f1c3dc92210e1618a2120c61d0d9a220400783011f7e09042f8870518fa170c1cf81f90f7e09b49e342418c3a0c047df8881001e00341f8920715ce0794120897f0dd1118e04182751cc239c4a088e7b1cfe0c14725864d11aa19443e284631ced1576229831a894b14e41b18748893f607c5cf8587172510b6216849f0af215dc61e442d986e10b46304499a79650fc6c0855c884f55cc96a895685d30bf4174440fac0e057e0af8bc687b70a8ca9042c9a0de14da148c61b0505032602180c9297a59820ddc7371029053e32d894280331a9c00b80070f6e126404786572e96017c00c84b30ba619ca00cc4990ca6196c353828b029e00641a482c90cea06ea0a7c499002e001c353871711622854047974b00be474424c86a70516053c047974b002e4f0c0dd86752442109a0ddc4990ca6195c00b80070d4e0a2c39d8bf7011e5d2c3db8195081d053e35387b70932005c00386b70516194c32d814f059219d4742872f142a195c39d8083037600648c085ad010e0c340b841bb89321adc32d834f029f1adc24c86530cae005c00386a705161cec38b88b1142a2fdc047974b0cb61edc252829107b6053c73182bf14a61bc404381bb2456275a378c65b002e48748f386d4894b126404784a52e951b5604181708d6f19cc355c70b130919ce24c86570ca6196c35382c930d20a4c4df466f802e001c6d2466b95264e84548463f8a56149c0b28e0a8c63033407a922525c118661c78a0e8c2f395c78c84591e711856280931c8b9b0974b7e89d88397072cc0645c18df23bca18bc77f062d16e643a801505c916a63518df28a9f04e409e8a7a8a3f023c47f44a580be0aa2245c3310f6e484432d987d0679076e11392f302fa35c40ef814303b501d661e8c3700ea2c82238cfcd21fe3f0a237c3c7248511b60908dfc882f105c07d80532c1a105c4b7801708e2263c31896a906da104c237846d082e4ddc0fc879500a6030c05e939911d21bbc276830508cd11c61fb846d86da104c3588417002e11b4aa080fb020607e4318879500a6031406180bd12de24944458011039a083451c80150a9e080a236c7950f0e217a20bc0532a6607e41b68631002e288400896a9082611ac237972f10aa1bba1d1c087044e2baa0fcc053002e07e21b6c053002e07e4117849d0f0e005c1b680c507461fdc1fb8cd5144a17521fbc053002209f21e2c017049a5aa21d1ca2106da03ec24e80c5045e014c00b8011131e083466a836905620e8c2cf913c874708bc1d1818b0cca307a1d1c4db134e479a1b6c22f093a1e1c3ca8053002e5b0466a80110e3d0da6b978191aa6605940c841f9adce004451041e388d6104a04cc85509163a7a02fc099002e104c02f809b80ae4f04a12405f835a017c438809908265ec432d801701360a0423895e68137017c0d693e08133017c0d681f880bf1edc02f81ad1b75017e02f81ad0f6e005c00386530cae483c364809b03c60a2c38b8fb90e7629341b4841315b626ec23f92cd03ee0814153972f01322aac1f483c528e90da60d6920f03c6343400b86c90e2e026c26d85c7278651d4b278aab151a145427c9775100d078e04d86c90cae06b43db8017000e12cc0f18413084e02141e79423022e499c15b83a305263ee4b2441e3802e001c32b86530f6e12cc2fb86c900be105c2e0409b8d92195c32981ad0f6e005c00383f7010a078c08b828b0e2e28547dc873b013611b41b6836888db27d42d8936286db0a748dc834e813706b43db834906d2026c0a7436988da0a9a0a7d2cd06da053a0f1c01707ee0214364920f00be1edc23892671d1253f41b481e288e31e649e0942283c71b243298017000e195c3db870b0e024d1438f873b14a60c648f381e288db0e941e2922a87ef1b2432b865300be1edc00b800708262b6c23683f70b721c1420b931488db017c364841312862b6c32b86530f6e005c00381170e2e16e423f82051839105e1fb89990ce611b48f2870b059634ca1fbc47f217e40fa1f4c5090e5e0c3a1f3c70b1a65017e00b805f2c9e0fa400b805f0ca6001c0e181b707ce105c238859f018d0fa63db801700be1c6c00387070bc20f9ca11405f835a17d402f801707d24f0c24d963c87d306b42fa805f0f6e005c00387bf082612949f084710cae483c30a83e9142a0a2c289850f0e765cc41fb43e98f6e045c4c280650f1a0ada02fc05f002a06b41f496f327c10fa60d685f5002e51d400a89f50f6e5bcc2f084090daa26140b0834f07d20f6c153405fa54e06b43db8017000e017c2e6865b0ca6195c3648e0b118e178429c851f151a170c39d87810b52209c0f145cd8f6e017cb798063835a1b5202fc0170f6e06b4031805f00b60194a1189f512a6002408b922b0f6e005c3df93e1069e1c3c64a85cc8c2b00ecb8b45e18f1a1c2431c45d39d5a1c022e6c70b002e001c45886530cb655746938409002a2a321edc017000e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b94836852b08f210242f280df2826141c1bcce9f0ddd037e20485e520da037a1acc0530e41038607092d106b2076a163c29f058e267cbd1435988662884968847c81c3038403f42c7853e009c06c8087044e193a14fcef5217250449f9803500910906174842083af042414f81d704810a7e163837d0212005c4608991053d0b1e00b8a7b15de020c1638841118232ac4998687018626447d88b211f7a20042258ee105320462163c109069e2bbc06b835913b20b1cbf7829d082e0a221acc109002e0c7c21e808706b20a7432492212d8a04621accb13002e2cb43d58a7b15de101c42d88c501065a441448ae909022cac04093590ad221dc590433b8ea6106214fc2a7051e323a120c0d716260cc400b8b2d2d2258ac42b884312e2090414f829d018602f406d82cb2a521e5411f8247160a4eb49cc8b26853f0a7c13b827508e90a7e589824101ae0cc400b8b2d2d2258ac4298847267e0b1c142828f053e2c2c9398b29002201ec1d297ef0f0e23447a98b212b66104c1f78ec4848309041bc8b0b002e2cb4b48962b10a6211c460899116420a9c142927316520cec59786830e5a1d3c178835886772cb4b48962b10b623144b58737165632a49ac85651175090653d83310676090458240a1a9a6286c0508987041d0d6e207893885cf15949e0422d8b3e1b0c86c8106840b1e9c3bb987882672dfc5438b8115de2d8caac8213070d043e5b58b72821308b40848133069a120400b810f01b25a92099c109090208b412e810f01b2176434b41098ef20b9c1168017040a04cc9d58083069261b43dd8393083e042408c86fb132225bc1ad86831871042608483490f7608b4c368393083e07921c3c7a30d0627c2099c3870ef20b9ca6d822d069261b43dd8393083e2fcc6328b2f17ba0424099441f883e035c2724205a9b6005c63383870ef2005c1a4986d07262fc45968c3b2c062f6a084d3ab30da0d243bc822d002e084429286a908ee042410280d72f2a27cc4ef936313b23cac56e89e889bf1e241d0438785ce536c00b8ac715922aec56291b926c24d541be8a7b070e2aa43969665120e211c26e8349153d0b9e2e394db06924604c36839305ce2b245548a7b04f2200a173d3ab01064604c3683930b8e536c116801705ce319c5978bf30f5204d40bf86fb187a02ac24790fc85cf087c8c0986d07260df42e394db002e0b9c5968b0b0e5a2c8465488252c3d0b9ec36839306fa005c1738bf122ee2faa173c5850b8e005cb2c82e7100513760bf9348899b05bc77844bfaf2a133221cc4130231076e05c847c80ab016c02a41199fde429c035c4df2eaa01ac08c8feb1fde3fb426f84dd097e183421c85050a0e3f9c7f486e1296e23f447b88210f9255cc3e38e751fa213bc70d805b125a44e40ed803e89df04647f58fef097e3fb426f84390a0e3fa42828fe70dc252dcac088fc887310e426fc11909ba12fc9848fc489bb09740419102897f5fc425f8fe709c23fba25fc4bf1c36136cc0044bf82323fac1378fef09de13847f48fe70aa63f74a3981191fd61834b5787111cea10ec0ce87e2823318a47f3811909be13742e98fc482331784219851b1f8a386c03584bf02323d5413b831908da1974362853e80cb01942df451b8a36174ea108fe88a373fbc2e984331fde18a47f394271f8a386ca8a886711ce1b8428d94b71fd918a632686291fde18d47f48fed0e9613bc7e284492906219446f830305e22d447db8f9110763de2326c61b011e1784363809e8c6b141485d46298a0654dc25f45e19fde174e17e8fa4806f52e401b459391f638aa2bcc4db09fa478c413451f83be377c59044e99c924c9c01b44578d7a46f486f43f38a9e2efa1d6c08715663b7a191ca2113790b9e5e98bdb091e2f6213cc313157507f61788f98828f436407c8146825b003487880151d1209740968edf060a4c2481d412d802a3a2432c84db1dbe00341f984e9025a06820b4c01924cd01861d6827900c21a1c10281f503fa18dc1738323028e453c17182df158205a4376828f244256d2218cf9f0b263e9a1d6c63700c2096419182e78d0e04ea00fc01f05950b5e0dc81c5041d0906480893a83f30b9c0fc86d10d92196c1d682410c3a2204006800b07e2483c00c851f05520d9c38082d7067a0682173c1f90da20eb41e784130d92090430e88810012483c8ba81f72f8e196c4c280190bc2499c1c982a9050e11fa0fcc45708621ee430e83ad1102003c9f9920f096617dc0fc85790ba608bca908e6505cd174e30e8881001e0eb421887b90caa12cc2fb81f90af2002425398690e3e0c0438085e123ca42fc12d41f98c3a220400781f9173515e61d6889c88af0eb430e84311102003c7958d5a88630eb430e8881001e002c2568413082e115c7548f2b0a7e3ad495f8579086116b63d78f528af30fb49f993931291115e256841301b2105c1d682410c3a0fb4440800f00124fcc907865527565834a999521055215e43698457102a3ae49fd95c10ace180a2bcc4ad055223049f9953308260364b0693ab07da220400780090a025e3cc3484091d6a479433b87050dea24fc2dd43ad875a090430e83ed1102002c1f8920f055e0aa42bc828b03f21b243df96e727860d3423945798f1e0d9c00c844d188d0eb630e8881001e00242bc86352de60eb49fd45798482) (ReplayFast.packedGroup 6 0x14ac1d989fe8223077c4fe851f15e232047b640ff80a2044c256841301fe1e1c75a81112bf503fe02881f901fd044e02881f90d9e03feb9f86ee81f33c6c0ef8b2080a325e4072811900a2208c7d985d904d901465c3887d0232187c7d9854307da5d04b2b95fb00a1025e3418804807702f404180970662014c729803b00f2009407f80f90ea2025c19885ea812f020c01d8097013a26dc07c8079020203fc1ac811f028e1fcc089414793d61aec8e085fb0bda506c4408449139d047e07f8239028d044e04b89b7013a020c1ac8275301a04044f58053002e09740b4811911963c040898edb1efe3dcc7bd80352ad61ae420888170ffa047c7bb411382263b5c1778f488227232c31381a72ad60bbc40b8f931f32044c7cd41a79de2192c77180492229047e44b811e82d30a7472e411fa7f251fc28a853d1a4a506204cc2a311f1025ea128083007601e4080809707a60c4404c83ef222a17b445c40998202020c029809904ba3f2c7f581b91fc1025e04c80530202587408f80970cf606bc7d540979fd6025cb538c30812f025c8528435211d047e080961d00a6005c01d83ef1fd6071c3be81a90a022d8204cd4250132020c12e811f02d2069c0d78f9f037310d495041af8202005c041825d13223f3443d92a0834f040408c4169823e020c0b482751f4505a604180170c8a09fc4c88fe2823f040400b809902321ae4aff8c3a8133047c3228098823f047c080961d020212fc08c411fa846556a04cd1150bca546c01f81011705023e30584e8811b34f471e408b9436247a03fc4ab011d01d68018fcf1cfe1f34316403da6123f22013c027008a00f40d6809e807b009c01e80450082003c0058009055e0aa41be807f00ea0a3c149808d0c4234146b487a10f76032c0ce81a503a60f7c398824519961b546018abf06960e9c1df93470116216a046c07500320104154828f00fe009c1578009011a032c6b3834904220f0c744933f094e4ed4047d0c70231023602082af008a003c0058009034a074c1228ccb186501d60138009011a1c6402082af0552002c1b386fd039a0cac4f4829b05161c5c047800d03b601fc01e8045001e021c05680750a061bd47429031069e15ec04c91a680eb0cc40228041048a14242578075187a2c8461c858530b901d6bc086c9192611ac927807517fd0236047807f00820aa41428027055e0024046839306920d34108825313b2131a047c02700820abc1988045001e002c00481a50372074c17f408d801600340208027055e076c154836700fe0df42b383a506ca003c0228621257e341401e8041010e02340478503097a091425b408f8a4e446c1b9834e811b021c01e80450082002c098808d0aca140c047835d010207ec960885b101206bc5618c5d0a663152047c4db0ac60de4a0e842f08be1bbc66c802908b20b3a046c04500821aca03fc041055200240058045007a009c03f82930f5e003c6b4808f10aa0232047c00b2b3a06ec145408d801e01143d7804105520024005803d004e0abc03f82931ad2191400c839930b201f41428331011a1a6435882c318762c845ff889f0a862e22046c28b0e4e30ec5908bff26fa2faa03fc2af07321ebc3a382a912ea0d9ca1f96110cbe0cac42a848913b216440d34027827600f403f827d0082009c006800b1d3a0b7c82e8247023d01fe01e807f011a14ba03fc041008a009c046954f20c60cd403f833e811b0104013803d001a0024035820d20ba04ea035c169022d009e013806b011e5aa438393c700d600f4013808f107a186c29f895f16fe5aac322800f001600245be81c5011a2bbc0d289c8838b1254427408d8cf61af447888c5257a492c5c08583022101ae013803d04fa18dc30d800f064600f44ed80270c36010463e93d1054a01ac86d813a80d700f430d89db2cae504c9e88c7d008a0104004870b278e01ac08595330df63ae420997af03ee07149fd845f29320e8c997967706a23204733875680d700f430d89db04fa1f2c9e8800906023ecc03540278016009c0208045007a02342978283007a01045b9836300d6042c3028a332052124cb9c8b7e86c70114020836305fa2fa21b1c045007a009c005983f1bda117c55382fd047a205c3e28e25200237a47ed408d8a5e38447cf8fab294e4a8440b8db9134a1f14c1f8ded25463e82045c4eb19b202b4014810d02da023404581f085ff0aa41428245072e0e741be82ff06ce50fc2fb85610af230445fa8acd18e2087442483b8865719c433a828a859b155c17884ec858f20ec284413b85d204ea14fc2cd063e083a0edd05d023f17dc75d411d958e038629a8c6281bf1e344e68a81065501fe3dd8f0b309a1c041b18a8080b71ee445740138026267c009829f004e016c0a28a0d00fd016e02d82ae8027004c1ac405b80b6267c013805b0026037c968800701ba001c39086cd095a186c3dc8a21141212ca02dc0df053e005c06c8105078e1fcc2cf807d054a31f41cb82e501c1004e06f829f004e004c0a283d1023e0474508935080270a7c1d781db00260774152801708a9004e2198837046e0f1c33693510026016c041829b03ba1a443db86a5082a16d20edc29f0f26009c15783fd01c300c401440df804e038402980d901be016c0ed40df804e0a7c16380e101b25e54029801703b66094a67950f2b86)) (q (ReplayFast.packedGroup 6 0xe6426c42078d9a1b2400b80070f62196c21b8019142a250c882811684070c748b4820283ef47ac9e340e781ce06aa0eeca0b03ed050e8c0814304c630ca0a1c3cf010e5d34628814303ba29aa0a1c34d010e5d3455f8c5102862e5c0eec00f1de21a0c619414380de0aca099c223055903b604389811dbd036e06680ec804705fc1a082170716055c1698315077a1dc43b980230669027e3b8877b0d81014600b80070e49003e028868d001e196c337405180a209b41a6800e80a3003c0ee8010801f003c06d814300a223bc188405181b61ee400780850286001c37f809f2bf6081c9e18f890742515426f965707e24f4402888810cd224843848009001a09b431c823126c64ed4a0084830dca07fc4d68d530265081e4148143840e036e0d6800f095a046434b800f1f661204352879e801f1bfc00b809f1102003c1fe899101b60a2400b841303f202e475a8ad52bf5036e1ed86ff002e027c440800f001249941fe8109078e0cc406d8ea92a3a3774a6783790902050c4ec867c87b71bfc00b809f1102003c00483fd1322020ca008add017211bc56a94552826095c1ed84092a665e3a1edcd9f1d6a0f6c47443fd845e5ca4084801715ba18aa1edc6970b790c6e28984fd03150a9681480172dc1086610c88ad14610a862e4895a84f70e7c3f741f7891a46520d2c1ff1025026e4be8f9c813306942fc405586360154029809a80ab01540298433055e0e1c573405587b609ec510831b07b609ec30d8053000e015434787b309650156150831b07b609ec04c861b2822014ca2a9413278e609402a81f708fe129c4258543023101569e398251ea21ee4b949701094e015423f8007133e4d4426585b113f62752150c31b07b609ec04c861b00a6490411589dd2cae31f49e8899f0cd20a943dc97290e02074c17181a08133026418d80530456015cb9440998542014ca11809887b7504404f83da8637014c7d9831b02310f6e795863313b9069636584708083332cad6800707b605c40208911034a05121edc4fd0a2605c21e9c7b71e750ece11381ff0765050e11380c52696020ca90960d03b2050c8f643b381a603540d281d8839f073c96043af8f6e208c889869702310c0632d951d06010e5600b80070e2e22c21c3c99f26a228342a04379802e31f4a2a861f2bf62204373958286e7005c55b813516390d8e30d86d2868f0b5c1e843178e5a414a0e6c58d2ac506de1c881b68343068417e81cc84c70f3c1a48231273a020c4c0833123720e4c1be87c12e9a44342408263157e05bc09a8b470d0620a47114263827a04e453b8a75150629c41a382d30d061e8c4868907121e210c42388ed277a1af435f826303d20c5a04bc2150162025a112cb37176d080e66384b120be10d482b41ed83a201f40e881ed05ce127a0f6c1ed170216045be41eda786074657781d10b1a2e020e8c56504062bbc2c481d115ea2e4c1b98b6f07162a3c5b78225146e02c44dc8379173a07b4942924903d6216c404836286f31a4c2d6437383a2159457a8737073e22ea1b1c1350355089639b89930b5a1a5434788bb257e0a8c04195212b9a1e420e8c22515de16245bb8aef0aca15dc5bd80070e6e16b445d836303a2130c383933c8407160c57741d18b4e25fa0e7d35b24b5070e3eb9293057106de3d2883526e1052e2098ae50b6505062c6956d071e4c3a06ec9191029031e6f08378817f031405f805f03a24f0425640bf839e05f40e881b703860104a7b814b25e6080c05f80c5018e0d3c6908373070e083a063c1cf038607440a592f302fa06dc06e862f018d03760a58141017f02fc32d811929ee1a2205fc203023201040e781c303a2052c97994f702fa06dc1a780bf21c6083c06e8696828305041404387817e438a101c1cf23b5052e02093f70296601ca7b8202870b06b402f86d6811b390404643799bc6320c7214373800e037403f436b854e073c15443659f6604621b1c5a12e82142428681f92eaa1fd20f7c34503dd0c0e18190d0866b0e1426e43258e8224a2191c7850b1d0c6e02984ac86231a4c41443018cb6272a079c48501e50bfe383872285d70424b9b42cf807216da161c7ab080d008601084c085331ed41ca427f89aa14e20f7c21d03dd0956174900684730d043e942118d2a26f20f3c7b91339077e020829883b7120c19284a4839b3bcc7cd82eb0341071e17481e6838b3b4418d8bce83774884691933e83731a0c2c381af9f0a5ada0d4c1811d99069e2c0961e83471e94b39416987a2009c3ff41478f820424a97411f8e120522089c6590c410446256811881ff1c840fc941121e2509c90e800901fe5e04ba085d9271a1ee4bca97010a02165459081f72f2e1c7c51093fb08fa04442c98ab115ae28a45688acf0a322b2a088c1f900a2249c2a140ff8e42483ca1381f901fe1edc16a89a11f6503fe08d86ee80a301440fc8721034603fc30f87b91102003c02881f92dae06b43878a1904da02e42f7866d08ea09544ec8b7281ff01440fc86ef2e7e014420980ff0dde0ffc30f888100125bcc6eb8113095a036400783f107da44540fc96d709021c843dd833106d611bca8e811107b654644ec895515e104460288113095a187c440800901fe5bcc0fc878508de5b5c1f8872106d6547419887bb0f5e1e0c3778dd707da445424081112802) (q (ReplayFast.packedGroup 6 0x8bc1988147093a005c051818b18663144057cabf187e300c10e8f29015e216c629888d1072585462640a3845e00c400980a301a6041a051c00f008200c40a3849d0902005c04d86451e5607e4217809d1d560fec842409d802e2aec5b98bb317fe30ec34e989a8137051c315405b861a30ca020c031045e004cb604031813600c40a38017013a263c05e80c300822e444ef40418026005c018809d131e1274117809b001e0db438c828b0e2e02f4061805b06d207e406285d5041a3cac2aa8041054e19243b08f4103c901061b880a30e8a5fbc020894480b7263c79581b31af21fdc4b6863f032a311c095805a813b005c00981d71876027406280ab028e04dcb3c857317fa16544854137802e004c11b81d7158e03145968197026e31420ebc09b013a03144ec823f001e0cc40a3849d03ae2aec5578abd14f65a4440880af10a62b248c59679243e4a9c0cb8abf152e08b42a7846683af02744ec823f0136051c24e824916462c4c16188532316487c0eb8afc849325bc04d82492cf2004c0078147053e2ffc6068683099a388a158c683035d0a7e3d582492cf202ac489842d092d092604e89d9047e004c11b809b0662051c24e8197026e062c61f8c0301a20aea04ec013046e026c1988031028e1274240801716fe2a1c04e810f00fa59e4577819716ee04de09b89f8846f12740a380ab00621fdc4ec80c5002e2dfc5b48aef150e2dcc3d581ed092d02765b48a8716ea0874c4f409b8062051c24e8481013619ec062809d0e7a005c5bf8b6915de2dd434d833f2d8d027604d8031045e005c56e9728813700c40a3833f0062031404d864512de3b7c39e9558813700c40a3809d01363eac7ff814d1985026e04e849d03f208dc04d803106da1ee40a38e650679026e0a3849d0026120400b80e51f5a3e8c7cf8611087e026c55d8c3117fe102c61d42379ea235e204ec7b90062051c24e801726ee027471d842f0e023cac19e8faa845b12749bb8f12813738447cf8c6b1f5900c600980110061016e05182a68063004c141829f049a18dc24e836d00261184ae880c501f608bc0a3805b00620a9c12485e7046e08b404d4249818602f4a2382b10cfe092433282d3031500c631b80c5045e0e9414e88390dee1d6c8c98679006224fa02dc0fb045e0a7c1268637093a0db400980c3017a49fc492819923260c94ae8805a853f004c13e42378f7225a2116c63d0a4100ee062803a820b121c9854101871a2a4a029c6a70579004e0298101002601ec39040fd826a2c6a03dc00f0551004e1e38237010601e408080fd020a014c072872106962304569807b053e104c22f801305aa08b40538f8f00525cf40fe900285ab040404180530e42230407e810506962b4c0f2429f820a5ca4ba981e480f7040404180530e42230407e810506962b4c0f28083078e08dc03c810101fa041411680a710aa020c03d80fd020a0a7c26d864f2d610a7e1e382370106097408080fd020a0394619866521b202249f2829e85a708dc012822d0d76479a156c3a501372c4404d429f9f9a109473740f9923e03e214cca4d1cb10a2601393f6848f003c1414235827217020b8d86b021210cc1a4834d048e08d4144914f23ce143c0b84289848e3c12131c00f055d093e05f913c848f61acc36800f0f7647fc4b04235b0d6003c3dd91ab23020324157420395922b0c1028aae83bf04e4af2419b83da376206fcef11dda31fc77140db904e30ca06bd563142502ce01385a480ff000c059406b801e0a9a033c21b01b50186020803104ee499c32e832907a20792020c06700c2093c01882770336187430d92210552195c035841300820a2c2cb811880d7186c018806104ee066c03382a9049e197430e804105165cd4a98953703c901063c7875b12ca53f402040678062018419082b103360b043b0803104ee197430e861b0652250c033831b00d5019e0438027028a6024033406b84ee13f42899069015901860cd803104ee0e7c1a74031855a17a40188263048e0b8409d405d80ba0d1a018c06b00c2077c0cd82ad0c3a186c2f4807f0d9200c43b08323027500c635a8747226e190c39b8e6b1f5a3e7c2bc80310bb901ae030832906ee005ca11806a80ff4aec49385b924cd01860ef819b0c361ebc131807f053a01843ad8a210e02406a030d2210f5e0184a6897352486406c0fb84ab218e037c16a407f8f5e186c03f91eb0e3d01fe101819b04c60ac43d781df0c3a17a43ad823500fe0a2420b80d705f21d84380818b07461c240968976846b233c31d870080ff080c13184ad270201fa101c19b04c6077c30e861b0bd223444a18f5115d207dc2d084d12a6e16a476a906883bf60540cd839f0cb20cf20cdc65904060b4c30d82af0eda0a9c194913b0bce0ab4a2382bf056259843b38637046a1a1c18a825903be0b94a3a819b0b9e2f34256419b8ece0a7c14c819b0e6e0b62172c61b055e187408191c10d7619948f3818a83bf077cb2742038c360a9c2f382ad055e511c15f87670736598417283290622080ca6d831c8407179ca23805504060c769438f048407186c3b685650ece18742f3917b05b21cdc23d8c8f0d2e080c6584315a6da1e648d884b886234014172c2ad2a2e0b4e30d86ad27910ab630d826d87322332131c5e90c6e1ebc32c9267220a612400a82e50e72) (ReplayFast.packedGroup 6 0x4c02083a501f1026664087de812b007c04582eb004a00240098dff0acd007e06180a30bee040c07d80bd1946022c062800905d602541d2829d0bce007c2fd87410762470406a809919020902061c0fd017b022c062800905d602541d2829d01f6040c05185f70bce007c2fd87410762470406a8099190202cc05e80c321c6277c1b082f281ab0bac04583a50012004c2d78a1f03321a8465187972c0d028e04a829d05d6022c06283a501f6040c059800b0012004c05185af0b66287c0cc8ebf13be03544cd8ca28147025414e82eb011603141d2809922d2028a07ec2eb002612e2051c0c501f6040c059800b0a26043204cc01303323afc3a189df01aa17fa04ac12701f6031408180b305ee05f406280bd0186022c17580250016002400984b921c6277c04a8a35162206642d7916901310256061817d017a0bac00984b921c6277c19880fb018a040c059808b001600242408ee1014602542b28c810a2206648b186dc812b03ec062810301663b84061817d017a0bac00984b921c6277c0bc8331001229fc055808b004a002c2408017012a0dcc07e8ca70b9622fc8c194cb16422c7c3418d4920cd03f607e8ab4812b03ec062810301663b84175800914fe02ac04580250902005c99a8095140258ac42d880903622d543418fbc8147106405141278bee03ec062810301660094153829714563c12086c025001613f404c8c328147028c99a8ab2820f14b400981908117022c198981501160bac19887af023603b6004825e81170bac012800b0012004c240808b01da01f4043812b06fa0e6409384b90e161ebc08397350e6e0d4c99a810d15663cfc78e892b08b20a62083c39906fa021c1758009090215943b09335021a078c5598106825701f407680250012082a076c02513160094136812b01160bac240801716262ffc5f18c0b191e37342c180ec8257022c095802506fa1db42b28481219d04ae045800b09024cd42b285131222009c0a24127875a4cd42b29070821b0bac240801715762c848678c1909e22f92076c7a917bd022e04580091871025604a8aba81ab058c0af408b811601f4004873e81170354175800900fa29fc012800b002e022c76f896f0c8615942cd8c6318122cac62e968d0716338a045c0d500fa0bac012800b0012004c25c870b0f5e16b41368b0f01da022cb9a87012ce2041c16e8854820f00940058466811716b43d7875b0a261924292808a81db0094005876d12c63b8416e85250aa230aa06ac02500fa002417587af16620e6405180870016005c06a8ef1184631445fc8b430f56101206ac07d2f96028c2d588e508cd028e0ef83cc813b0d04a514047984a14d455c402581da4eac076800f0026574406a861b082e02741e3800b0012005c12683f711821954a9080a904220e94a098a1d06f6028c832816903b6011c4cd8785004a53ac17140ed81aa105c23782eb002e186c29f96a9107a263c009800f0cf612041ad894d1681035600780090026120406a80c505460a0c39e986d169a004c0078283020d035606a80ed020f003c75b40ed878e004c08386f301d9041e04e84db001e002c00980e5094103b606a800f001202a40768a8716fa556476f8533004e0f44a578b79224e094a076c00f0e7903560098246813b003c39080d50caa027400780132ba20a440058009002e0f1410895332a42504c209814b01b20e8c27e8e6718650276007809c81ab003cb9b83c70cf600240098481002e104c06c92210746583453f833f1dbe03b41d68b4f04490346358927e815f089c00486fa8153089c00480130df5028e43780a8813b105caa7401baa660aa41148bc10036417204dd003060a3bc204ac1351641020605e80d303c2246a020c2272c1a03140ff81d88017002c084800f0662002420981f90026004405c9707069e0b64385809513b200c418f84f501361bbc0fd835d0082020204dd11b2cee0cec485407380121bbc039835c812b002c084801300220d3c004841301b223a40b38cb921660ccc004800b0212004c008801706622e3a039c00903f612041d5801714fe0204020858d071e06bc63140418012120400b868320f2318a018d6bb1ffd002e0fc87208013026c0208031028e12740098481002e002455d8bb318622ffc61d80d1043a002c5b9809d19860b0c322864710ae216c4298a5f01fe1fec446918b186a497c90f92cf1672056411f8309012a50c468f826502ee067c086400b8902051c018809b008200245d9849d18621a7c55d8bff043a005c61d801301ca097407f876913c23e7c73580731c2100260a3809b0012028c9e3400981aa002c88480092eaa49940fc809b008208bc0098017123a515414182571c064272005c00b013600c44d2400b81aa051c04d8031093a37b4799800b22123a5c2ca854b206602ba06ac09b00621274009889f01aa079c08396ed1c223e840fc89c0820f00c424e8013113e0354a9987b9028e010404d8c1710aa07e438e82831121028e385897c8137026c0098010813701041178147093a026c051836d05160d3caae934502e60dbc0d940a3aefa026e11797290082051c00980a301360db414587170a9a46cc7c38015024e499c19784b8815f08bc00b8c51015e062a051c1470c56028c489800f008200c40a3849d0902005c3228f2b03f210ac42a809c8147)))) (q (q (ReplayFast.packedGroup 6 0x1e9c1e08857107e4f0c52e838d0df2161c09c831707760c1c524872705a25952076c0c3146606b490289d907b228f2072cb2b21be30e206ed1951861025604a8abd00de2dd206dc3452405035606d80d50231036e06d870b01ba0cc4070c48b1c99037600587ad00ce433c1d5856b186e002c3d68067219e15f41d585c718664cbc37740db80161eb403386190b8e0edc06182c514f60d141d58cb280cf019c53340d5835a081c6fd406784420edc0618b8106ea0f0442d87f11592005c06d81190f6e06b461e80d501ba2cbc0588067227e2eea06ec7b724c5036e0618b8104420edc00b8481187a2b241ba806f0782491442d8c490fe2126c86f80db06ba539c5978c610e1212f49c9859d08d231da06dcc3d18ca50d406aca67187a124463240d384362aba061c6b512e638d205ec1ad279901e6563808b0f7201ec03c8c510a62046c62c407b80f6022e03c811d18a101ee045807918a202f4596807b181604241cf8393069229941f98c6717e256ec5ed407b958e022c19880bd165a003c03c8c510616317c03d88d118cd02f603c8c5124820e741cb8ac718ce302c5f8872d0df20b9cb88408b817a2cb403c8c51158e022c60580d318ce08d405f80c281a701e4628924101c1030e10e807918a21be41c685350186318a045c079158e02f45968109011651349a883cb02e25c1c1a680b90f760adc5bf88db1c4d022e03c8c51046a022a061c07918a24c649208c5f18ce15c410240bd80f2314405e838b181646e408e40bd80f2314409e819d1c0901e605e8078811701f46334079811601e4060cfb3022101e6605801300124524563807901822cb404596f112b6318a060c00b0026022c11380c5182502f6175808b06ca022c25640a7801212b2045c07918be4f0c59680a70aca168461d8c670176022c60540bb842e3d7c0e7838f088e3b62053d3c326c62b1c60580a700f6319a053c7b9245e29949b18c0b2f0212049e18b2d00f2317c61d85770162029c198800f09760df48b9885b13c9029e39093c9023607e4382830e80f325cc03c8595014e319c39b87b32e6a5ca4ba0800f03e61c847a582ff06c5029e03c93c3158e029c03d8c0a814f557c03cc07918c653a4072811080f3299400482eb181601e46338575014d01e65328ac7001601e40c780092efe089c563800b002625cc631869718262b9406080bb0ab1029e5638c630a66047c62c407b965a01e410e87a70e8e0edc55683bf10b6002c53281cd187501e610e87a70e8e0edc55683bf10b620245968079014e314403d82a118c5029e2c5959880f701e41db87470ae612042ca978080f302ac2408b2d187602c45328013021500ee1258abf066e2f42008c011002700ec0048359001e004c74f80bd0875004e1ac800f010600ecafe807b04ea230403c80092b86004c3458677014e072c40a80d92c5a3aec4ba80c3154215a437740c3814e037407b81e4817b020c01d8359001e57f403d80a721b209d446080092b860a1c0e58815263a1a2c74e84c50932147409740b582de2aea057c697087102a60d683d28147005c003832b1d09012e02581150f850266b719308812b02c4082408b879e0cc456385d9090216340a38a6504620e44077806f273a2dfa040c0cd019e2ed203ad6e7017101ce5f382a9052a51b2020c15302aa1f42012c17f03e100860a78054803f00cca5840138012004c005801b17061a5a00dc0092f29004e00489a080230024085400b8232002604582eb0016002424080170026007c3228011015603144b78a7f0a1e479c628818b1d3602d46118b17157e0f746124011804a004400f87170e12002c004801b2dda1bba00dc0110e161c2417580ec80270044009810301f61c2c8a780c501660792009c08b05d60094009801b07be032a00dc01b003f004c00882eb0e1612e4390401b80221e343c2800900261c2c3848717003634cc4a4401b80221c2c8a78717004a57f400995210dd6022c17590312fc602a415640118026007c05780090022006c2b2801f01160bac012800b090232cc637879b0e7e48ec6e6401b8022009c0c181690a4a006c2a886f50012022c2d78025003e57f4009953305d6104c211802106625f7c81887208043009c04381450042022c17580728037009c008808709b6060c00f808b05d60094005800901ca215451a85f31f623ef473687d91f69004600f808b004a002c00480e50022247c00d8041004e021c0a284db2eb232047ef8fc91ff61f6473c40418016009448f8b2101162aec0048041249e026200dc0252bfa004ca90800b044e58340ec83b30512036a008c095004a007c00980112c1a0f7c06996008023004400d8013003e54cc04582eb004a002c46082a90196020431083670b76105c14597df10ea5bb44af84e68037009400581128023028c009801b00220d5200dc0a3004a007cafe801301160bac00580090902006c31b8641020e148c03a82c506ba1d2c018401b804a004c17580a3017a029c06184b90be2025400f95fd0035030e009801f05d6009400580c3067a190c4a684e681870254009801f2a660c9c196816904a20a6c1af82f6817b007c01282a881470254012801f2bfa180c009952101160bac00580a322ce205415583a5135a56bc0b485108147007c04582eb004a021c23988c08083022c17580250016) (q (ReplayFast.packedGroup 6 0x2fc01e800f03aa13f42898c3300be112201ed20f007a0e14004403d805e07240de81d52786611a017c10d024e00bc06a803d241e445414085e91ead00f606a804d005e003c6868277024e035412e96b1261200f2026c127005e0974140804d100e5ac4984404d824e00bc12e883302d5012e9508fcc805f049c05a80df005e003c46580c0807b38547a781bf009900be06f80b5007a15940418127053a02ac0a3808902262034616802f1bde3b5c777802d07d500be00788cb06fa0cc401a956b127a205c0a4848116e60394577898d16ae085406b804b005e2da40bf839316c5052608c8d2116fe232c0b7809b009a1ae47ac411381be020c05a8127222a2bbc02489b1191a27dc09a862281bf483c05a8127001e3114060c4f9047a207c43496b129060ce205ac113024e020c05a403d8106049c089803d016b26c41378085191a16fc0f2403d824e02d427e803d001e13f406f81d1138d02d60418127053a003c06081d113623114016823d1036237c05a8ef11de61c5476d40c1824e051c044829d001e3bb47be8ffb0c260bbcab58f95102e20bc0ae835122c6265a004c0090181051e0049496828700240a141458012278a0a0c009043104fe00483868193002406441398012080202cc00900b102de00480b6800f001c12141378012128a097c009122d04ae004899e824f0024b274123800e065208fc009234d047600489e48237001c8184115800e4b22089c009284504460049642821b0024a3a410b80124ed2084c0070b85041e0048232820b00245234103801228fa07ec009147503ee0048a4081f3002452e40f78012292a076c00914cd03960048a3281c3002451340d9801228f2068c009149d03160048a548117002451b407b801228b200dc0091485005e00484a88027002452b401180122942005c00914d1001e00380098022005c03d801b00161a5c00480130216036400980092a4a0044084800b002e5a840458c390f5202ac0058abb0b92125c590408b80220424005969f06620c4c79488532316216c40487ab091e022c0688bb90d3a005c0058ca90626087405580c481a3005c005808b195202ac008800f01a248845f792c3053a0e042278fbc818b03845f7838102fe0312070c017001632a418980ab01ca0e6407040e5802e002c65480ab00160c4c10e8011001e0cc41538285057207ac0a088cd18c9031639f81aa80235cdc008408b802613d2008c01b0016005c04580110156031413c8ca92d421eac07280ed1872172424b40ed802e006c04587ab0016031465482790156123c39f95f5092e3b7c0c0817f0aca44f462e8bef02464f2a072c00b002e5a841a0827881c3209424b40dd827e30ca012c3a90049015e009805681ab004ca12403f802600fa067c01326a102ee061807880ff00b4075807f109902be3db81ad1c9a470c90283e6812b4134178900a810b13b44d883052311020632d8a05015d014e040805300cf0d241e740538186002c08c80670102021424d81ad16d2292c5578bff1802034c03780cf01ea1fb43f4882d2316025402980bb03f2388c70a8459087e376c3188e191752464c8b78429301902ee005806701020464061849b18022da45258aaf00de033c06980f50fda20b43f4918b012a2764029c33101862da40d6823f243e09cc5d4864500a5025600580671496030c5b48aaf00de02147844081812a0cc4061808113ea5f1cbe283930e5602ec06a8343159103561a18ac5100629ea05dc3431551020604a83310e1603840404095812a27d40338aaf00ce02544fa800b1496034c60480c316d201bc03e8c0d0f4a14cc60280bb01ea439c46185cb0a6a1abc9978c028177002c52580cd00322ea204ac0810692030c0058085012a5f14be3984d1c2205a41c985fd1dbe04d4564880315510256061808516fa298c9018ac48103002c0338b131496030c5b48aaf00de020486f8bfe8103019c5578b1318121fac873918311864af4606870b01da142c0fd8535180e052460140678186002c1db80d50d560cc4033866701022df45318ac5165601bc07290e710b20e2c1dc4081876e002c03386670d560cc40618119093602ec06e8081012a439c42c879b0771025600580950bfa46545914095812a437a06ec0bb0232126c1db800b00ce199c3558331018603dc07683b910b61fc406e8095234d037686f80dc81db06b407640f7876e002c33380c3035a17f4591919521ce21641dc80ed86fa233464740bb8232126c3de83b70016019c33386ab145e296c05d8331040e0e2c1dc8853231603b205dc49b14b629645138a2f0f7a299c960858d10b6214c05d880923162984385801d1492454436480ec81df02c45924067818603540338b7d0016298c562806f0d560cc403e8c6513de033400c8bb880cf030c35583310232126c92080ef01021c2c03340818016469c6188c151879019e9e1811900be088492083b700ce2b2455f838d0df2161c18b820315520e5c98c4067a786088492081190936030c03387750f4e2e046248c5300de033c09c91950fda1fa43fd888702ee14c4232815107ea316a033c1190936030c033800b20d2491461f406780164904033838d04420f0442b883f0232126c061858702721be4183831707760b4439396551b822d8c040973a81df490435583310016289c52c8a67043a) (ReplayFast.packedGroup 6 0x12e00c8b1c80930064614401b8032006a021c0191795010600c8b02807f006455b403d80322f1201cc019185d00ae2498616804300640534003800600840158039001239fc18297531c9500e6010802b001200e43038453088e046401e826f2266207440c88e70f921f1c01f85531bae3f4c7ed86e109c2176c3418608807f3f9418297531dcd00f62238021005600fc01e86150aa6386201fc4530232111c0158021007e010418280431c32375c70b4043a7e65d4c02440419c4a3f6c1e48fe4807f008401580090072178cba98000807b3fdc70e93f32ea60c140244039805639ec2ae811900b255cc40b88970042157c0a685531fe6400418284e11dde53240228507262e3e5a015c021284207e408c8453241e00d47254021804207e408c8453089e483c73c40218012008473c844f0232110c7398dd71ce219ec0e2872108c64b5c6ed40218cf6114c22d81192e9e375c01083051dda00ac282931d0a4500260048720806b0c1400040098032010c00483ef110202fc01785e70bd203242d1895930a608ac8a9850d026e083c0c48787022a10040d2402b800a116c229974f1fe23fe408c8dd70bc63f52010ce7f08b63ff200fc5d110ca237c43587e710c220bc22c860f296a007ca0194072f3603a4adc4003802a0012000c00100063f3cb5880210f9a4c22010c08315ce1d740008fcf04ba003c002862d005e39fa001c0211c4a0004b588ae703ca13ac7e78ef300d205bc015930910ce0214453806510663f6c29d8ff6800300d4a08875d15ce003c04d81f90232000401e8e7e80032b9c0078c450eba07947128ef301d6114c000825d010a10f405a835106be04b2000d573084a000440f8003026a1f6c0384035a00207943ae8ae7001e001401e8e7f007200d408c4039801e00e201acae7001e00143ae9001007a39fc62280351c4a0104ab988190f921f1c01f403595ce003c002875d200200f473f8ef3006a09bc89992d704c2205ca1989f70dc621b42ef8dd70fee3f9422f844728c500fe01f89f68073109c12e89d9006f3a74019c319016900c600c8008805b00640948ab8802f0c0c82282ed1f35001600b8e23005a3f34002803f1fb1001600c80171c4600b47e694111ffe400c04d86250062136c2828ff50dc200142e38008800b145c1648537000a54e44504031805a3f3400b931d1c4500b68018039002e388c27980311eb600b47d68083086609747ff8627006d00b600c80311eb613cc01c8017005a388a018c0171c4620dc17e8fac805b023c019401780a639f400b804f119600b403480311ffe012c89992d7080650cc40b881f1fb23d6c2ef886d0fca01fc08c8dd71fc61fdc048841c8097005c02780690062012a029c017009e01a4018804b0136005c05f80fe802f013c04d8017017e1c8200bc017009e3ffc73e80531ff611142288fe30232375c381405381365d4c00b404f80a6013c00b405380a63eb4027826b0095014e00c804f1f9a544443588211a1a400ca4483e304ba07f47ad865d0899013ea13809a809b3eb417d8ef0808350442e6403380aa3ffa00bc09b20063f34a8a84f310c2219c43187c5112e229c3e482fd1f5a02fc74f8855048a00cc7fa86e1002e3ffc0528fd9009e145c1fc84b5142e2262019c8ab0551005e00c82692ee63d6c7ec860108d214544a580168033017c00c80bd00661ef438d4033815200660198019009a06b402081f9087501060d6804d0066006442a4033957600cc5ff80190186047c02681ad0d6a388c70c8ddb07aa1984048879d0c261a1426482390082238a019c019009a030c0d686b5023e388c70c8ddb0cc2014c70a803307c9014e0d680c3023e388c00c8e19009a376c4fa8b2115761ad4475813507ae24b40564019815e0564061801900c60c04882848100a5018e02f8063022d02be031815900be030cb9c80af1c0644c447440af80c602ba0aec2a503362dca031c1590d4a05743db806282bb0564352804d035a0e5400c966682b31a2c02681ad055102be06180ae814734cc5b6825280d73cc40a9404d809a017e0618082809b017c02685d9075d01360ac802f00d601340ac406b8f7a44340f98159070a030c0d686db00d61b64b3080a32c22346c792415980be045c3db80c3112602bcc3e910482ab04c4798816f02a73e7c5ae8e1082a30e7c02841278a6a049a0a7c0870565048e066817f02f6070a06fc5830162037c766411b82360d3c09181f907d105263d791e712ee288ca288a53032655f4053412380a20e643d7812300c256f2093c5ad1865014600a89630e661cd4028812709760022093c07d010e1d72089c1130bad034e11080d2817f02fc093400782c2001a079c0f31209051e24781a68267084c6f8412da3523e02094c683156d005600a800f0275044e09980d6802b044c00a82e30dda003c9e380d6802b051c0948015022606b40968149016a096412994c528a904b6090800f01ae00348848133229e04b4832814ba3ce00ea0a4c12b048d051e006910901ae003c0958113229e051c4af8430828f04cc089800f04fa0cf2089c11301ad04ce00783ce8227003cc3a40df83d604ca06bc1ad0011030601782a8816b0b7c17080151be902265648b8100de03b2040c4fd1865013600783850cae017c2fa9705010100be026802f03aa4f04004404d805e))) (q (ReplayFast.packedGroup 6 0x9400982230022156c02f80710b96230c47690e7117a22a45ff8b6900de43ac07a81eb004212bc01c8c068043004c012822300e200442ad805f0b96230c8738b6900de03d406680031d7a00844918ba88073485c2a3854500ee00e201dc0710446156c02f85cb1186439c11189af232a3002016c011004a01c45ff80130446017c5b4803b0092068c2c0804b007e00b49b3916d0ef62a5490a950106fd012e0128bff002601242c08b690022000c06b803b0b3a017c87580ab015101260088c0c807701c45ff805f1b5e01240db80b100750126111805f1b36172c0258b1f0d0645b49b38afb0ef648541be8efd1621004e0098011804a000c06b805100fa012403d8399020a05fc02c801100e2013c3d4805106fa082409a80e080b3013c3d4805106fa16b4038806d01a1012603e80250006035c02c805b009216b4031c09b0a6a00fa02dc0d700b62c642d68b170a6a29e202dc4950f5201441be80df17fd016603e802500062da40388a7f00a20df402c804b030215b45ff80b1243601bc01f405980a20df43d48b1303522ffa01dd0eb1571004e5ff8013009e00ae00180d7014d0096604800380062da44d780f6800701e40058bff004a00ac32280f7003a034c3d1868303ba300400193c3162602c486f9305012e163401d400380f200ac5ff800b003a1a0c07b87a301a607746008645004a300c2c38003162602c486f9305012e00ee3f58ba917c62214147845d081a5df4138400397fe002c03c802b003a300c2c3868301ee1e8c06981dd18021914012800307c21ee41158083007623c40c286bf17521a64071977d1352023201dc0f701a6002c00e83e10fe22144078803b01e900ae03c8bff004a000c1f0800b01ee0074069868300561af458988f127861fc44288083180603c407a8587007702ac22081eb24b2301c2cc8015018d00ae012868308ad000e015800317fd00ae0418e14804b124c07b402382fe3b345ff401985d20252006c0210231001e11887c122ea0d340068007014a46e4007802f0152000c3f04007801a000c2ec823111a60164b9493c3001a003c03387c10016006403280630e2e05c4017802313ce0284003846b02ca24c413f40198462016405c88d32e52003c033800b003200144ec808e803317643e0888f102a5f5c16580a2801b020c03382310f82002c08f91b9001a01644698393037617146688e00801b02f406e814e8017002c00685cf051a0062011c00310a90066005801903f25ac4005800d002a00640128023186600ac0fc80510e2e00bc3b0893705b500ae01280231dbe09ecc3a803a804b008c92083f2803301441be800d1b7e5df405c80250aca008c9208019157e02940448c03016e2c9200cc00d0016008c2408003003100960118c3315765df4552400d80a200540fb92410046021c017802b07da0fbc46885e9001a135c012402b804602a4040402583ee008c01780a900b5008e00a85a10f661d9439987350eda0e7ca6891eb1ea6002c2ea81f5278e046c3fa400bae824904043977919ba1764011802b16422ffc61980251576002c04980508017002c1a0830a812704641be85651bde03ac0ba9599261a0472015c0030f665d04920808719ba176400a809300560434028802f1ea21c7c269870b0296222a015c08700563b1c1338a2309e613dc2298e5081275d0492080871111022607780f88057026c04383f3005603e2011c015248203540a29741263a008c444406d827a15fa012c5a101b9008e0018e9e803b2b2400e80af013e31942a4801d803a01b45f9401d811200941a58bdd02ae03b403c801d181a38b4429821b074e03145dd80cd09fe027c63287b90046061c597966d18c101b604f8c6506a2030c03c80ed003a30340628bbb26ea0224012834b17ba055c716885304360e9c06684ff01261a748c587ab13da08e40bd806d0386198c93a8c3c818b0224012834b17ba055c00e8c0d013e31940768079016a2cbc079802318924cb45f9408981122e0400e8c0d013e31940768079018a120406781ee818b027c63287b901da01e400e8c0d1c5a216c40492632f022cbc3cd8565047207a49ae401d804a027c63280ed00f24d8c2ec856509020d345c0808906922f740ab8e9117764d8495c8b2f17e604cc3fc801c804b027c63283cf01da01e46068e2d10b223b4429918b0f560e9c10d89ed018a3844036816f02da00940648b2f01e631249968bbb0d3a03349ba84ff0126048c33197e91879032604f80b518c900960768079181a38b442d809f18ca2fccb8e80250185031600a80ed00f23034716809f18ca0314b8e80c9019f04d406140c980d2054c1f0808304ba216c3f888570ff63b7c929813f015631b2062c12b013e31940628edf0a82033c115818d0c5d031604f8c650262055409a8c53165e168c115818d125e18bc08840c3816a2cba012c80902fe039c012409f8b8e00c203bc77b013e01dc35f40bda3020d3a05ac07d15924f0c629853118b61c2405a84cf2d6102d60138289101502be1a08c0c8153000c12240a78d06001200cc019029101e600c807880eb006403a40a58032050a04dc01918a1024600c8b7e811f00640874085803206d203fc0190cd501c600c812e80cb0064106406380323caa02fc019194d016600c810a80ab00645d7405380322a6a027c0190189) (q (ReplayFast.packedGroup 5 0x4740401ba1b617c49a3825b201a0172000c00102d200040139317002a074c163836a800300040178ae68003004c1678ae70672026412e800f05a2004c0028035000226c4725801f23123b6c1af80328027006c09c801500260aba00dc75d0027004c09f81e48027005409f801302561e4c16f835f0181004e351801512a201a476f804d02a60c1427d9049002601a40a9845900ae3a62009c95100d2054c03593e4801b003c01b400793b2000e0018007054a0032001c01300060874072801b004a000c1c6801b803a02d407280130006087400d80910046491c42d802b15f200845c6402b8006004c10e80e5004600965b9809103da124c158402380362622010c09103da124cab1401d8026000c1a0815c8037004c00580d7054a0544001807d0682006c5c5812715e1006e001834101221eac0f6801b092e0274058808a8037000c8678af68027007404880e100362a3c24a894f02a22a4c0108a71257a200c54292b90726056c0094021a3020076010837d00a20072010c0030122038400d8a8f092a48ec0f68aba8037006c8dc800b003b000c080801c8037002c1be801b0006007607082211526024403f8abb03da124c0d7401b80162a4c0708091073a0e4c5388a85012e2aea009c01300624d540124013803a00ac0118bb1004203f4009801b072e2bec0168a948047008400e802b01fa01543d4801306fa01f41cc8afb00462e92015c02b0027004c5ab8a03006300745d4402d86ae2ffa015c393004900860098b57003a2eb417a8024803b027c5d980d90062008400e8f0d0926088457e93c3176e0e340dc401d803a002c5dc4021802602ec5ab401b803a2e9439680250056006c07e80210706051c081402b804a088c0158055007a12440d188c910ba4e2c029402b84462e94396802500562ffc5d1814680570e0c11d8bb2804b2e940158151153a014c070800723022a640128a728057004c5ab802b12062eea015c01316ae3b3c5d2800700561cb40098b57028200b45808a0306fa051c590402d974a001c015802d01f6025c5e1402d87121cb40a38803092a040a015c01316ae006c021834d1e2a01044018491092a00f2009c25d0026001c0184025892a200a010c223043e0382009c03100160364001807900262ecc5dd8f0d15f9004e03c8031000603645ab80b50106004c00286831765004e00780db152d0046a13875d0042004438b8719001e1874012834b0026445474e40138c3a004a012c61d00ea40642524021a84e0792009d01905bd0046a138ae68007000c012806317fe009400180110056011a001c00303f600b4012801300222da401d8aaf08be) (ReplayFast.packedGroup 4 0x5400180010275000e00180010026002405f8017015a001c154826f001a0cac343800502260f0c1c987dd057e02ca002c6870c6e02fc00287170016017412b400b8c6e0aa416082bf05ae032c03081088007001400140078002004c1664005800200148028013000a0a0c12e801100020ba40d082552612005426d90332982001a002c001002e00bc007800b04ba0012005c00b0022003600082b48017002c322801c8017003405f800b0eb90036131800b805e0974007800b000b000400280290c5a3362005c02f002600341788e250012003417892d70ca2011400986450502002c2b78fda801b003400080130159002e00782a9057e1e2c36f859f0196002c083400d801e00243289133103a239c0008f9b000a14a47c984e1296e5d4c7ca400980020792003c001038e006431682548003006c00080110026003400080110012001a00ec013083500362978002800f006c0008011001a001a00dc01b00020044004401b80360004008801304c60a0a00dc0010022004c141801b005e007200dc0010022004c141828106320114090846d215e006a00ec0010022004c141828110660c64007807305523a7414982bf297e0b7c2f48125076a359c0e0850d09c5000600e80010eba04841278084803b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36211 : (runProg 6 (evenMask 217) (s36211,get4 s36211 0) p36211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h24 h26 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h122 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s36211 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,(R (R (R Z7565 u24 24) u88 88) u122 122),(R u1 Z4 1)⟩,⟨(R u79 Z749 79),Z4622,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1809,(R (R Z5709 u36 36) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2539 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3668,(R Z7753 u122 122),(R Z190 u100 100)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4918 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2030,(R Z5808 u102 102),Z2030,Z2030⟩,⟨Z2764,Z6959,Z2764,Z2764⟩⟩,⟨⟨Z392,Z3861,Z392,Z392⟩,⟨(R u26 (R u18 Z1305 18) 26),Z5098,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2167,Z6128,Z2167,Z2167⟩,⟨(R u63 Z3031 63),Z7104,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4178,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,(R (R Z5276 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2362,Z6504,Z2362,Z2362⟩,⟨(R u63 Z3247 63),(R (R (R Z7410 u24 24) u88 88) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,(R Z7629 u122 122),(R u65 Z31 65)⟩,⟨(R u15 Z766 15),Z4726,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1897,Z5733,Z1897,Z1897⟩,⟨(R (R Z2593 u82 82) u122 122),(R (R Z6803 u24 24) u88 88),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩⟩,⟨⟨(R u65 Z233 65),Z3725,(R Z7807 u122 122),(R u65 Z233 65)⟩,⟨(R u86 Z1112 86),(R (R Z4982 u76 76) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2076,Z5859,Z2076,Z2076⟩,⟨(R u127 Z2834 127),Z6989,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3907,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1376,Z1376⟩,⟨Z2229,Z6256,Z2229,Z2229⟩,⟨(R u124 (R (R Z3121 u108 108) u122 122) 124),Z7135,(R u124 (R (R Z3121 u108 108) u122 122) 124),(R u124 (R (R Z3121 u108 108) u122 122) 124)⟩⟩,⟨⟨Z680,(R Z4434 u102 102),Z680,Z680⟩,⟨Z1542,Z5436,Z1542,Z1542⟩,⟨Z2386,Z6563,Z2386,Z2386⟩,⟨Z3264,(R (R Z7503 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,Z7665,(R u65 Z66 65)⟩,⟨Z922,Z4809,Z922,Z922⟩,⟨Z1931,(R (R Z5762 u36 36) u100 100),Z1931,Z1931⟩,⟨(R u113 Z2636 113),(R Z6873 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z284,Z3760,Z284,Z284⟩,⟨Z1168,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1168,Z1168⟩,⟨Z2113,Z5992,Z2113,Z2113⟩,⟨(R Z2884 u24 24),Z7018,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z492,Z4024,Z492,Z492⟩,⟨(R u26 Z1406 26),Z5173,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2303,(R (R Z6362 u24 24) u88 88),Z2303,Z2303⟩,⟨(R u127 Z3165 127),(R Z7169 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z707,(R Z4520 u102 102),Z707,Z707⟩,⟨(R Z1631 u24 24),(R Z5476 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6647,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3300 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,Z7714,(R u65 Z128 65)⟩,⟨(R u18 Z973 18),(R (R Z4863 u36 36) u100 100),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1978,(R (R Z5782 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u49 Z2706 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3814,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),(R Z5039 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2139 44),Z6075,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u49 Z2920 49),(R (R Z7084 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4100 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1479,Z5247,Z1479,Z1479⟩,⟨Z2345,(R (R (R Z6398 u24 24) u88 88) u122 122),Z2345,Z2345⟩,⟨Z3219,Z7333,Z3219,Z3219⟩⟩,⟨⟨Z723,(R (R Z4572 u36 36) u100 100),Z723,Z723⟩,⟨Z1712,Z5640,Z1712,Z1712⟩,⟨(R u49 Z2515 49),Z6721,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3373,(R (R Z7543 u24 24) u88 88),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,Z7574,(R u65 Z19 65)⟩,⟨(R u79 Z753 79),Z4646,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1815 u100 100),(R (R Z5713 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2543 49),Z6776,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z194,Z3682,Z7763,Z194⟩,⟨Z1038,(R (R Z4928 u76 76) u102 102),Z1038,Z1038⟩,⟨Z2038,Z5822,Z2038,Z2038⟩,⟨(R Z2778 u22 22),(R Z6970 u122 122),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z401,Z3874,Z401,Z401⟩,⟨Z1341,Z5124,Z1341,Z1341⟩,⟨(R (R Z2183 u108 108) u122 122),Z6136,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7111,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4210,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R Z5280 u102 102),Z1510,Z1510⟩,⟨Z2366,Z6527,Z2366,Z2366⟩,⟨(R u127 Z3251 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,Z7636,(R u1 Z36 1)⟩,⟨(R u79 Z787 79),(R (R Z4742 u76 76) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1917,Z5744,Z1917,Z1917⟩,⟨(R u49 Z2606 49),Z6819,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z244,Z3733,Z7827,Z244⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R (R Z4992 u36 36) u76 76) u100 100),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R Z2080 u102 102),Z5890,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2846 127),Z6994,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3963,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1389,(R (R Z5152 u36 36) u100 100),Z1389,Z1389⟩,⟨(R Z2237 u108 108),(R (R Z6295 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3126 63),Z7143,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z691,Z4454,Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5454 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2395 u102 102),Z6587,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3272 63),(R (R Z7508 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z88,Z3591,(R Z7684 u122 122),Z88⟩,⟨Z949,(R (R Z4839 u36 36) u100 100),Z949,Z949⟩,⟨Z1935,(R (R Z5767 u36 36) u100 100),Z1935,Z1935⟩,⟨(R (R Z2668 u36 36) u60 60),Z6886,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩⟩,⟨⟨(R Z295 u102 102),Z3764,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1177 u88 88),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2121,Z6015,Z2121,Z2121⟩,⟨Z2891,(R Z7026 u122 122),Z2891,Z2891⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4038,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u124 Z1427 124),Z5178,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2319,(R (R Z6372 u24 24) u88 88),Z2319,Z2319⟩,⟨Z3185,(R (R Z7307 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨Z711,Z4538,Z711,Z711⟩,⟨(R Z1654 u88 88),Z5493,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u44 Z2465 44),Z6663,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3320,(R (R Z7527 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3639,(R Z7729 u122 122),Z141⟩,⟨Z980,(R Z4871 u102 102),Z980,Z980⟩,⟨Z2004,(R Z5789 u102 102),Z2004,Z2004⟩,⟨(R u113 Z2731 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z364,Z3826,Z364,Z364⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z5051 u76 76),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2145,Z6090,Z2145,Z2145⟩,⟨(R u49 Z2932 49),(R (R Z7088 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z562 u76 76),Z4122,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1483,(R (R Z5258 u36 36) u100 100),Z1483,Z1483⟩,⟨Z2350,Z6412,Z2350,Z2350⟩,⟨(R Z3226 u122 122),Z7380,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4580 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1737,Z5659,Z1737,Z1737⟩,⟨(R u113 Z2527 113),(R Z6730 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,(R (R Z7548 u24 24) u88 88),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,Z7581,(R u65 Z23 65)⟩,⟨Z758,Z4680,Z758,Z758⟩,⟨Z1874,(R Z5718 u102 102),Z1874,Z1874⟩,⟨(R u49 Z2547 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3690,(R Z7767 u122 122),(R u1 Z201 1)⟩,⟨(R u86 Z1052 86),(R Z4934 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2045,Z5843,Z2045,Z2045⟩,⟨(R u86 Z2792 86),Z6975,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z405 u88 88),Z3878,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1361,Z5137,Z1361,Z1361⟩,⟨(R Z2187 u122 122),Z6147,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3061 127),Z7118,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4234,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1519 26),Z5292,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2371,Z6539,Z2371,Z2371⟩,⟨(R u127 Z3255 127),(R (R Z7494 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3521,Z7645,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z794 79),Z4764,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1922 u102 102),(R (R (R Z5753 u36 36) u100 100) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2621 113),Z6835,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z262,Z3741,(R Z7841 u122 122),Z262⟩,⟨Z1129,(R (R Z5003 u76 76) u102 102),Z1129,Z1129⟩,⟨Z2084,Z5960,Z2084,Z2084⟩,⟨(R u127 Z2852 127),Z6999,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z459,Z3998,Z459,Z459⟩,⟨Z1394,(R Z5157 u102 102),Z1394,Z1394⟩,⟨(R u44 Z2246 44),Z6343,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3140 63),Z7150,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z695,(R Z4478 u102 102),Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5463,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2399 u102 102),Z6607,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3292 127),(R (R Z7512 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,Z7690,(R u1 Z102 1)⟩,⟨Z961,Z4854,Z961,Z961⟩,⟨Z1939,(R (R Z5771 u36 36) u100 100),Z1939,Z1939⟩,⟨(R (R Z2673 u36 36) u60 60),Z6891,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1235,(R (R Z5024 u76 76) u102 102),Z1235,Z1235⟩,⟨Z2130,Z6052,Z2130,Z2130⟩,⟨Z2902,Z7034,Z2902,Z2902⟩⟩,⟨⟨Z512,(R Z4070 u76 76),Z512,Z512⟩,⟨Z1447,Z5186,Z1447,Z1447⟩,⟨Z2329,(R (R Z6379 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3200,(R (R Z7311 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z715,(R (R (R Z4556 u36 36) u100 100) u102 102),Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5601,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2501 u108 108),Z6695,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3325,(R (R Z7532 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z162,Z3645,Z7741,Z162⟩,⟨Z990,(R Z4904 u76 76),Z990,Z990⟩,⟨Z2010,(R Z5797 u102 102),Z2010,Z2010⟩,⟨(R u113 Z2739 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3831,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z5064 u102 102),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R u44 Z2149 44),Z6096,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2956 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4150 u36 36) u100 100),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1493,Z5267,Z1493,Z1493⟩,⟨Z2354,Z6428,Z2354,Z2354⟩,⟨(R u63 Z3232 63),(R Z7397 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4590 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5669 u36 36) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2531 113),Z6735,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R (R Z7553 u24 24) u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R Z7596 u122 122),(R u65 Z27 65)⟩,⟨(R u15 Z762 15),Z4698,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1892,(R Z5722 u102 102),Z1892,Z1892⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z6798 u24 24) u88 88),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3699,(R Z7795 u122 122),(R u65 Z225 65)⟩,⟨(R u86 Z1059 86),(R Z4962 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2053 u36 36),Z5853,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2806,(R Z6981 u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z424 1),Z3882,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1369,Z5143,Z1369,Z1369⟩,⟨(R u44 Z2193 44),Z6163,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u124 Z3115 124),Z7130,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4332 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1535 86),Z5299,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2378,Z6547,Z2378,Z2378⟩,⟨(R u127 Z3259 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3540,Z7650,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4781,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1927,(R (R (R Z5757 u36 36) u100 100) u102 102),Z1927,Z1927⟩,⟨(R u113 Z2632 113),Z6844,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3749,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1153 u24 24),(R Z5011 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2108,Z5980,Z2108,Z2108⟩,⟨Z2871,Z7010,Z2871,Z2871⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4012 u36 36) u100 100),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1399,(R Z5161 u102 102),Z1399,Z1399⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z6354 u24 24) u88 88),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3154 127),Z7156,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z703,Z4502,Z703,Z703⟩,⟨(R Z1627 u24 24),(R (R Z5469 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6624,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7518 u24 24) u88 88),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R Z7696 u122 122),(R u65 Z117 65)⟩,⟨Z967,(R (R (R Z4859 u36 36) u100 100) u102 102),Z967,Z967⟩,⟨Z1943,(R (R Z5776 u36 36) u100 100),Z1943,Z1943⟩,⟨(R u124 Z2688 124),Z6897,(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R u79 Z335 79),Z3799,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1274,(R Z5029 u76 76),Z1274,Z1274⟩,⟨Z2135,Z6064,Z2135,Z2135⟩,⟨(R Z2909 u88 88),Z7066,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4086 u76 76) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1469,Z5215,Z1469,Z1469⟩,⟨Z2340,(R (R Z6388 u24 24) u88 88),Z2340,Z2340⟩,⟨Z3212,(R (R Z7317 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨Z719,(R (R Z4564 u36 36) u100 100),Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5613 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2505 u108 108),Z6715,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3352,(R (R Z7537 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z173,Z3661,(R Z7747 u122 122),Z173⟩,⟨Z1006,(R Z4910 u76 76),Z1006,Z1006⟩,⟨Z2025,(R Z5802 u102 102),Z2025,Z2025⟩,⟨Z2750,(R (R Z6955 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z380,Z3847,Z380,Z380⟩,⟨(R u26 Z1301 26),Z5072,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2153,(R (R Z6114 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u26 Z2984 26),Z7097,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z618,Z4162,Z618,Z618⟩,⟨Z1497,(R (R Z5271 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2358,Z6487,Z2358,Z2358⟩,⟨(R u63 Z3237 63),(R (R Z7404 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4602 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1787 u36 36),Z5689,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2535 113),Z6741,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3433,(R (R Z7561 u24 24) u88 88),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3452,(R (R (R Z7566 u24 24) u88 88) u122 122),(R u1 Z8 1)⟩,⟨(R u79 Z750 79),Z4630,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),(R (R Z5710 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2540 113),Z6767,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3670,Z7755,(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4920 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2032,(R Z5810 u102 102),Z2032,Z2032⟩,⟨Z2767,Z6960,Z2767,Z2767⟩⟩,⟨⟨Z394,Z3866,Z394,Z394⟩,⟨(R u26 (R u18 Z1306 18) 26),Z5099,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2169,Z6131,Z2169,Z2169⟩,⟨(R u63 Z3037 63),Z7105,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4186,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1504,(R Z5277 u102 102),Z1504,Z1504⟩,⟨Z2363,Z6507,Z2363,Z2363⟩,⟨(R u127 Z3248 127),Z7424,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R Z7631 u122 122),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),(R Z4733 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,Z5734,Z1911,Z1911⟩,⟨Z2594,(R (R Z6804 u24 24) u88 88),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z237 65),Z3726,Z7813,(R u65 Z237 65)⟩,⟨(R u86 Z1122 86),(R Z4984 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5861,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2837 127),Z6990,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3927,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R (R Z5149 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2230,Z6260,Z2230,Z2230⟩,⟨(R u124 (R Z3122 u108 108) 124),(R Z7136 u122 122),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨Z688,Z4438,Z688,Z688⟩,⟨(R u86 Z1546 86),Z5443,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2387,Z6564,Z2387,Z2387⟩,⟨(R u63 Z3266 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R Z7672 u122 122),(R u65 Z68 65)⟩,⟨Z923,Z4810,Z923,Z923⟩,⟨Z1932,(R (R Z5763 u36 36) u100 100),Z1932,Z1932⟩,⟨Z2645,Z6879,Z2645,Z2645⟩⟩,⟨⟨(R u86 Z285 86),Z3761,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1171,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1171,Z1171⟩,⟨Z2115,Z5996,Z2115,Z2115⟩,⟨(R Z2885 u24 24),Z7019,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z503,Z4026,Z503,Z503⟩,⟨(R u26 Z1408 26),Z5174,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2304,(R (R Z6363 u24 24) u88 88),Z2304,Z2304⟩,⟨(R u127 Z3166 127),(R Z7171 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z708,Z4522,Z708,Z708⟩,⟨Z1644,(R Z5477 u102 102),Z1644,Z1644⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6648,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,(R (R Z7523 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,Z7716,(R u65 Z129 65)⟩,⟨(R u18 Z974 18),(R (R Z4864 u36 36) u100 100),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2001,(R (R Z5783 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u49 Z2707 49),Z6920,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3816,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1285 u90 90),(R Z5041 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2140 44),Z6076,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u49 Z2921 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4106 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1480,(R (R Z5248 u36 36) u100 100),Z1480,Z1480⟩,⟨Z2347,(R (R (R Z6399 u24 24) u88 88) u122 122),Z2347,Z2347⟩,⟨Z3223,Z7340,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4574 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1733 u36 36),(R (R Z5653 u36 36) u100 100),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6727,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3375,(R (R Z7544 u24 24) u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,Z7576,(R u65 Z20 65)⟩,⟨(R u79 Z754 79),Z4652,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,(R (R Z5714 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u49 Z2544 49),(R Z6778 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3684,Z7764,(R u1 Z195 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z4930 u76 76),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2039,Z5823,Z2039,Z2039⟩,⟨(R Z2779 u22 22),Z6971,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z402 u88 88),Z3875,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1355,(R (R Z5128 u36 36) u100 100),Z1355,Z1355⟩,⟨(R Z2184 u108 108),Z6139,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7112,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4214 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1512 26),(R Z5281 u102 102),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2367,(R Z6530 u122 122),Z2367,Z2367⟩,⟨(R u127 Z3252 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,Z7641,(R u1 Z37 1)⟩,⟨(R u79 Z788 79),(R Z4747 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1918 u102 102),Z5746,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2608 49),Z6822,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z247,Z3735,(R Z7831 u122 122),Z247⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4999 u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R Z2081 u100 100),Z5902,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2847 127),Z6995,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3974 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1390,(R (R Z5153 u36 36) u100 100),Z1390,Z1390⟩,⟨(R Z2238 u108 108),Z6311,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7144 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z692,Z4458,Z692,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5457,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2396 u102 102),(R Z6600 u122 122),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3273 63),(R (R Z7509 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3593,(R Z7686 u122 122),(R u1 Z90 1)⟩,⟨Z950,(R (R Z4849 u36 36) u100 100),Z950,Z950⟩,⟨Z1936,(R (R Z5768 u36 36) u100 100),Z1936,Z1936⟩,⟨(R Z2670 u36 36),(R (R Z6887 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z300,Z3765,Z300,Z300⟩,⟨(R Z1179 u88 88),(R (R Z5021 u76 76) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2122,(R Z6028 u122 122),Z2122,Z2122⟩,⟨Z2896,Z7031,Z2896,Z2896⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4046,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u124 Z1429 124),Z5179,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2326,(R (R Z6374 u24 24) u88 88),Z2326,Z2326⟩,⟨Z3194,(R (R Z7308 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z712,Z4542,Z712,Z712⟩,⟨Z1655,Z5503,Z1655,Z1655⟩,⟨Z2478,Z6667,Z2478,Z2478⟩,⟨Z3321,(R (R Z7528 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z146,Z3641,(R Z7731 u122 122),Z146⟩,⟨(R u18 Z984 18),Z4888,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2006,(R Z5791 u102 102),Z2006,Z2006⟩,⟨(R u113 Z2732 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z366,Z3827,Z366,Z366⟩,⟨(R u26 Z1291 26),(R Z5055 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2146,Z6091,Z2146,Z2146⟩,⟨(R u113 Z2952 113),(R (R Z7089 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z568,Z4138,Z568,Z568⟩,⟨Z1490,(R Z5259 u102 102),Z1490,Z1490⟩,⟨Z2351,Z6416,Z2351,Z2351⟩,⟨Z3227,(R Z7387 u122 122),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4586 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1758,(R (R (R Z5663 u36 36) u100 100) u102 102),Z1758,Z1758⟩,⟨(R u113 Z2528 113),Z6732,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3393,(R (R Z7549 u24 24) u88 88),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7584,(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z4682,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1879,(R Z5719 u102 102),Z1879,Z1879⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z6795 u24 24) u88 88),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3691,(R Z7768 u122 122),(R u1 Z211 1)⟩,⟨(R u86 Z1053 86),(R Z4936 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2046,Z5847,Z2046,Z2046⟩,⟨(R u86 Z2794 86),Z6978,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨Z1362,(R (R Z5138 u36 36) u100 100),Z1362,Z1362⟩,⟨(R (R Z2188 u108 108) u122 122),Z6148,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3062 127),Z7121,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4238,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1528 86),Z5294,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2373,Z6540,Z2373,Z2373⟩,⟨(R u127 Z3256 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,Z7646,(R u1 Z42 1)⟩,⟨(R Z810 u76 76),(R (R Z4774 u36 36) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1923,(R (R (R Z5754 u36 36) u100 100) u102 102),Z1923,Z1923⟩,⟨(R u113 Z2622 113),Z6836,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3742,(R Z7842 u122 122),(R Z270 u22 22)⟩,⟨Z1141,(R Z5005 u76 76),Z1141,Z1141⟩,⟨Z2099,Z5968,Z2099,Z2099⟩,⟨Z2855,(R Z7000 u122 122),Z2855,Z2855⟩⟩,⟨⟨(R u26 Z465 26),Z4002,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1395 26),(R Z5158 u102 102),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u44 Z2249 44),(R Z6348 u122 122),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3151 127),(R Z7151 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z696,Z4482,Z696,Z696⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2400 u102 102),Z6615,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3293 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,Z7693,(R u1 Z104 1)⟩,⟨Z964,Z4855,Z964,Z964⟩,⟨Z1940,(R (R Z5773 u36 36) u100 100),Z1940,Z1940⟩,⟨(R u124 Z2678 124),Z6892,(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨(R u79 Z328 79),Z3774,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1236 26),(R (R Z5025 u76 76) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2131,Z6054,Z2131,Z2131⟩,⟨Z2906,(R Z7035 u122 122),Z2906,Z2906⟩⟩,⟨⟨(R u15 Z513 15),(R Z4078 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1452,Z5187,Z1452,Z1452⟩,⟨Z2330,(R (R Z6380 u24 24) u88 88),Z2330,Z2330⟩,⟨Z3201,(R (R Z7312 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z716,(R (R Z4558 u36 36) u100 100),Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5608 u36 36) u100 100) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2502 u108 108),(R Z6706 u122 122),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3326,(R (R Z7533 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3647,Z7742,(R Z164 u36 36)⟩,⟨(R Z995 u24 24),(R Z4906 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2013,(R Z5798 u102 102),Z2013,Z2013⟩,⟨(R u113 Z2743 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3832,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u26 Z1298 26),Z5066,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u44 Z2150 44),(R Z6100 u122 122),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2958 113),(R (R (R Z7094 u24 24) u88 88) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4152 u36 36) u100 100),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1494,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1494,Z1494⟩,⟨Z2355,Z6435,Z2355,Z2355⟩,⟨(R u63 Z3233 63),(R (R Z7398 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4594 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1763 u102 102),(R (R Z5671 u36 36) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2532 113),Z6736,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R (R Z7554 u24 24) u88 88),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,(R Z7604 u122 122),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),Z4706,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1893,(R Z5724 u102 102),Z1893,Z1893⟩,⟨(R u113 Z2568 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3701,Z7799,(R u65 Z226 65)⟩,⟨Z1075,(R Z4963 u76 76),Z1075,Z1075⟩,⟨Z2064,Z5854,Z2064,Z2064⟩,⟨(R u63 Z2814 63),Z6982,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3884,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,Z5144,Z1370,Z1370⟩,⟨(R u44 Z2197 44),(R Z6168 u122 122),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 (R (R Z3118 u108 108) u122 122) 124),Z7131,(R u124 (R (R Z3118 u108 108) u122 122) 124),(R u124 (R (R Z3118 u108 108) u122 122) 124)⟩⟩,⟨⟨Z669,Z4422,Z669,Z669⟩,⟨Z1536,Z5303,Z1536,Z1536⟩,⟨Z2380,Z6548,Z2380,Z2380⟩,⟨(R u127 Z3260 127),(R (R (R Z7500 u24 24) u88 88) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,(R Z7651 u122 122),(R u65 Z62 65)⟩,⟨(R u26 (R u18 Z878 18) 26),Z4802,(R u26 (R u18 Z878 18) 26),(R u26 (R u18 Z878 18) 26)⟩,⟨Z1928,(R (R (R Z5758 u36 36) u100 100) u102 102),Z1928,Z1928⟩,⟨(R u113 Z2633 113),Z6846,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z275,Z3756,Z275,Z275⟩,⟨(R Z1154 u24 24),(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2109,Z5986,Z2109,Z2109⟩,⟨(R Z2881 u24 24),Z7012,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4014 u102 102),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1400,(R Z5162 u102 102),Z1400,Z1400⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R Z6355 u24 24) u88 88),(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,⟨(R u127 Z3162 127),(R Z7157 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z704,Z4510,Z704,Z704⟩,⟨(R Z1628 u24 24),(R (R Z5472 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6628 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7519 u24 24) u88 88),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,Z7705,(R u65 Z118 65)⟩,⟨Z969,(R (R Z4860 u36 36) u100 100),Z969,Z969⟩,⟨Z1944,(R (R Z5778 u36 36) u100 100),Z1944,Z1944⟩,⟨(R u124 Z2691 124),Z6898,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R u79 Z340 79),Z3810,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1277,(R Z5032 u76 76),Z1277,Z1277⟩,⟨Z2136,Z6070,Z2136,Z2136⟩,⟨(R Z2910 u88 88),(R (R Z7068 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4088 u76 76) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1470,(R (R Z5237 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2342,(R (R Z6390 u24 24) u88 88),Z2342,Z2342⟩,⟨Z3213,(R (R Z7318 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨Z720,(R (R Z4566 u36 36) u100 100),Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5614 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2509 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,(R (R (R Z7538 u24 24) u88 88) u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z179,Z3663,Z7750,Z179⟩,⟨Z1016,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1016,Z1016⟩,⟨Z2027,(R Z5803 u102 102),Z2027,Z2027⟩,⟨Z2753,(R (R Z6956 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z383,Z3848,Z383,Z383⟩,⟨(R u26 (R u18 Z1302 18) 26),Z5091,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2154,(R (R Z6115 u24 24) u88 88),Z2154,Z2154⟩,⟨(R Z2986 u60 60),Z7098,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u15 Z619 15),Z4168,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1499,(R (R Z5272 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2359,Z6495,Z2359,Z2359⟩,⟨(R u63 Z3238 63),(R (R Z7405 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4606 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1788 u36 36),Z5690,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2536 113),Z6744,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,(R (R Z7562 u24 24) u88 88),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3454,Z7567,(R u1 Z9 1)⟩,⟨(R u79 Z751 79),Z4634,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),(R (R Z5711 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2541,Z6768,Z2541,Z2541⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3672,Z7757,(R (R Z192 u76 76) u100 100)⟩,⟨Z1023,(R Z4925 u76 76),Z1023,Z1023⟩,⟨Z2033,(R Z5811 u102 102),Z2033,Z2033⟩,⟨(R Z2776 u22 22),Z6967,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z397,Z3868,Z397,Z397⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R Z5117 u36 36) u100 100),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2171,Z6132,Z2171,Z2171⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7106 u122 122),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4202,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u26 Z1506 26),(R Z5278 u102 102),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2364,Z6512,Z2364,Z2364⟩,⟨(R u127 Z3249 127),Z7437,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R Z7632 u122 122),(R u65 Z34 65)⟩,⟨(R u15 Z768 15),(R Z4740 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1912,Z5737,Z1912,Z1912⟩,⟨(R u49 Z2597 49),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3727,Z7815,(R u65 Z238 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4988 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5863,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2840 127),(R Z6991 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3943,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R (R Z5150 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2235,Z6272,Z2235,Z2235⟩,⟨(R u124 (R (R Z3123 u108 108) u122 122) 124),Z7137,(R u124 (R (R Z3123 u108 108) u122 122) 124),(R u124 (R (R Z3123 u108 108) u122 122) 124)⟩⟩,⟨⟨Z689,Z4446,Z689,Z689⟩,⟨(R Z1549 u90 90),(R (R Z5444 u36 36) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2390,(R Z6568 u122 122),Z2390,Z2390⟩,⟨(R u63 Z3267 63),(R (R Z7505 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R Z7677 u122 122),(R u65 Z70 65)⟩,⟨(R Z941 u17 17),(R (R Z4828 u36 36) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1933,(R (R Z5764 u36 36) u100 100),Z1933,Z1933⟩,⟨Z2647,(R Z6882 u122 122),Z2647,Z2647⟩⟩,⟨⟨(R u86 Z287 86),Z3762,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1174,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1174,Z1174⟩,⟨Z2116,Z6007,Z2116,Z2116⟩,⟨Z2886,Z7020,Z2886,Z2886⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4030,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1411,Z5175,Z1411,Z1411⟩,⟨Z2317,(R (R Z6367 u24 24) u88 88),Z2317,Z2317⟩,⟨Z3175,(R Z7172 u122 122),Z3175,Z3175⟩⟩,⟨⟨Z709,Z4530,Z709,Z709⟩,⟨Z1645,(R Z5478 u102 102),Z1645,Z1645⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6650 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,(R (R Z7524 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R Z7717 u122 122),(R u65 Z130 65)⟩,⟨Z978,(R (R Z4865 u36 36) u100 100),Z978,Z978⟩,⟨Z2002,(R (R Z5785 u36 36) u100 100),Z2002,Z2002⟩,⟨(R u49 Z2719 49),Z6929,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z353,Z3817,Z353,Z353⟩,⟨(R Z1286 u90 90),(R Z5044 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2142,Z6079,Z2142,Z2142⟩,⟨(R u49 Z2926 49),(R (R Z7086 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4110 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,Z5251,Z1481,Z1481⟩,⟨Z2348,(R (R (R Z6400 u24 24) u88 88) u122 122),Z2348,Z2348⟩,⟨(R Z3224 u122 122),Z7346,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4576 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1735 u36 36),(R Z5654 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2525 113),Z6728,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,(R (R (R Z7545 u24 24) u88 88) u122 122),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R Z7577 u122 122),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),Z4654,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1871,(R (R Z5716 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6792 u122 122),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3686,(R Z7765 u122 122),(R u1 Z199 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4931 u76 76),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2040,Z5825,Z2040,Z2040⟩,⟨(R u86 Z2783 86),Z6972,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R Z403 u88 88),Z3876,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1356,Z5131,Z1356,Z1356⟩,⟨(R (R Z2185 u108 108) u122 122),Z6140,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3056 127),Z7116,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4215 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1513 26),(R Z5284 u102 102),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2368,(R Z6532 u122 122),Z2368,Z2368⟩,⟨(R u127 Z3253 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3510,(R Z7642 u122 122),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z792 79),Z4757,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1919 u102 102),Z5747,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2609 49),Z6826,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z249,Z3738,(R Z7832 u122 122),Z249⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5001 u76 76),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5955,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z2849 127),Z6997,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3978,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1392,(R (R Z5154 u36 36) u100 100),Z1392,Z1392⟩,⟨(R Z2240 u108 108),Z6323,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3128 63),Z7146,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z693,Z4466,Z693,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5460,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2397,Z6603,Z2397,Z2397⟩,⟨(R u63 Z3274 63),(R (R Z7510 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,(R Z7687 u122 122),(R u1 Z91 1)⟩,⟨Z951,(R Z4850 u102 102),Z951,Z951⟩,⟨Z1937,(R (R Z5769 u36 36) u100 100),Z1937,Z1937⟩,⟨(R (R Z2671 u36 36) u60 60),Z6888,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩⟩,⟨⟨(R u15 Z308 15),Z3767,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R (R Z5022 u76 76) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2125,Z6031,Z2125,Z2125⟩,⟨Z2897,Z7032,Z2897,Z2897⟩⟩,⟨⟨(R Z510 u90 90),(R Z4054 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u124 Z1438 124),Z5180,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2327,(R (R Z6375 u24 24) u88 88),Z2327,Z2327⟩,⟨Z3196,(R (R Z7309 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z713,Z4550,Z713,Z713⟩,⟨(R Z1656 u88 88),(R (R Z5598 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2494,(R Z6672 u122 122),Z2494,Z2494⟩,⟨Z3323,(R (R Z7529 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z152,Z3642,(R Z7732 u122 122),Z152⟩,⟨(R u18 Z985 18),Z4889,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2007,(R Z5792 u102 102),Z2007,Z2007⟩,⟨(R u113 Z2733 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3829,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z5062,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R u44 Z2147 44),Z6094,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2953 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u44 Z574 44),Z4142,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1491,Z5261,Z1491,Z1491⟩,⟨Z2352,Z6422,Z2352,Z2352⟩,⟨(R Z3228 u122 122),Z7392,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4587 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5665 u36 36) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2529 113),Z6733,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3394,(R (R Z7550 u24 24) u88 88),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R Z7587 u122 122),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z4690,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1885,(R Z5720 u102 102),Z1885,Z1885⟩,⟨(R u49 Z2549 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3694,Z7774,(R u1 Z213 1)⟩,⟨(R u86 Z1057 86),(R Z4955 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2050,Z5849,Z2050,Z2050⟩,⟨(R u86 Z2797 86),Z6979,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u1 Z408 1),Z3880,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1364,(R Z5139 u102 102),Z1364,Z1364⟩,⟨Z2189,Z6155,Z2189,Z2189⟩,⟨(R u127 Z3063 127),(R Z7127 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4250,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1530,Z5295,Z1530,Z1530⟩,⟨Z2375,Z6543,Z2375,Z2375⟩,⟨(R u127 Z3257 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3525,Z7648,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4777,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1925,(R (R (R Z5755 u36 36) u100 100) u102 102),Z1925,Z1925⟩,⟨(R u113 Z2623 113),(R Z6838 u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3745,Z7849,(R Z271 u22 22)⟩,⟨Z1142,(R Z5008 u76 76),Z1142,Z1142⟩,⟨Z2104,(R (R Z5974 u24 24) u88 88),Z2104,Z2104⟩,⟨Z2859,Z7001,Z2859,Z2859⟩⟩,⟨⟨(R u26 Z471 26),Z4006,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1396 26),(R Z5159 u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u44 Z2255 44),(R (R Z6350 u24 24) u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3152 127),Z7154,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z697,Z4494,Z697,Z697⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5465 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2401,Z6622,Z2401,Z2401⟩,⟨(R u127 Z3294 127),(R (R Z7514 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z7694,(R u65 Z115 65)⟩,⟨Z965,Z4856,Z965,Z965⟩,⟨Z1941,(R (R Z5774 u36 36) u100 100),Z1941,Z1941⟩,⟨(R u124 Z2682 124),Z6893,(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1241 26),(R (R Z5026 u76 76) u102 102),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2133,Z6060,Z2133,Z2133⟩,⟨(R Z2907 u88 88),(R Z7036 u122 122),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4082 u36 36) u76 76) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1464,Z5189,Z1464,Z1464⟩,⟨Z2331,(R (R Z6386 u24 24) u88 88),Z2331,Z2331⟩,⟨Z3203,(R (R Z7313 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z717,(R (R Z4560 u36 36) u100 100),Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5610 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2503 u108 108),(R Z6712 u122 122),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3327,(R (R Z7535 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3649,Z7744,(R Z165 u36 36)⟩,⟨Z1004,(R Z4908 u76 76),Z1004,Z1004⟩,⟨Z2015,(R Z5799 u102 102),Z2015,Z2015⟩,⟨(R u113 Z2744 113),(R (R Z6952 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3842,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z5068,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R u44 Z2151 44),Z6108,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2961 u122 122),Z7095,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4154 u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1495,(R (R Z5269 u36 36) u100 100),Z1495,Z1495⟩,⟨Z2356,(R Z6448 u122 122),Z2356,Z2356⟩,⟨(R u63 Z3234 63),(R (R Z7400 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4596 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R Z5673 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2533 113),Z6737,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,(R (R Z7555 u24 24) u88 88),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3493,(R Z7617 u122 122),(R u65 Z29 65)⟩,⟨(R u15 Z764 15),Z4710,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1894,Z5725,Z1894,Z1894⟩,⟨(R u113 Z2570 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3703,Z7801,(R u65 Z227 65)⟩,⟨(R u86 Z1110 86),(R Z4965 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2065,Z5856,Z2065,Z2065⟩,⟨(R u63 Z2815 63),Z6984,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,Z5145,Z1371,Z1371⟩,⟨(R u44 Z2198 44),(R (R Z6238 u24 24) u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 (R Z3119 u122 122) 124),Z7133,(R u124 (R Z3119 u122 122) 124),(R u124 (R Z3119 u122 122) 124)⟩⟩,⟨⟨Z671,Z4426,Z671,Z671⟩,⟨(R u86 Z1540 86),Z5307,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2381,Z6555,Z2381,Z2381⟩,⟨(R u127 Z3261 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3543,Z7660,(R u65 Z63 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z4803 u36 36) u100 100),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1929,(R (R (R Z5760 u36 36) u100 100) u102 102),Z1929,Z1929⟩,⟨(R u113 Z2634 113),(R Z6847 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3758,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1155,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1155,Z1155⟩,⟨Z2110,Z5988,Z2110,Z2110⟩,⟨(R Z2882 u24 24),Z7014,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u26 Z478 26),Z4018,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1402,(R Z5164 u102 102),Z1402,Z1402⟩,⟨Z2295,(R (R Z6358 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u127 Z3163 127),Z7159,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z705,(R (R Z4514 u36 36) u100 100),Z705,Z705⟩,⟨Z1629,(R Z5474 u102 102),Z1629,Z1629⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6631,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3298 127),(R (R Z7520 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,Z7708,(R u65 Z126 65)⟩,⟨Z970,(R (R Z4861 u36 36) u100 100),Z970,Z970⟩,⟨Z1948,(R (R Z5779 u36 36) u100 100),Z1948,Z1948⟩,⟨(R Z2696 u100 100),Z6899,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u79 Z341 79),Z3811,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1280,(R Z5033 u76 76),Z1280,Z1280⟩,⟨(R u44 Z2137 44),Z6071,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2911 u88 88),(R (R Z7082 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4090 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,(R Z5238 u102 102),Z1471,Z1471⟩,⟨Z2343,(R (R Z6391 u24 24) u88 88),Z2343,Z2343⟩,⟨Z3217,(R (R (R Z7319 u24 24) u88 88) u122 122),Z3217,Z3217⟩⟩,⟨⟨Z721,(R (R Z4568 u36 36) u100 100),Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5616 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2510 49),Z6719,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3359,(R (R Z7539 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3665,Z7751,(R Z188 u76 76)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4914 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2028,(R Z5806 u102 102),Z2028,Z2028⟩,⟨Z2755,(R (R Z6957 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨Z386,Z3849,Z386,Z386⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R Z5092 u36 36) u100 100),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2155,Z6119,Z2155,Z2155⟩,⟨Z3018,Z7099,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z620 15),Z4170,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1500,(R (R Z5273 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2360,Z6496,Z2360,Z2360⟩,⟨(R u63 Z3239 63),(R (R Z7407 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4610 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),Z5695,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2537 113),Z6746,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3436,(R (R (R Z7563 u24 24) u88 88) u122 122),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3455,Z7568,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z752 79),Z4638,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1814 u100 100),(R (R Z5712 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2542 49),Z6772,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3680,(R Z7758 u122 122),(R (R Z193 u76 76) u100 100)⟩,⟨Z1037,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1037,Z1037⟩,⟨Z2034,(R Z5813 u102 102),Z2034,Z2034⟩,⟨(R Z2777 u22 22),Z6968,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R Z400 u88 88),Z3873,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1311 26),Z5120,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2180,Z6135,Z2180,Z2180⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7108,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4206,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1507 26),(R Z5279 u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2365,Z6519,Z2365,Z2365⟩,⟨(R u127 Z3250 127),(R Z7488 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z7633,Z35⟩,⟨(R u79 Z786 79),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1913,Z5740,Z1913,Z1913⟩,⟨(R u49 Z2598 49),(R Z6817 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3729,(R Z7817 u122 122),(R u65 Z239 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z4991 u76 76),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5870,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z2841 127),Z6993,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3959,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,(R (R Z5151 u36 36) u100 100),Z1388,Z1388⟩,⟨(R Z2236 u108 108),(R Z6292 u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3124,Z7142,Z3124,Z3124⟩⟩,⟨⟨Z690,Z4450,Z690,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5447,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2393,Z6579,Z2393,Z2393⟩,⟨(R u63 Z3268 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3589,Z7683,(R Z87 u82 82)⟩,⟨Z948,Z4838,Z948,Z948⟩,⟨Z1934,(R (R Z5765 u36 36) u100 100),Z1934,Z1934⟩,⟨Z2660,(R Z6883 u122 122),Z2660,Z2660⟩⟩,⟨⟨(R u86 Z290 86),Z3763,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1176 u88 88),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2119,Z6008,Z2119,Z2119⟩,⟨Z2888,(R Z7021 u122 122),Z2888,Z2888⟩⟩,⟨⟨(R Z507 u76 76),Z4034,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1425,Z5177,Z1425,Z1425⟩,⟨Z2318,(R (R Z6371 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3177,(R (R Z7293 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z710,Z4534,Z710,Z710⟩,⟨(R Z1653 u88 88),Z5481,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2454,Z6659,Z2454,Z2454⟩,⟨Z3319,(R (R Z7525 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3637,Z7728,Z139⟩,⟨Z979,(R (R Z4867 u36 36) u100 100),Z979,Z979⟩,⟨Z2003,(R (R Z5787 u36 36) u100 100),Z2003,Z2003⟩,⟨(R u113 Z2727 113),(R Z6931 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z354,Z3823,Z354,Z354⟩,⟨Z1287,(R Z5048 u76 76),Z1287,Z1287⟩,⟨Z2144,Z6087,Z2144,Z2144⟩,⟨(R u49 Z2927 49),(R (R Z7087 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4118 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,Z5254,Z1482,Z1482⟩,⟨Z2349,Z6408,Z2349,Z2349⟩,⟨(R Z3225 u122 122),Z7350,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4578 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1736 u36 36),Z5656,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2526 113),Z6729,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,(R (R Z7546 u24 24) u88 88),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,Z7578,(R u65 Z22 65)⟩,⟨(R u79 Z757 79),Z4658,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1873,(R Z5717 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2546 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3688,Z7766,(R u1 Z200 1)⟩,⟨(R u86 Z1051 86),(R Z4933 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2044,Z5840,Z2044,Z2044⟩,⟨(R u86 Z2788 86),Z6974,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z404 u88 88),Z3877,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1357,Z5134,Z1357,Z1357⟩,⟨(R (R Z2186 u108 108) u122 122),Z6143,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3057 127),(R Z7117 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4218 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,Z5288,Z1516,Z1516⟩,⟨Z2369,Z6536,Z2369,Z2369⟩,⟨(R u127 Z3254 127),(R (R Z7493 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,Z7644,(R u1 Z39 1)⟩,⟨(R u79 Z793 79),(R (R Z4758 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1920 u102 102),Z5751,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2610 49),(R Z6828 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z258,Z3739,(R Z7839 u122 122),Z258⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R (R Z5002 u36 36) u76 76) u100 100),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2083,Z5959,Z2083,Z2083⟩,⟨(R u127 Z2850 127),Z6998,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z455,Z3982,Z455,Z455⟩,⟨Z1393,(R (R Z5156 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u44 Z2243 44),Z6335,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3136 63),Z7148,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z694,Z4470,Z694,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5461,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2398 u102 102),Z6604,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R (R Z7511 u24 24) u88 88) u122 122),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,Z7689,(R u1 Z92 1)⟩,⟨Z960,Z4852,Z960,Z960⟩,⟨Z1938,(R (R Z5770 u36 36) u100 100),Z1938,Z1938⟩,⟨(R (R Z2672 u36 36) u60 60),Z6890,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩⟩,⟨⟨(R u15 Z309 15),Z3769,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1181,(R (R Z5023 u76 76) u102 102),Z1181,Z1181⟩,⟨Z2128,(R (R Z6047 u24 24) u88 88),Z2128,Z2128⟩,⟨Z2899,(R Z7033 u122 122),Z2899,Z2899⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4055 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5183,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2328,(R (R Z6378 u24 24) u88 88),Z2328,Z2328⟩,⟨Z3199,(R (R Z7310 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z714,(R (R (R Z4554 u36 36) u100 100) u102 102),Z714,Z714⟩,⟨(R Z1657 u88 88),(R Z5599 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2495,Z6691,Z2495,Z2495⟩,⟨Z3324,(R (R (R Z7530 u24 24) u88 88) u122 122),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z158,Z3644,Z7733,Z158⟩,⟨(R u18 Z986 18),Z4890,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2009,(R Z5793 u102 102),Z2009,Z2009⟩,⟨(R u113 Z2738 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z375,Z3830,Z375,Z375⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R Z5063 u36 36) u100 100),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R u44 Z2148 44),Z6095,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2955 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u44 Z580 44),Z4146,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1492,Z5264,Z1492,Z1492⟩,⟨Z2353,Z6423,Z2353,Z2353⟩,⟨(R Z3229 u122 122),(R Z7396 u122 122),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4588 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5668 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2530 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,(R (R (R Z7551 u24 24) u88 88) u122 122),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,Z7590,(R u65 Z26 65)⟩,⟨(R u15 Z761 15),Z4694,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1886,(R Z5721 u102 102),Z1886,Z1886⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z6797 u24 24) u88 88),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3697,Z7791,(R u65 Z221 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2051 u36 36),Z5851,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R Z2800 u102 102),Z6980,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3881,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1366,Z5141,Z1366,Z1366⟩,⟨(R u44 Z2191 44),Z6159,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3106 124),Z7129,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4330 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1534 86),Z5297,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2377,Z6544,Z2377,Z2377⟩,⟨(R u127 Z3258 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,Z7649,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4780,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1926,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1926,Z1926⟩,⟨(R u113 Z2624 113),Z6842,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3746,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1151 u24 24),(R Z5009 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2107,(R (R Z5975 u24 24) u88 88),Z2107,Z2107⟩,⟨Z2865,Z7009,Z2865,Z2865⟩⟩,⟨⟨Z472,(R (R Z4010 u36 36) u100 100),Z472,Z472⟩,⟨(R u26 Z1397 26),(R Z5160 u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R Z6351 u24 24) u88 88),(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨(R u127 Z3153 127),Z7155,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z702,Z4498,Z702,Z702⟩,⟨Z1606,(R (R Z5466 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6623,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7515 u24 24) u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,Z7695,(R u65 Z116 65)⟩,⟨Z966,Z4858,Z966,Z966⟩,⟨Z1942,(R (R Z5775 u36 36) u100 100),Z1942,Z1942⟩,⟨(R u124 Z2684 124),Z6894,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R u79 Z334 79),Z3794,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1273,(R (R Z5028 u76 76) u102 102),Z1273,Z1273⟩,⟨Z2134,Z6063,Z2134,Z2134⟩,⟨(R Z2908 u88 88),(R (R Z7054 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1465,(R (R Z5212 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2339,(R (R Z6387 u24 24) u88 88),Z2339,Z2339⟩,⟨Z3211,(R (R Z7316 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z718,(R (R Z4562 u36 36) u100 100),Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5611 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2504,Z6713,Z2504,Z2504⟩,⟨Z3328,(R (R Z7536 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3651,Z7746,(R Z167 u36 36)⟩,⟨Z1005,(R Z4909 u76 76),Z1005,Z1005⟩,⟨Z2024,(R Z5801 u102 102),Z2024,Z2024⟩,⟨(R u113 Z2745 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3843,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u26 Z1300 26),Z5069,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u44 Z2152 44),Z6111,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u26 Z2972 26),Z7096,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z586,Z4158,Z586,Z586⟩,⟨Z1496,(R (R Z5270 u36 36) u100 100),Z1496,Z1496⟩,⟨Z2357,Z6462,Z2357,Z2357⟩,⟨(R u63 Z3235 63),(R (R Z7402 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4598 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1786 u36 36),(R Z5676 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2534 113),Z6738,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,(R (R (R Z7556 u24 24) u88 88) u122 122),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3495,(R Z7622 u122 122),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),Z4718,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1896,Z5732,Z1896,Z1896⟩,⟨(R u113 Z2573 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3706,Z7806,(R u65 Z232 65)⟩,⟨(R u86 Z1111 86),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2066,Z5857,Z2066,Z2066⟩,⟨(R u63 Z2826 63),Z6985,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,Z5147,Z1375,Z1375⟩,⟨Z2209,Z6252,Z2209,Z2209⟩,⟨(R u124 (R (R Z3120 u108 108) u122 122) 124),Z7134,(R u124 (R (R Z3120 u108 108) u122 122) 124),(R u124 (R (R Z3120 u108 108) u122 122) 124)⟩⟩,⟨⟨Z676,(R (R Z4430 u36 36) u100 100),Z676,Z676⟩,⟨(R u86 Z1541 86),Z5309,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2384,Z6559,Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R (R Z7502 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,Z7663,(R u65 Z65 65)⟩,⟨Z917,(R Z4804 u102 102),Z917,Z917⟩,⟨Z1930,(R (R Z5761 u36 36) u100 100),Z1930,Z1930⟩,⟨(R u113 Z2635 113),Z6866,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3759,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1167,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1167,Z1167⟩,⟨Z2112,Z5991,Z2112,Z2112⟩,⟨(R Z2883 u24 24),(R Z7015 u122 122),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z481,Z4022,Z481,Z481⟩,⟨(R u26 Z1405 26),Z5165,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2300,(R (R Z6359 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u127 Z3164 127),Z7168,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z706,(R Z4518 u102 102),Z706,Z706⟩,⟨(R Z1630 u24 24),(R Z5475 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6639,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3299 127),(R (R (R Z7521 u24 24) u88 88) u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,Z7710,(R u65 Z127 65)⟩,⟨(R u18 Z972 18),(R (R Z4862 u36 36) u100 100),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1977,(R (R Z5780 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2700,(R Z6900 u122 122),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z343 79),Z3813,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),(R Z5038 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2138 44),Z6072,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u49 Z2914 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4098 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1478,Z5243,Z1478,Z1478⟩,⟨Z2344,(R (R Z6395 u24 24) u88 88),Z2344,Z2344⟩,⟨Z3218,Z7332,Z3218,Z3218⟩⟩,⟨⟨Z722,(R (R Z4570 u36 36) u100 100),Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5621 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2514 49),Z6720,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3372,(R (R Z7542 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3666,Z7752,(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4917 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2029,(R Z5807 u102 102),Z2029,Z2029⟩,⟨Z2756,(R (R (R Z6958 u24 24) u88 88) u122 122),Z2756,Z2756⟩⟩,⟨⟨Z390,Z3854,Z390,Z390⟩,⟨(R u26 Z1304 26),Z5095,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2156,Z6120,Z2156,Z2156⟩,⟨(R u63 Z3030 63),Z7100,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4174,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1501 26),(R (R Z5274 u36 36) u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2361,Z6500,Z2361,Z2361⟩,⟨(R u63 Z3241 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4618 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2538 113),(R Z6747 u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,(R (R Z7564 u24 24) u88 88),Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36211 ok36211)
