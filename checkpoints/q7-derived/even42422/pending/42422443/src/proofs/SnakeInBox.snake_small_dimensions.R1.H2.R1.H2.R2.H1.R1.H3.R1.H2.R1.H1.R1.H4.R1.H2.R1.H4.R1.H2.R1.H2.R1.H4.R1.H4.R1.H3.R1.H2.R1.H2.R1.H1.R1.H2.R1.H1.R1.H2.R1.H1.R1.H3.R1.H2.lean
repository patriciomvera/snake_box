import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s21989 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95669054717996) (lf 90117) (lf 90117)) (node (lf 11342758024) (lf 7248535620) (lf 11342758024) (lf 11342758024)) (node (lf 137453853434066) (lf 115454224400420) (lf 137453853434066) (lf 137453853434066)) (lf 3227943)) (node (node (lf 11611119755) (lf 136355548954736) (lf 11611119755) (lf 11611119755)) (node (lf 1089971177395601554) (lf 801715503818375176) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16577781927) (lf 101159633616944) (lf 16577781927) (lf 16577781927)) (lf 3211625)) (node (node (lf 954848892909928580) (lf 81371108990996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001260109995) (lf 118756383457288) (lf 138001260109995) (lf 138001260109995)) (node (lf 139104664461525) (lf 101160036368440) (lf 139104664461525) (lf 139104664461525)) (lf 1335392)) (node (node (lf 1826971) (lf 6375899184) (lf 1826971) (lf 1826971)) (node (lf 16040714383) (lf 891794097059708948) (lf 16040714383) (lf 16040714383)) (node (lf 139105000128700) (lf 6980075594) (lf 139105000128700) (lf 139105000128700)) (lf 981901273039798296))) (node (node (node (lf 1597587) (lf 963864884700430380) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 1099000917913403462) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1826911) (lf 6980075556) (lf 1826911) (lf 1826911)) (lf 3506491)) (node (node (lf 5301723147) (lf 74773166424072) (lf 5301723147) (lf 5301723147)) (node (lf 3825508373) (lf 765686710423339016) (lf 3825508373) (lf 3825508373)) (node (lf 13429788193594314407980) (lf 6174572592) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3449251)) (node (node (lf 10330428900450345598984) (lf 6375899172) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107741) (lf 81371108507668) (lf 8389107741) (lf 8389107741)) (node (lf 16577880247) (lf 891816085010546748) (lf 16577880247) (lf 16577880247)) (lf 94567664025616)) (node (node (lf 319523) (lf 122610043469874) (lf 319523) (lf 319523)) (node (lf 133605361377491) (lf 828753594659684388) (lf 133605361377491) (lf 133605361377491)) (lf 2056383) (lf 95667980976156))) (node (node (node (lf 10134560903) (lf 113261912113206) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 14497079404) (lf 1433647) (lf 1433647)) (node (lf 1892581) (lf 118758396723238) (lf 1892581) (lf 1892581)) (lf 3260747)) (node (node (lf 10035244966473436872712) (lf 74773770788872) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 100617327796375) (lf 801715507442368520) (lf 100617327796375) (lf 100617327796375)) (node (lf 8855513644349823500462) (lf 14496399408) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 107213926793240)) (node (node (lf 1286173) (lf 14966161444) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 81371108605972) (lf 565315) (lf 565315)) (node (lf 1153058410315284696) (lf 1098981670956793916) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 954848888546885656)) (node (node (lf 100617059360903) (lf 122610043519032) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327135043605) (lf 4563796004) (lf 64327135043605) (lf 64327135043605)) (lf 141304157634800) (lf 1134992876326617116))) (node (node (node (lf 92918464454789) (lf 131955220676686) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695688745) (lf 666607514057605128) (lf 62125695688745) (lf 62125695688745)) (node (lf 7047258181) (lf 93465736675370) (lf 7047258181) (lf 7047258181)) (lf 3539287)) (node (node (lf 12013756563) (lf 860290892853379092) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 846751502910849032) (lf 66524279021593) (lf 66524279021593)) (node (lf 16846315731) (lf 97863783186482) (lf 16846315731) (lf 16846315731)) (lf 963877534184423468)) (node (node (lf 846764701413228692) (lf 1098983323579875366) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1035945575395639430) (lf 9002839851673342902292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250171) (lf 14496399428) (lf 16846250171) (lf 16846250171)) (lf 954857684640038936)) (node (node (lf 57727112241161) (lf 108864469516356) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311441748119) (lf 1098976173398310948) (lf 119311441748119) (lf 119311441748119)) (lf 3490073) (lf 113260972589096)))) (node (node (node (node (lf 1106053) (lf 102266124582956) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 134155384815684) (lf 1400875) (lf 1400875)) (node (lf 53332555817045) (lf 7248314404) (lf 53332555817045) (lf 53332555817045)) (lf 3359023)) (node (node (lf 1187973) (lf 9298140914424935563348) (lf 1187973) (lf 1187973)) (node (lf 3825623077) (lf 891787497707962376) (lf 3825623077) (lf 3825623077)) (node (lf 66528037642281) (lf 101161244229680) (lf 66528037642281) (lf 66528037642281)) (lf 3309933)) (node (node (lf 5838675991) (lf 91265840758820) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 74774039298056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117027414004498644) (lf 1098979471933341752) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 16644595832)) (node (node (lf 1564815) (lf 14966128688) (lf 1564815) (lf 1564815)) (node (lf 1974417) (lf 945837292588253204) (lf 1974417) (lf 1974417)) (node (lf 1007735) (lf 1098997070428012626) (lf 1007735) (lf 1007735)) (lf 1117012562409111576))) (node (node (node (lf 4630585349) (lf 8855256906177794457646) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 14966128714) (lf 26941055131685) (lf 26941055131685)) (node (lf 778319) (lf 134148204101668) (lf 778319) (lf 778319)) (lf 3227973)) (node (node (lf 11745239183) (lf 846751503112175624) (lf 11745239183) (lf 11745239183)) (node (lf 7852236837) (lf 846751500763267080) (lf 7852236837) (lf 7852236837)) (node (lf 7584211023) (lf 118760543928368) (lf 7584211023) (lf 7584211023)) (lf 3391869)) (node (node (lf 6107144219) (lf 122608834625572) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021021) (lf 765693305077186580) (lf 139100906021021) (lf 139100906021021)) (node (lf 2039929) (lf 103361341325372) (lf 2039929) (lf 2039929)) (lf 102264245534736)) (node (node (lf 1466531) (lf 122607492726834) (lf 1466531) (lf 1466531)) (node (lf 8929206032956583854226) (lf 91266444738596) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1958111) (lf 116558702215196))) (node (node (node (lf 13355835527) (lf 12214599734) (lf 13355835527) (lf 13355835527)) (node (lf 96218744414351) (lf 6980100188) (lf 96218744414351) (lf 96218744414351)) (node (lf 1876131) (lf 846770192460939306) (lf 1876131) (lf 1876131)) (lf 3457359)) (node (node (lf 10805715081) (lf 1098953083654496264) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925142) (lf 7305739390291907379208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13577380161132323242032) (lf 7248609328) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 13087506460)) (node (node (lf 10478164982626875818004) (lf 860285396503117862) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1630403) (lf 801722102096216084) (lf 1630403) (lf 1630403)) (node (lf 1153058410180837560) (lf 118760543928388) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 774711497837576216)) (node (node (lf 8486285992611741450374) (lf 1099000916973879352) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119311307530389) (lf 14495907876) (lf 119311307530389) (lf 119311307530389)) (lf 3285391) (lf 7600833269868454576168))) (node (node (node (lf 92368171745412) (lf 131955623329876) (lf 92368171745412) (lf 92368171745412)) (node (lf 62125695672337) (lf 6789068426640514777096) (lf 62125695672337) (lf 62125695672337)) (node (lf 7315693605) (lf 118758665191466) (lf 7315693605) (lf 7315693605)) (lf 3277149)) (node (node (lf 1220629) (lf 122605479165972) (lf 1220629) (lf 1220629)) (node (lf 136351858475176) (lf 118756383162376) (lf 136351858475176) (lf 136351858475176)) (node (lf 2007157) (lf 1098976173398507570) (lf 2007157) (lf 2007157)) (lf 1135014320024813612)) (node (node (lf 221207) (lf 105014769516586) (lf 221207) (lf 221207)) (node (lf 7047012361) (lf 846758100785922068) (lf 7047012361) (lf 7047012361)) (node (lf 68727329366109) (lf 134148203970628) (lf 68727329366109) (lf 68727329366109)) (lf 1116988373152940056)) (node (node (lf 31338833158153) (lf 6375948356) (lf 31338833158153) (lf 31338833158153)) (node (lf 9076798002144061571222) (lf 118759604289572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3440925) (lf 11275075624)))) (node (node (node (node (lf 1597573) (lf 119858310889516) (lf 1597573) (lf 1597573)) (node (lf 102816082665643) (lf 122610043633734) (lf 102816082665643) (lf 102816082665643)) (node (lf 51133398294557) (lf 108858631045156) (lf 51133398294557) (lf 51133398294557)) (lf 3244337)) (node (node (lf 11611119749) (lf 860268901815189512) (lf 11611119749) (lf 11611119749)) (node (lf 4094058517) (lf 74774038741000) (lf 4094058517) (lf 4094058517)) (node (lf 7315742795) (lf 103358656905264) (lf 7315742795) (lf 7315742795)) (lf 3457393)) (node (node (lf 12282159239) (lf 14965669924) (lf 12282159239) (lf 12282159239)) (node (lf 4094124077) (lf 828743699055018004) (lf 4094124077) (lf 4094124077)) (node (lf 8121147479) (lf 118759604437048) (lf 8121147479) (lf 8121147479)) (lf 774698303697911824)) (node (node (lf 2214830097) (lf 1004403883919212594) (lf 2214830097) (lf 2214830097)) (node (lf 102158438020456222141603906) (lf 118757188796436) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2105595) (lf 115455969525842) (lf 2105595) (lf 2105595)) (lf 92369446043676))) (node (node (node (lf 1122437) (lf 116559910174766) (lf 1122437) (lf 1122437)) (node (lf 59926403964965) (lf 115455097012306) (lf 59926403964965) (lf 59926403964965)) (node (lf 1585337444088922204) (lf 91266444820518) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3162439)) (node (node (lf 13892706439) (lf 1004411577682149384) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 74772965097480) (lf 31339772796967) (lf 31339772796967)) (node (lf 16175194343) (lf 14496120880) (lf 16175194343) (lf 16175194343)) (lf 3359103)) (node (node (lf 12550643867) (lf 14967046180) (lf 12550643867) (lf 12550643867)) (node (lf 138551150198940) (lf 846758097833033748) (lf 138551150198940) (lf 138551150198940)) (node (lf 13872528070710125199416) (lf 891816087292264508) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 119856431841296)) (node (node (lf 30239724216359) (lf 105015709040696) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327672045651) (lf 891806189405683748) (lf 64327672045651) (lf 64327672045651)) (lf 8658067569) (lf 136349911810076))) (node (node (node (lf 7305658333200028598407) (lf 8043708257722201391158) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664260774) (lf 134148203995228) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1990891) (lf 6936777505910978658346) (lf 1990891) (lf 1990891)) (lf 3277139)) (node (node (lf 5570207763) (lf 860278798225293332) (lf 5570207763) (lf 5570207763)) (node (lf 3825655849) (lf 828737104401334280) (lf 3825655849) (lf 3825655849)) (node (lf 7852679251) (lf 9002839868166017318962) (lf 7852679251) (lf 7852679251)) (lf 878297596391964716)) (node (node (lf 10478164998020239958036) (lf 860290894061338662) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 5839118407) (lf 801722104780570644) (lf 5839118407) (lf 5839118407)) (node (lf 8255135803) (lf 6979928132) (lf 8255135803) (lf 8255135803)) (lf 954855485616750616)) (node (node (lf 26940786663461) (lf 1004411581171810364) (lf 26940786663461) (lf 26940786663461)) (node (lf 118761551708308) (lf 134148203610148) (lf 118761551708308) (lf 118761551708308)) (lf 3440913) (lf 8855211866882985787432))) (node (node (node (lf 5033517067) (lf 136353804124246) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 972858892499451912) (lf 1466419) (lf 1466419)) (node (lf 1999077) (lf 846774590507466800) (lf 1999077) (lf 1999077)) (lf 3440993)) (node (node (lf 5704491029) (lf 118760074805268) (lf 5704491029) (lf 5704491029)) (node (lf 94905178124558541550600218) (lf 1098953083654275080) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389566549) (lf 1098976173398786098) (lf 8389566549) (lf 8389566549)) (lf 13087719478)) (node (node (lf 1319067) (lf 93465736896554) (lf 1319067) (lf 1319067)) (node (lf 12175328519692063694914) (lf 945837291111743508) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 114852675792889672658288700) (lf 108858899513414) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 14227767320)) (node (node (lf 57728186064937) (lf 14496292932) (lf 57728186064937) (lf 57728186064937)) (node (lf 136354006221012) (lf 103358656905252) (lf 136354006221012) (lf 136354006221012)) (lf 3408159) (lf 954855486422417448)))) (node (node (node (node (lf 1597575) (lf 138550008840236) (lf 1597575) (lf 1597575)) (node (lf 102816082649227) (lf 108858631249990) (lf 102816082649227) (lf 102816082649227)) (node (lf 68725987057693) (lf 115454895603748) (lf 68725987057693) (lf 68725987057693)) (lf 3506487)) (node (node (lf 774704907479498884) (lf 74773166325768) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 7852154901) (lf 972868788104249352) (lf 7852154901) (lf 7852154901)) (node (lf 16846250155) (lf 1098981670956531760) (lf 16846250155) (lf 16846250155)) (lf 3277173)) (node (node (lf 84626873552489231146975240) (lf 122607894986788) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570860077) (lf 945837291111481364) (lf 68723570860077) (lf 68723570860077)) (node (lf 16712130791) (lf 101162049830968) (lf 16712130791) (lf 16712130791)) (lf 92368640737296)) (node (node (lf 6509830161) (lf 122607492431922) (lf 6509830161) (lf 6509830161)) (node (lf 133605092925651) (lf 81371109064724) (lf 133605092925651) (lf 133605092925651)) (node (lf 2105535) (lf 134154915053672) (lf 2105535) (lf 2105535)) (lf 9150341751067296202780))) (node (node (node (lf 2617319431) (lf 131953073193006) (lf 2617319431) (lf 2617319431)) (node (lf 59927477755949) (lf 1098993770618060882) (lf 59927477755949) (lf 59927477755949)) (node (lf 1585337444088922144) (lf 846767996659007526) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3457353)) (node (node (lf 26939175854089) (lf 122610043125768) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107957911) (lf 801715505026449416) (lf 101717107957911) (lf 101717107957911)) (node (lf 16040943791) (lf 115455969345584) (lf 16040943791) (lf 16040943791)) (lf 10939924496)) (node (node (lf 12550627467) (lf 6980100132) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 945837291111579668) (lf 516143) (lf 516143)) (node (lf 141303956283609) (lf 118759873118268) (lf 141303956283609) (lf 141303956283609)) (lf 138548129792016)) (node (node (lf 96218610196615) (lf 1004411580903374904) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327135158293) (lf 93465736462372) (lf 64327135158293) (lf 64327135158293)) (lf 8657969249) (lf 8855392004271011168284))) (node (node (node (lf 1677860873) (lf 131953878499386) (lf 1677860873) (lf 1677860873)) (node (lf 26941189365801) (lf 134148204068959) (lf 26941189365801) (lf 26941189365801)) (node (lf 8929278100447367282850) (lf 846770195413827626) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424597)) (node (node (lf 12013707411) (lf 801722103908155412) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 846751501300236296) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443662547) (lf 9002857882564526833714) (lf 16443662547) (lf 16443662547)) (lf 13087637548)) (node (node (lf 10805813397) (lf 1004411579695415334) (lf 10805813397) (lf 10805813397)) (node (lf 118211393151111) (lf 828743700263141396) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980598971) (lf 115455969345604) (lf 16980598971) (lf 16980598971)) (lf 1080956277062172696)) (node (node (lf 26940786663433) (lf 122608163815484) (lf 26940786663433) (lf 26940786663433)) (node (lf 47834326425623) (lf 891810587452260388) (lf 47834326425623) (lf 47834326425623)) (lf 3375385) (lf 8855220874082240544808))) (node (node (node (lf 11476787339) (lf 138553095848026) (lf 11476787339) (lf 11476787339)) (node (lf 133602945163411) (lf 9002677715489687502856) (lf 133602945163411) (lf 133602945163411)) (node (lf 6912794663) (lf 97863514603568) (lf 6912794663) (lf 6912794663)) (lf 3539297)) (node (node (lf 85771907383428) (lf 105013293416468) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001394393267) (lf 9002902895471056437256) (lf 138001394393267) (lf 138001394393267)) (node (lf 139104664576213) (lf 846777891995222072) (lf 139104664576213) (lf 139104664576213)) (lf 14228676692)) (node (node (lf 1826977) (lf 122607492284464) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 81371108769812) (lf 1695823) (lf 1695823)) (node (lf 140754468946164) (lf 108858631225414) (lf 140754468946164) (lf 140754468946164)) (lf 16107044888)) (node (node (lf 89464347826477860678565896) (lf 12818645060) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 16644776150) (lf 103361072824356) (lf 16644776150) (lf 16644776150)) (lf 3227941) (lf 1080956277062631464))))) (node (node (node (node (node (lf 90119) (lf 783720899605282860) (lf 90119) (lf 90119)) (node (lf 101166412513416) (lf 14966161476) (lf 101166412513416) (lf 101166412513416)) (node (lf 122060489244826) (lf 14496071716) (lf 122060489244826) (lf 122060489244826)) (lf 3424553)) (node (node (lf 1286283) (lf 138554572243056) (lf 1286283) (lf 1286283)) (node (lf 1089973376418857106) (lf 828737101985251336) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15503777959) (lf 101160036270128) (lf 15503777959) (lf 15503777959)) (lf 3178861)) (node (node (lf 116558702747780) (lf 1098983322371915796) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001260044443) (lf 1098997065461956616) (lf 138001260044443) (lf 138001260044443)) (node (lf 9298276040563618513108) (lf 118759604387896) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1597536)) (node (node (lf 1237135) (lf 14965833776) (lf 1237135) (lf 1237135)) (node (lf 1071978770998018190) (lf 9002902902068126203924) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140754468896956) (lf 7248609354) (lf 140754468896956) (lf 140754468896956)) (lf 116554675683352))) (node (node (node (lf 7158066364012550996100) (lf 9298122878036193493036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 14496292938) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 794719) (lf 7248511012) (lf 794719) (lf 794719)) (lf 3350935)) (node (node (lf 5301985295) (lf 801715506838388744) (lf 5301985295) (lf 5301985295)) (node (lf 7852204069) (lf 765686710691774472) (lf 7852204069) (lf 7852204069)) (node (lf 13429788191944845590572) (lf 6979878960) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3506553)) (node (node (lf 10330428900450345582600) (lf 14965833764) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570745373) (lf 1098959680723779604) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781975) (lf 118759872823356) (lf 16577781975) (lf 16577781975)) (lf 95667175669776)) (node (node (lf 352291) (lf 105015306584114) (lf 352291) (lf 352291)) (node (lf 8929206034056162730178) (lf 846767993437601828) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 2023663) (lf 9150368772665060474908))) (node (node (node (lf 11208302727) (lf 116560447045686) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349415) (lf 14496399455) (lf 26941189349415) (lf 26941189349415)) (node (lf 1925349) (lf 1098997067475222566) (lf 1925349) (lf 1925349)) (lf 3342667)) (node (node (lf 1225005489071464456) (lf 122604674154504) (lf 1225005489071464456) (lf 1225005489071464456)) (node (lf 135801968418983) (lf 801715507710803976) (lf 135801968418983) (lf 135801968418983)) (node (lf 1974385) (lf 134154915053616) (lf 1974385) (lf 1974385)) (lf 1335320)) (node (node (lf 51129237069845) (lf 134153237332004) (lf 51129237069845) (lf 51129237069845)) (node (lf 581699) (lf 1098959680723877908) (lf 581699) (lf 581699)) (node (lf 1153058410315284664) (lf 103361341620284) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 981870486713761816)) (node (node (lf 127005875364007) (lf 105015709335608) (lf 127005875364007) (lf 127005875364007)) (node (lf 12544308438262509879316) (lf 108856349163556) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3162371) (lf 6715389554328785485864))) (node (node (node (lf 756683911430455428) (lf 136353267253326) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695688721) (lf 6272559592575707807752) (lf 62125695688721) (lf 62125695688721)) (node (lf 7047258149) (lf 891806191687614506) (lf 7047258149) (lf 7047258149)) (lf 3391835)) (node (node (lf 14161240211) (lf 1004406080929234964) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297257) (lf 846751503716155400) (lf 136901614297257) (lf 136901614297257)) (node (lf 16846315699) (lf 1098976173398458418) (lf 16846315699) (lf 16846315699)) (lf 94568939520044)) (node (node (lf 270363) (lf 1099000915765919782) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 846758098370002964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846119099) (lf 134154915053636) (lf 16846119099) (lf 16846119099)) (lf 1135001672419213336)) (node (node (lf 31339370061861) (lf 108858027065412) (lf 31339370061861) (lf 31339370061861)) (node (lf 135804250415303) (lf 846777889042399268) (lf 135804250415303) (lf 135804250415303)) (lf 3522841) (lf 116559507521576)))) (node (node (node (node (lf 1138821) (lf 113261241024556) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 108864469549126) (lf 32438747504683) (lf 32438747504683)) (node (lf 68725987057755) (lf 134148203773988) (lf 68725987057755) (lf 68725987057755)) (lf 3408175)) (node (node (lf 11611119761) (lf 1135023662652194900) (lf 11611119761) (lf 11611119761)) (node (lf 3825623061) (lf 74771757039624) (lf 3825623061) (lf 3825623061)) (node (lf 7584161833) (lf 101162049536048) (lf 7584161833) (lf 7584161833)) (lf 3342701)) (node (node (lf 5838921751) (lf 122606686879780) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 1098953083654569992) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135041812513980628) (lf 972886383511781432) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 16912769148)) (node (node (lf 1826959) (lf 7248535600) (lf 1826959) (lf 1826959)) (node (lf 16107815056) (lf 9002956945263654748180) (lf 16107815056) (lf 16107815056)) (node (lf 1007727) (lf 115455700992082) (lf 1007727) (lf 1007727)) (lf 1135026961187029016))) (node (node (node (lf 2483200005) (lf 102266258800686) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350187) (lf 7248535626) (lf 33538393350187) (lf 33538393350187)) (node (lf 1827035) (lf 6936741474914936373286) (lf 1827035) (lf 1827035)) (lf 3260741)) (node (node (lf 11745222795) (lf 105012487815176) (lf 11745222795) (lf 11745222795)) (node (lf 7852236821) (lf 74771354484744) (lf 7852236821) (lf 7852236821)) (node (lf 7584210991) (lf 108858631045168) (lf 7584210991) (lf 7584210991)) (lf 3416479)) (node (node (lf 6107389979) (lf 115461539381284) (lf 6107389979) (lf 6107389979)) (node (lf 139100905906333) (lf 765693307761541140) (lf 139100905906333) (lf 139100905906333)) (node (lf 13872528070710259515448) (lf 1098981670956597308) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 113259361976336)) (node (node (lf 3020234789) (lf 105015306715186) (lf 3020234789) (lf 3020234789)) (node (lf 8929206034056095482002) (lf 91266713174052) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1958079) (lf 119857237147676))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 14966128732) (lf 131403384971431) (lf 131403384971431)) (node (lf 1925351) (lf 118758664699946) (lf 1925351) (lf 1925351)) (lf 3490127)) (node (node (lf 1187977) (lf 105013292859412) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651826838) (lf 828737103193374728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13577380161132323209264) (lf 134148204068912) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 11275624488)) (node (node (lf 85837127663781805736280084) (lf 1004400584578973734) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 7305712375291212873748) (lf 1728707) (lf 1728707)) (node (lf 2056315) (lf 108857825738820) (lf 2056315) (lf 2056315)) (lf 819747494782369816)) (node (node (lf 8486322021408760414342) (lf 105015977476156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 134704470319253) (lf 6174408740) (lf 134704470319253) (lf 134704470319253)) (lf 3318163) (lf 7895981175048344272936))) (node (node (node (lf 92368641532038) (lf 136353669906516) (lf 92368641532038) (lf 92368641532038)) (node (lf 62125695639569) (lf 666607516205088776) (lf 62125695639569) (lf 62125695639569)) (node (lf 7852564549) (lf 1098997067743658026) (lf 7852564549) (lf 7852564549)) (lf 3318163)) (node (node (lf 1946361877) (lf 891794096455729172) (lf 1946361877) (lf 1946361877)) (node (lf 136351858475176) (lf 74772965261320) (lf 136351858475176) (lf 136351858475176)) (node (lf 68727597867093) (lf 118759202029618) (lf 68727597867093) (lf 68727597867093)) (lf 11678277678)) (node (node (lf 221199) (lf 122606955561002) (lf 221199) (lf 221199)) (node (lf 7046995977) (lf 846758101054357524) (lf 7046995977) (lf 7046995977)) (node (lf 68727329235005) (lf 7248609348) (lf 68727329235005) (lf 68727329235005)) (lf 12214255640)) (node (node (lf 57728185999397) (lf 14965882948) (lf 57728185999397) (lf 57728185999397)) (node (lf 9076798002144061472918) (lf 101162049536036) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490077) (lf 131952670539816)))) (node (node (node (node (lf 1138823) (lf 11543511084) (lf 1138823) (lf 1138823)) (node (lf 96218878664843) (lf 108858027245638) (lf 96218878664843) (lf 96218878664843)) (node (lf 68725718605853) (lf 108858899480612) (lf 68725718605853) (lf 68725718605853)) (lf 3424565)) (node (node (lf 1286277) (lf 666607518017028104) (lf 1286277) (lf 1286277)) (node (lf 7852236851) (lf 1098953083654012936) (lf 7852236851) (lf 7852236851)) (node (lf 7315742763) (lf 118759872757808) (lf 7315742763) (lf 7315742763)) (lf 3482023)) (node (node (lf 14429642887) (lf 105015306240036) (lf 14429642887) (lf 14429642887)) (node (lf 4094124061) (lf 846758097832935444) (lf 4094124061) (lf 4094124061)) (node (lf 8121147447) (lf 118759604584504) (lf 8121147447) (lf 8121147447)) (lf 9663873040)) (node (node (lf 6509830173) (lf 860290894866645042) (lf 6509830173) (lf 6509830173)) (node (lf 102157552558725185994768402) (lf 81370840530964) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105591) (lf 14496366684) (lf 2105591) (lf 2105591)) (lf 7822176177757792567324))) (node (node (node (lf 10000343173) (lf 117659421818926) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723179) (lf 115455701016658) (lf 59927477723179) (lf 59927477723179)) (node (lf 1585320401457348640) (lf 6936777503711955402790) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3211591)) (node (node (lf 13892968591) (lf 74773166637064) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 74773770403848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16175194319) (lf 118761349333040) (lf 16175194319) (lf 16175194319)) (lf 3383707)) (node (node (lf 14698127515) (lf 12818546724) (lf 14698127515) (lf 14698127515)) (node (lf 138551150084252) (lf 81368424251412) (lf 138551150084252) (lf 138551150084252)) (node (lf 136905775554777) (lf 891816087560699964) (lf 136905775554777) (lf 136905775554777)) (lf 9664462864)) (node (node (lf 88859811084653856798556166) (lf 101161445654584) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132995624981) (lf 118758664650788) (lf 51132995624981) (lf 51132995624981)) (lf 8658067553) (lf 138548935098396))) (node (node (node (lf 1122313) (lf 116560715481146) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 7248609375) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1925315) (lf 801734196724121642) (lf 1925315) (lf 1925315)) (lf 3293523)) (node (node (lf 5570453523) (lf 860280997248581652) (lf 5570453523) (lf 5570453523)) (node (lf 3825655833) (lf 828737105206640648) (lf 3825655833) (lf 3825655833)) (node (lf 7718199347) (lf 846774591044419634) (lf 7718199347) (lf 7718199347)) (lf 819749701120606252)) (node (node (lf 10537361557) (lf 91265841004582) (lf 10537361557) (lf 10537361557)) (node (lf 47834057990151) (lf 9002812830075578630164) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980599027) (lf 118761349333060) (lf 16980599027) (lf 16980599027)) (lf 963862685005709336)) (node (node (lf 31338833174565) (lf 118760075132988) (lf 31338833174565) (lf 31338833174565)) (node (lf 1098997070630109332) (lf 828760191729549348) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3457297) (lf 9150359772062875484200))) (node (node (node (lf 1171595) (lf 14630518874) (lf 1171595) (lf 1171595)) (node (lf 3959873587) (lf 666607517815701512) (lf 3959873587) (lf 3959873587)) (node (lf 1892455) (lf 97861098684464) (lf 1892455) (lf 1892455)) (lf 3473761)) (node (node (lf 83418980732527781374738436) (lf 118757188689940) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124557991190806554) (lf 972886380290555912) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 112434676557187077582389332) (lf 846777889579302968) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 12483584058)) (node (node (lf 1319063) (lf 1098983323848310826) (lf 1319063) (lf 1319063)) (node (lf 12175328513094792527882) (lf 118757188468756) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 114852675792886373586534460) (lf 118760544108614) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 14362001432)) (node (node (lf 57727649128457) (lf 14967046212) (lf 57727649128457) (lf 57727649128457)) (node (lf 14564376788) (lf 891816085010481188) (lf 14564376788) (lf 14564376788)) (lf 3490079) (lf 9298113868637915480104)))) (node (node (node (node (lf 1204363) (lf 927836087681400876) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 122608834904134) (lf 129205167055019) (lf 129205167055019)) (node (lf 68725718556701) (lf 14496366628) (lf 68725718556701) (lf 68725718556701)) (lf 3522871)) (node (node (lf 1171471) (lf 122604673597448) (lf 1171471) (lf 1171471)) (node (lf 4094107685) (lf 747672311913824264) (lf 4094107685) (lf 4094107685)) (node (lf 137454927306922) (lf 108856349327408) (lf 137454927306922) (lf 137454927306922)) (lf 3252619)) (node (node (lf 10330320810210796666888) (lf 105015977410596) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570860061) (lf 118757188206612) (lf 68723570860061) (lf 68723570860061)) (node (lf 16712130775) (lf 1098979471933538360) (lf 16712130775) (lf 16712130775)) (lf 756683908678221840)) (node (node (lf 10805813393) (lf 891817741525762098) (lf 10805813393) (lf 10805813393)) (node (lf 118211795902611) (lf 1098959680724336660) (lf 118211795902611) (lf 118211795902611)) (node (lf 2056439) (lf 7248609372) (lf 2056439) (lf 2056439)) (lf 9297915703657241051164))) (node (node (node (lf 4764803079) (lf 136351119769646) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723173) (lf 14496292956) (lf 59927477723173) (lf 59927477723173)) (node (lf 876645) (lf 9002857875967457067046) (lf 876645) (lf 876645)) (lf 3162443)) (node (node (lf 1224996691971784712) (lf 74773166784520) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135802102669491) (lf 7305712368694143107080) (lf 135802102669491) (lf 135802102669491)) (node (lf 16040911055) (lf 1098993765584617520) (lf 16040911055) (lf 16040911055)) (lf 13087408144)) (node (node (lf 14698111115) (lf 14966128676) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 118757188304916) (lf 1564859) (lf 1564859)) (node (lf 141303956283577) (lf 1098997068951617596) (lf 141303956283577) (lf 141303956283577)) (lf 756690501989793816)) (node (node (lf 127005338443943) (lf 122607895134264) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327672045637) (lf 97859890708516) (lf 64327672045637) (lf 64327672045637)) (lf 17249050873) (lf 9298113862040845713436))) (node (node (node (lf 2751602697) (lf 136351925076026) (lf 2751602697) (lf 2751602697)) (node (lf 26941189365777) (lf 134155384815720) (lf 26941189365777) (lf 26941189365777)) (node (lf 1876069) (lf 846770195682263082) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 14161191059) (lf 1004400583371014164) (lf 14161191059) (lf 14161191059)) (node (lf 3825541145) (lf 7305757404690416893960) (lf 3825541145) (lf 3825541145)) (node (lf 16443662515) (lf 891810587452407858) (lf 16443662515) (lf 16443662515)) (lf 927836092177694764)) (node (node (lf 103914654638229) (lf 122610043371558) (lf 103914654638229) (lf 103914654638229)) (node (lf 1035945575865442498) (lf 972878684514353172) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846315739) (lf 1098993765584617540) (lf 16846315739) (lf 16846315739)) (lf 1116985074618007576)) (node (node (lf 57727649128487) (lf 103361341546556) (lf 57727649128487) (lf 57727649128487)) (node (lf 12618104422856248672278) (lf 118759201587236) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3408153) (lf 100066832859176))) (node (node (node (lf 11476885643) (lf 16107044960) (lf 11476885643) (lf 11476885643)) (node (lf 133603213598867) (lf 747672307484622856) (lf 133603213598867) (lf 133603213598867)) (node (lf 16040911047) (lf 97863783039024) (lf 16040911047) (lf 16040911047)) (lf 3162467)) (node (node (lf 954848892909928580) (lf 81370840555540) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 74773770616840) (lf 103916399583387) (lf 103916399583387)) (node (lf 139104933028069) (lf 846777892263657528) (lf 139104933028069) (lf 139104933028069)) (lf 14362894422)) (node (node (lf 1269911) (lf 105015708942384) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339913230) (lf 1098959680724041748) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1153060609606975676) (lf 108858899660870) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 16643981336)) (node (node (lf 101716168335497) (lf 6980100164) (lf 101716168335497) (lf 101716168335497)) (node (lf 16644776148) (lf 103361341259812) (lf 16644776148) (lf 16644776148)) (lf 3309861) (lf 1116985074618466344))))) (node (node (node (node (node (lf 155659) (lf 100067101294636) (lf 155659) (lf 155659)) (node (lf 101166412513416) (lf 134153237332036) (lf 101166412513416) (lf 101166412513416)) (node (lf 1126021967331868826) (lf 6174572580) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3457321)) (node (node (lf 1417355) (lf 138555109113976) (lf 1417355) (lf 1417355)) (node (lf 8929061901273685835922) (lf 846751500763168776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108016365720617126) (lf 945857082320945200) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3195245)) (node (node (lf 1237015) (lf 1099000914557960212) (lf 1237015) (lf 1237015)) (node (lf 7010609527555859234970) (lf 74773770764296) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135043461982863588) (lf 101162049634360) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 16107724912)) (node (node (lf 1564823) (lf 108864469516336) (lf 1564823) (lf 1564823)) (node (lf 1974479) (lf 972892978165727252) (lf 1974479) (lf 1974479)) (node (lf 1056887) (lf 118761349414994) (lf 1056887) (lf 1056887)) (lf 1117009263874179096))) (node (node (node (lf 1409359877) (lf 9298239971626505338924) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 6376095818) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 778331) (lf 7248609316) (lf 778331) (lf 778331)) (lf 3547567)) (node (node (lf 9731956875) (lf 828737104602660872) (lf 9731956875) (lf 9731956875)) (node (lf 7852204053) (lf 801715503818473480) (lf 7852204053) (lf 7852204053)) (node (lf 13429788193594314358828) (lf 7248314416) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3187075)) (node (node (lf 1269787) (lf 108864469516324) (lf 1269787) (lf 1269787)) (node (lf 103916399599773) (lf 6936723450620822208532) (lf 103916399599773) (lf 103916399599773)) (node (lf 16577781943) (lf 103360267583548) (lf 16577781943) (lf 16577781943)) (lf 8855220860888101011472)) (node (node (lf 1368227) (lf 105015306682418) (lf 1368227) (lf 1368227)) (node (lf 8043744303020015894674) (lf 118758396182564) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023647) (lf 100066027552796))) (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (node (lf 26941189316623) (lf 134154915668084) (lf 26941189316623) (lf 26941189316623)) (node (lf 1990885) (lf 801734195516145706) (lf 1990885) (lf 1990885)) (lf 3359055)) (node (node (lf 9731956873) (lf 74774039224328) (lf 9731956873) (lf 9731956873)) (node (lf 7010591510958326464662) (lf 9002812823478508863496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 62129722695729) (lf 6980075568) (lf 62129722695729) (lf 62129722695729)) (lf 1597464)) (node (node (lf 51129505521685) (lf 134148203995172) (lf 51129505521685) (lf 51129505521685)) (node (lf 614467) (lf 6789203541226405904404) (lf 614467) (lf 614467)) (node (lf 1121531563521802424) (lf 1098981670956892220) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 85768349646872)) (node (node (lf 6715398561535624495238) (lf 101162049855544) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12544308438262509764628) (lf 4966449188) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3187075) (lf 6862963506918730334248))) (node (node (node (lf 79174032212100) (lf 138552290541646) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055115281) (lf 666607514862911496) (lf 26941055115281) (lf 26941055115281)) (node (lf 7852630117) (lf 891806191956049962) (lf 7852630117) (lf 7852630117)) (lf 3178845)) (node (node (lf 14161436819) (lf 105013293121556) (lf 14161436819) (lf 14161436819)) (node (lf 12416630952) (lf 846751503984590856) (lf 12416630952) (lf 12416630952)) (node (lf 16309182643) (lf 891810589734125618) (lf 16309182643) (lf 16309182643)) (lf 107213927219244)) (node (node (lf 270359) (lf 860285396771553322) (lf 270359) (lf 270359)) (node (lf 7047012421) (lf 972880883537641492) (lf 7047012421) (lf 7047012421)) (node (lf 9298289549712696230074) (lf 6980075588) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 11677319192)) (node (node (lf 26940786647049) (lf 122608834625604) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311441649815) (lf 101159633616932) (lf 119311441649815) (lf 119311441649815)) (lf 3375389) (lf 117659019165736)))) (node (node (node (node (lf 1204357) (lf 116559775957036) (lf 1204357) (lf 1204357)) (node (lf 25841543503883) (lf 945864779774967878) (lf 25841543503883) (lf 25841543503883)) (node (lf 53332555816989) (lf 118760543928356) (lf 53332555816989) (lf 53332555816989)) (lf 3178801)) (node (node (lf 1286289) (lf 1135026961187078234) (lf 1286289) (lf 1286289)) (node (lf 7852204083) (lf 118756382900232) (lf 7852204083) (lf 7852204083)) (node (lf 8121032745) (lf 101162317971504) (lf 8121032745) (lf 8121032745)) (lf 3285391)) (node (node (lf 12282159251) (lf 105014769303588) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 81367081975828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135043461982748884) (lf 891813887463702584) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 16913031292)) (node (node (lf 8191210140627507527822) (lf 134153237332016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728595) (lf 118757188665364) (lf 1728595) (lf 1728595)) (node (lf 974959) (lf 115455969427538) (lf 974959) (lf 974959)) (lf 138546787385368))) (node (node (node (lf 4630683653) (lf 8855274920576303972398) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416811) (lf 134148203995210) (lf 59926672416811) (lf 59926672416811)) (node (lf 1827031) (lf 828753594659766310) (lf 1827031) (lf 1827031)) (lf 3293509)) (node (node (lf 13892706443) (lf 74773166587912) (lf 13892706443) (lf 13892706443)) (node (lf 7852040213) (lf 891787497708060680) (lf 7852040213) (lf 7852040213)) (node (lf 7449731119) (lf 108858899480624) (lf 7449731119) (lf 7449731119)) (lf 3506557)) (node (node (lf 10537361555) (lf 14497079332) (lf 10537361555) (lf 10537361555)) (node (lf 103916332482716) (lf 801722100888240148) (lf 103916332482716) (lf 103916332482716)) (node (lf 13872496543863466164280) (lf 972886383780216892) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 116557896908816)) (node (node (lf 88255274378863047984037892) (lf 1099000916571226162) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1744981) (lf 93461709930532) (lf 1744981) (lf 1744981)) (lf 9445859000902036996286) (lf 10469769244))) (node (node (node (lf 13355901063) (lf 136351656640566) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971407) (lf 7248535644) (lf 131403384971407) (lf 131403384971407)) (node (lf 1990887) (lf 93465468076074) (lf 1990887) (lf 1990887)) (lf 3162451)) (node (node (lf 1319057) (lf 81370236092436) (lf 1319057) (lf 1319057)) (node (lf 9076653868811560468630) (lf 7748461248061741924360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17181843694) (lf 6936804531906789441586) (lf 17181843694) (lf 17181843694)) (lf 13087604776)) (node (node (lf 10478164998020239958042) (lf 860288695038050342) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11953940565910645915652) (lf 972875385979420692) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389615707) (lf 108858899480644) (lf 8389615707) (lf 8389615707)) (lf 11274616856)) (node (node (lf 8486322024707295297670) (lf 103360468910140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 134704738771093) (lf 6979715108) (lf 134704738771093) (lf 134704738771093)) (lf 3326211) (lf 8043555127638289121320))) (node (node (node (lf 92368641532036) (lf 14362083414) (lf 92368641532036) (lf 92368641532036)) (node (lf 11215841098488869093392) (lf 7305577260705321746440) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 7852564517) (lf 1098971775352274986) (lf 7852564517) (lf 7852564517)) (lf 3375457)) (node (node (lf 46731190542357) (lf 1004411578487455764) (lf 46731190542357) (lf 46731190542357)) (node (lf 16644513960) (lf 74773770567688) (lf 16644513960) (lf 16644513960)) (node (lf 8389599349) (lf 1098997068280528946) (lf 8389599349) (lf 8389599349)) (lf 13087653934)) (node (node (lf 188431) (lf 891817740988891178) (lf 188431) (lf 188431)) (node (lf 180326886850568) (lf 9002857866071852417044) (lf 180326886850568) (lf 180326886850568)) (node (lf 68726792364093) (lf 134148204068932) (lf 68726792364093) (lf 68726792364093)) (lf 12482723864)) (node (node (lf 57727112224777) (lf 115455096930372) (lf 57727112224777) (lf 57727112224777)) (node (lf 9076798001593970114710) (lf 101162317971492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522845) (lf 136350717116456)))) (node (node (node (node (lf 1204359) (lf 131952938975276) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 122608834805830) (lf 129204361732267) (lf 129204361732267)) (node (lf 68725987057749) (lf 1098987168514752548) (lf 68725987057749) (lf 68725987057749)) (lf 3359031)) (node (node (lf 1417349) (lf 1004384089891045384) (lf 1417349) (lf 1417349)) (node (lf 3422855189) (lf 747672308155727880) (lf 3422855189) (lf 3422855189)) (node (lf 7181262891) (lf 103361072824368) (lf 7181262891) (lf 7181262891)) (lf 3506545)) (node (node (lf 14429905047) (lf 122607492284452) (lf 14429905047) (lf 14429905047)) (node (lf 8389107771) (lf 81368424153108) (lf 8389107771) (lf 8389107771)) (node (lf 7986667575) (lf 118759604682808) (lf 7986667575) (lf 7986667575)) (lf 85771570872336)) (node (node (lf 2214797329) (lf 105015306387506) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020455122562727954) (lf 81371108966420) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2105583) (lf 134154915053660) (lf 2105583) (lf 2105583)) (lf 756690505747988508))) (node (node (node (lf 1220741) (lf 119858445107246) (lf 1220741) (lf 1220741)) (node (lf 33538393350181) (lf 122609640210514) (lf 33538393350181) (lf 33538393350181)) (node (lf 12987084341976450695200) (lf 6936804525309719674918) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3227975)) (node (node (lf 7600842263877932630150) (lf 945830694914506760) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407757334) (lf 74774038839304) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16175194287) (lf 115454895603760) (lf 16175194287) (lf 16175194287)) (lf 3506559)) (node (node (lf 12550627475) (lf 6376095780) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 891794094777827348) (lf 516155) (lf 516155)) (node (lf 136905775554745) (lf 103361072939068) (lf 136905775554745) (lf 136905775554745)) (lf 131951059927056)) (node (node (lf 88859811120682653817520134) (lf 122607895085112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135158341) (lf 93464662720548) (lf 64327135158341) (lf 64327135158341)) (lf 8658034801) (lf 8043735265026314502172))) (node (node (node (lf 1677795333) (lf 119859250413626) (lf 1677795333) (lf 1677795333)) (node (lf 1071961176664227982) (lf 14966161512) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1990851) (lf 828755794891046954) (lf 1990851) (lf 1990851)) (lf 3342675)) (node (node (lf 10134659219) (lf 105013292957716) (lf 10134659219) (lf 10134659219)) (node (lf 8120639543) (lf 828737105475076104) (lf 8120639543) (lf 8120639543)) (node (lf 16577896691) (lf 972880885550907442) (lf 16577896691) (lf 16577896691)) (lf 878301994438541356)) (node (node (lf 103914386186389) (lf 122606687125542) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217821735768159698950) (lf 6936804515414115024916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980599019) (lf 115454895603780) (lf 16980599019) (lf 16980599019)) (lf 981877083783626776)) (node (node (lf 22542605918217) (lf 118759873044540) (lf 22542605918217) (lf 22542605918217)) (node (lf 134154714497172) (lf 846774590507466788) (lf 134154714497172) (lf 134154714497172)) (lf 3522833) (lf 9297933724652820332584))) (node (node (node (lf 1269899) (lf 131956025983066) (lf 1269899) (lf 1269899)) (node (lf 102816619585683) (lf 666607518621007880) (lf 102816619585683) (lf 102816619585683)) (node (lf 7047274567) (lf 118759201587248) (lf 7047274567) (lf 7047274567)) (lf 3490145)) (node (node (lf 117108525670547) (lf 105013293318164) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399648939) (lf 891787499184635912) (lf 103916399648939) (lf 103916399648939)) (node (lf 139104933028083) (lf 7305757431078695960632) (lf 139104933028083) (lf 139104933028083)) (lf 13087752250)) (node (node (lf 1319055) (lf 1098971775352168490) (lf 1319055) (lf 1319055)) (node (lf 12175328519691862294538) (lf 81370035027988) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139105067245757) (lf 118760544206918) (lf 139105067245757) (lf 139105067245757)) (lf 14630469656)) (node (node (lf 57728185999369) (lf 6376095812) (lf 57728185999369) (lf 57728185999369)) (node (lf 136354006221012) (lf 118759872757796) (lf 136354006221012) (lf 136354006221012)) (lf 3178789) (lf 8855419032465845207080)))) (node (node (node (node (lf 1597579) (lf 7896161321232462676012) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 108864469827654) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12839492374438441861204) (lf 14496399396) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3359035)) (node (node (lf 3154255887) (lf 1004393985495842824) (lf 3154255887) (lf 3154255887)) (node (lf 4094107669) (lf 747672312182259720) (lf 4094107669) (lf 4094107669)) (node (lf 68727060930605) (lf 115454224400432) (lf 68727060930605) (lf 68727060930605)) (lf 3375481)) (node (node (lf 10330428900450345598996) (lf 122608163455012) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4094009373) (lf 81370034765844) (lf 4094009373) (lf 4094009373)) (node (lf 16712130743) (lf 101162318364728) (lf 16712130743) (lf 16712130743)) (lf 8855193839290336739344)) (node (node (lf 10805805200) (lf 1004411580500721714) (lf 10805805200) (lf 10805805200)) (node (lf 133605361361107) (lf 1098959680724369428) (lf 133605361361107) (lf 133605361361107)) (node (lf 2056431) (lf 134148204068956) (lf 2056431) (lf 2056431)) (lf 94568469331996))) (node (node (node (lf 4765048839) (lf 138550143057966) (lf 4765048839) (lf 4765048839)) (node (lf 12684992683) (lf 14496366687) (lf 12684992683) (lf 12684992683)) (node (lf 876647) (lf 91266713419814) (lf 876647) (lf 876647)) (lf 3195211)) (node (node (lf 1225005488064806920) (lf 122604674056200) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 101717107859607) (lf 972875385174114312) (lf 101717107859607) (lf 101717107859607)) (node (lf 16040911023) (lf 14496268336) (lf 16040911023) (lf 16040911023)) (lf 107212852920344)) (node (node (lf 14698373275) (lf 12818677796) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 81370034864148) (lf 1564855) (lf 1564855)) (node (lf 136905641107641) (lf 103361073086524) (lf 136905641107641) (lf 136905641107641)) (lf 774704900767711256)) (node (node (lf 100616656707719) (lf 1004418177973239864) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132995510293) (lf 101158828245028) (lf 51132995510293) (lf 51132995510293)) (lf 17249050865) (lf 981870487116922908))) (node (node (node (lf 2751668233) (lf 138550948364346) (lf 2751668233) (lf 2751668233)) (node (lf 62125695688749) (lf 134148204101727) (lf 62125695688749) (lf 62125695688749)) (node (lf 7315726437) (lf 9002857878166480322602) (lf 7315726437) (lf 7315726437)) (lf 3424599)) (node (node (lf 12013723795) (lf 860288693830090772) (lf 12013723795) (lf 12013723795)) (node (lf 8120639529) (lf 846751501702889480) (lf 8120639529) (lf 8120639529)) (node (lf 16577880275) (lf 118759201734706) (lf 16577880275) (lf 16577880275)) (lf 927848737165393964)) (node (node (lf 12684894365) (lf 91266445205542) (lf 12684894365) (lf 12684894365)) (node (lf 963883583311200390) (lf 828743702276407316) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846315707) (lf 14496268356) (lf 16846315707) (lf 16846315707)) (lf 1134999473395925016)) (node (node (lf 31338833174537) (lf 1098981670956818492) (lf 31338833174537) (lf 31338833174537)) (node (lf 12618104422856248573974) (lf 97863514603556) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3424537) (lf 9150404808059149271080))) (node (node (node (lf 10537279627) (lf 16643981408) (lf 10537279627) (lf 10537279627)) (node (lf 837769598262853778) (lf 765686706262540296) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16040911015) (lf 1098976173398310960) (lf 16040911015) (lf 16040911015)) (lf 3228003)) (node (node (lf 116558702747794) (lf 122605479460884) (lf 116558702747794) (lf 116558702747794)) (node (lf 138001394393259) (lf 945830694713180168) (lf 138001394393259) (lf 138001394393259)) (node (lf 139104933028053) (lf 9002857885863061717048) (lf 139104933028053) (lf 139104933028053)) (lf 14631067738)) (node (node (lf 1269903) (lf 122608163455024) (lf 1269903) (lf 1269903)) (node (lf 16040714439) (lf 972886381095862292) (lf 16040714439) (lf 16040714439)) (node (lf 1153060609606975676) (lf 108858899759174) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 16912449560)) (node (node (lf 101166412513416) (lf 14966128708) (lf 101166412513416) (lf 101166412513416)) (node (lf 51133398278219) (lf 1098981670956531748) (lf 51133398278219) (lf 51133398278219)) (lf 3326245) (lf 1134999473396383784))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 819749696624312364) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12349415560) (lf 134148203995204) (lf 12349415560) (lf 12349415560)) (node (lf 137453853434010) (lf 6979878948) (lf 137453853434010) (lf 137453853434010)) (lf 3162411)) (node (node (lf 10537279621) (lf 981901273442500692) (lf 10537279621) (lf 10537279621)) (node (lf 4094107699) (lf 74771354386440) (lf 4094107699) (lf 4094107699)) (node (lf 8121098345) (lf 118759604289584) (lf 8121098345) (lf 8121098345)) (lf 3244397)) (node (node (lf 3691192343) (lf 105014500835364) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029098) (lf 1098953083654471688) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135043461982863572) (lf 101162318069816) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 16644333688)) (node (node (lf 1826967) (lf 108858027065392) (lf 1826967) (lf 1826967)) (node (lf 1695889) (lf 945837291782946836) (lf 1695889) (lf 1695889)) (node (lf 1056879) (lf 118761349546066) (lf 1056879) (lf 1056879)) (lf 119853210615832))) (node (node (node (lf 2483101701) (lf 100067235512366) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 6980100170) (lf 1417261) (lf 1417261)) (node (lf 778327) (lf 134148204068900) (lf 778327) (lf 778327)) (lf 3178821)) (node (node (lf 9731956871) (lf 1004403881100640264) (lf 9731956871) (lf 9731956871)) (node (lf 4093943829) (lf 828737101985349640) (lf 4093943829) (lf 4093943829)) (node (lf 1957999) (lf 134148203774000) (lf 1957999) (lf 1957999)) (lf 3219847)) (node (node (lf 3959660571) (lf 108858027065380) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021037) (lf 765693303735009300) (lf 139100906021037) (lf 139100906021037)) (node (lf 16577650871) (lf 103361072889916) (lf 16577650871) (lf 16577650871)) (lf 100065222246416)) (node (node (lf 1400995) (lf 97863514972210) (lf 1400995) (lf 1400995)) (node (lf 8929188018558074372242) (lf 91265639432228) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2023615) (lf 113260167282716))) (node (node (node (lf 11208351879) (lf 119858981978166) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 134155385634932) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1876163) (lf 828755793683021866) (lf 1876163) (lf 1876163)) (lf 3440975)) (node (node (lf 1187983) (lf 122604674187272) (lf 1187983) (lf 1187983)) (node (lf 9076653869361651925158) (lf 828737102790721544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13577380161132323242088) (lf 134148203970608) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 10940022812)) (node (node (lf 10478020867438799962132) (lf 134155384815652) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 680003) (lf 6936777493816350752788) (lf 680003) (lf 680003)) (node (lf 1153058410315055288) (lf 1098981670956924988) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 1134992876326060056)) (node (node (lf 8486322024707362447522) (lf 122607895380024) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 134704738771155) (lf 115454224236580) (lf 134704738771155) (lf 134704738771155)) (lf 3219847) (lf 94569274638376))) (node (node (node (lf 756683911430455428) (lf 14227865684) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695672361) (lf 6567707497755597504520) (lf 62125695672361) (lf 62125695672361)) (node (lf 7315693637) (lf 93465468289066) (lf 7315693637) (lf 7315693637)) (lf 3244381)) (node (node (lf 7748434236364146507923) (lf 81370236354580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513974) (lf 945830694041976840) (lf 16644513974) (lf 16644513974)) (node (lf 9224480056519836713138) (lf 9002902918560800620594) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1135001675037114412)) (node (node (lf 270351) (lf 1004403883382341674) (lf 270351) (lf 270351)) (node (lf 4765294601) (lf 846758099980615700) (lf 4765294601) (lf 4765294601)) (node (lf 2072701) (lf 7248511044) (lf 2072701) (lf 2072701)) (lf 927837185984806936)) (node (node (lf 57727649128485) (lf 12818399300) (lf 57727649128485) (lf 57727649128485)) (node (lf 9076798002144061571270) (lf 101160036270116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3391773) (lf 119858042454056)))) (node (node (node (node (lf 1335429) (lf 117659287601196) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 118760544133190) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 68725718605909) (lf 108857825738788) (lf 68725718605909) (lf 68725718605909)) (lf 3211569)) (node (node (lf 1417361) (lf 14966128703) (lf 1417361) (lf 1417361)) (node (lf 4094058533) (lf 74773770305544) (lf 4094058533) (lf 4094058533)) (node (lf 108807751488355205487820840) (lf 1098979471933243440) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3441009)) (node (node (lf 14429642899) (lf 12818186276) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 801722100888141844) (lf 1548349) (lf 1548349)) (node (lf 2023543) (lf 891813888269008952) (lf 2023543) (lf 2023543)) (lf 756683904919994384)) (node (node (lf 2214830105) (lf 134155384815664) (lf 2214830105) (lf 2214830105)) (node (lf 50033618231379) (lf 118757188763668) (lf 50033618231379) (lf 50033618231379)) (node (lf 115457138689183988937637950) (lf 1098993765584699474) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 6346436651858344083484))) (node (node (node (lf 4630814725) (lf 113261375242286) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898341) (lf 115461539463250) (lf 33538124898341) (lf 33538124898341)) (node (lf 1827023) (lf 118758396264486) (lf 1827023) (lf 1827023)) (lf 3342661)) (node (node (lf 11745222791) (lf 122604673859592) (lf 11745222791) (lf 11745222791)) (node (lf 11363716799950965997588) (lf 118756382998536) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 16175194347) (lf 1098987168514752560) (lf 16175194347) (lf 16175194347)) (lf 3539325)) (node (node (lf 10537361547) (lf 14496292900) (lf 10537361547) (lf 10537361547)) (node (lf 138551150198956) (lf 828743699055116308) (lf 138551150198956) (lf 138551150198956)) (node (lf 13872528070710259417144) (lf 891816086486958140) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 117657408552976)) (node (node (lf 1368103) (lf 1004406083345154104) (lf 1368103) (lf 1368103)) (node (lf 51132995625029) (lf 846770192460890148) (lf 51132995625029) (lf 51132995625029)) (lf 8658067577) (lf 131951865233436))) (node (node (node (lf 13356032135) (lf 138550679928886) (lf 13356032135) (lf 13356032135)) (node (lf 855780147877691534) (lf 134153237332060) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1892515) (lf 93465736511530) (lf 1892515) (lf 1892515)) (lf 3227987)) (node (node (lf 10805715081) (lf 122605478903828) (lf 10805715081) (lf 10805715081)) (node (lf 1515577) (lf 972878683709046792) (lf 1515577) (lf 1515577)) (node (lf 1990771) (lf 972878686527619122) (lf 1990771) (lf 1990771)) (lf 783720904101576748)) (node (node (lf 10478164998020038606868) (lf 1004403883113906214) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630279) (lf 801722104512135188) (lf 1630279) (lf 1630279)) (node (lf 8389615675) (lf 1098987168514752580) (lf 8389615675) (lf 8389615675)) (lf 927833887449874456)) (node (node (lf 1384489) (lf 122608163520572) (lf 1384489) (lf 1384489)) (node (lf 134154915848402) (lf 7248150564) (lf 134154915848402) (lf 134154915848402)) (lf 3375377) (lf 774711501327269928))) (node (node (node (lf 1138699) (lf 131955757547606) (lf 1138699) (lf 1138699)) (node (lf 11216124826914795126824) (lf 7748299118475156291592) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6778560549) (lf 828760191729549360) (lf 6778560549) (lf 6778560549)) (lf 3408225)) (node (node (lf 5704458261) (lf 945860935041040404) (lf 5704458261) (lf 5704458261)) (node (lf 94905178124558541550665754) (lf 74774039003144) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8121131093) (lf 1098976173398753330) (lf 8121131093) (lf 8121131093)) (lf 12215148598)) (node (node (lf 86441664369572614215221262) (lf 118760074985514) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 180326886834184) (lf 891794094777991188) (lf 180326886834184) (lf 180326886834184)) (node (lf 114852675792889672658419772) (lf 108858631077958) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 13825064984)) (node (node (lf 31339370061833) (lf 122609640030276) (lf 31339370061833) (lf 31339370061833)) (node (lf 136903762043093) (lf 1098979471933243428) (lf 136903762043093) (lf 136903762043093)) (lf 3359007) (lf 138549740404776)))) (node (node (node (node (lf 1335431) (lf 136350985551916) (lf 1335431) (lf 1335431)) (node (lf 129205167038635) (lf 108864469794886) (lf 129205167038635) (lf 129205167038635)) (node (lf 53332555767837) (lf 6979928100) (lf 53332555767837) (lf 53332555767837)) (lf 3424567)) (node (node (lf 1417373) (lf 105012487553032) (lf 1417373) (lf 1417373)) (node (lf 7852154917) (lf 6789149491433807593480) (lf 7852154917) (lf 7852154917)) (node (lf 16040943787) (lf 103361341259824) (lf 16040943787) (lf 16040943787)) (lf 3539313)) (node (node (lf 31337759285257) (lf 105015708942372) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064438813) (lf 891794094777729044) (lf 33539064438813) (lf 33539064438813)) (node (lf 16712130803) (lf 118759604715576) (lf 16712130803) (lf 16712130803)) (lf 6346436645261274316816)) (node (node (lf 6509830169) (lf 97862910771250) (lf 6509830169) (lf 6509830169)) (node (lf 120410953392339) (lf 1098959680724238356) (lf 120410953392339) (lf 120410953392339)) (node (lf 2105567) (lf 14496399464) (lf 2105567) (lf 2105567)) (lf 8855193845887406506012))) (node (node (node (lf 1105927) (lf 11677728814) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 115455969452114) (lf 59926672416805) (lf 59926672416805)) (node (lf 12987084341976450695200) (lf 828753597881057318) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3424585)) (node (node (lf 1187857) (lf 118756383383560) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 1098953083654111240) (lf 101717107957927) (lf 101717107957927)) (node (lf 16040943823) (lf 115455700910128) (lf 16040943823) (lf 16040943823)) (lf 878287698908119056)) (node (node (lf 14698111123) (lf 12818645028) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 81368826904596) (lf 516151) (lf 516151)) (node (lf 136905775325369) (lf 945859282820808764) (lf 136905775325369) (lf 136905775325369)) (lf 136349106503696)) (node (node (lf 100617059377319) (lf 891813887665029176) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734814781461) (lf 93465468026916) (lf 46734814781461) (lf 46734814781461)) (lf 8658034785) (lf 954848889352650780))) (node (node (node (lf 22541666230281) (lf 12483035194) (lf 22541666230281) (lf 22541666230281)) (node (lf 8781505959233624260750) (lf 134153237332072) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1990819) (lf 972878685990748202) (lf 1990819) (lf 1990819)) (lf 3391829)) (node (node (lf 10403094675) (lf 860285395295158292) (lf 10403094675) (lf 10403094675)) (node (lf 31339772715033) (lf 9002839845076273135624) (lf 31339772715033) (lf 31339772715033)) (node (lf 16846332147) (lf 846774593460338738) (lf 16846332147) (lf 16846332147)) (lf 11544059948)) (node (node (lf 12684861595) (lf 891803992060379174) (lf 12684861595) (lf 12684861595)) (node (lf 127008023109831) (lf 828743699860488212) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980599003) (lf 115455700910148) (lf 16980599003) (lf 16980599003)) (lf 92365419511832)) (node (node (lf 57727112241189) (lf 103360469106748) (lf 57727112241189) (lf 57727112241189)) (node (lf 134154915848340) (lf 97861098684452) (lf 134154915848340) (lf 134154915848340)) (lf 3326229) (lf 95668786282536))) (node (node (node (lf 1400971) (lf 136354072559706) (lf 1400971) (lf 1400971)) (node (lf 133603213631667) (lf 666607518889443336) (lf 133603213631667) (lf 133603213631667)) (node (lf 7047274535) (lf 97862709297200) (lf 7047274535) (lf 7047274535)) (lf 3514795)) (node (node (lf 117108525670533) (lf 81370236551188) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399648923) (lf 891787500258377736) (lf 103916399648923) (lf 103916399648923)) (node (lf 136905641320661) (lf 972880885953560632) (lf 136905641320661) (lf 136905641320661)) (lf 13826023502)) (node (node (lf 1564833) (lf 105015306240048) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385788735498) (lf 81370840334356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 141304224719037) (lf 118760544239686) (lf 141304224719037) (lf 141304224719037)) (lf 786456)) (node (node (lf 89464347826477860678582280) (lf 14966030404) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 136354006221012) (lf 103360267517988) (lf 136354006221012) (lf 136354006221012)) (lf 3195173) (lf 9150566937645734903848)))) (node (node (node (node (lf 1335443) (lf 8043735273822407524396) (lf 1335443) (lf 1335443)) (node (lf 8633913991695816810658) (lf 108858899685446) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12839366271999406669852) (lf 134154915053604) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3391803)) (node (node (lf 5301739535) (lf 105012487651336) (lf 5301739535) (lf 5301739535)) (node (lf 7852236857) (lf 6789167505832317108232) (lf 7852236857) (lf 7852236857)) (node (lf 13429734148749317144620) (lf 14496071728) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3424633)) (node (node (lf 10330428896601853558792) (lf 12818350116) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8389107757) (lf 81370840072212) (lf 8389107757) (lf 8389107757)) (node (lf 16577880279) (lf 1098979471933636664) (lf 16577880279) (lf 16577880279)) (lf 9297915697060171284496)) (node (node (lf 303139) (lf 118760075051058) (lf 303139) (lf 303139)) (node (lf 120410819158163) (lf 91262686642212) (lf 120410819158163) (lf 120410819158163)) (node (lf 2056415) (lf 134148204101736) (lf 2056415) (lf 2056415)) (lf 7822194192156302082076))) (node (node (node (lf 9597689991) (lf 9150666020136072118318) (lf 9597689991) (lf 9597689991)) (node (lf 12617883818) (lf 14967046248) (lf 12617883818) (lf 12617883818)) (node (lf 106994141370981130044981282) (lf 891803992932794406) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244363)) (node (node (lf 1225005489071464462) (lf 105012488110088) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 135802102669479) (lf 801715506637062152) (lf 135802102669479) (lf 135802102669479)) (node (lf 16040714415) (lf 14496366640) (lf 16040714415) (lf 16040714415)) (lf 94568939094040)) (node (node (lf 8043618171440365453450) (lf 7248535588) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 81370840170516) (lf 1564847) (lf 1564847)) (node (lf 141303956054201) (lf 103361341521980) (lf 141303956054201) (lf 141303956054201)) (lf 10469212184)) (node (node (lf 127004935774343) (lf 118760075100216) (lf 127004935774343) (lf 127004935774343)) (node (lf 64327672045589) (lf 103358119936036) (lf 64327672045589) (lf 64327672045589)) (lf 17249018097) (lf 9298140883638609985564))) (node (node (node (lf 92918464454791) (lf 13825212494) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941189333009) (lf 134155384815724) (lf 26941189333009) (lf 26941189333009)) (node (lf 7852597349) (lf 93465468239914) (lf 7852597349) (lf 7852597349)) (lf 3473751)) (node (node (lf 14161207443) (lf 1004403881905946644) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 972880882732335112) (lf 8120639513) (lf 8120639513)) (node (lf 16577880243) (lf 97863514751026) (lf 16577880243) (lf 16577880243)) (lf 963864889196724268)) (node (node (lf 12684861589) (lf 122606687420454) (lf 12684861589) (lf 12684861589)) (node (lf 1035941177349128326) (lf 828743702544842772) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250203) (lf 14496366660) (lf 16846250203) (lf 16846250203)) (lf 11543085080)) (node (node (lf 57728185999399) (lf 1099000917242314812) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311441748167) (lf 97863783039012) (lf 119311441748167) (lf 119311441748167)) (lf 3473689) (lf 102265856147496))) (node (node (node (lf 1187979) (lf 16912449632) (lf 1187979) (lf 1187979)) (node (lf 1089973376620322978) (lf 74770012209160) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16577781959) (lf 846777889042399280) (lf 16577781959) (lf 16577781959)) (lf 3260771)) (node (node (lf 116558232961156) (lf 105013293449236) (lf 116558232961156) (lf 116558232961156)) (node (lf 102816351084699) (lf 118756383358984) (lf 102816351084699) (lf 102816351084699)) (node (lf 136905641205973) (lf 891813885987291192) (lf 136905641205973) (lf 136905641205973)) (lf 14631329882)) (node (node (lf 1564827) (lf 12818350128) (lf 1564827) (lf 1564827)) (node (lf 13893165199) (lf 891794096254402580) (lf 13893165199) (lf 13893165199)) (node (lf 140754468946108) (lf 1098987168515031110) (lf 140754468946108) (lf 140754468946108)) (lf 981897974504865816)) (node (node (lf 12349415590) (lf 12818677828) (lf 12349415590) (lf 12349415590)) (node (lf 104576584825608357357961242) (lf 108856349327396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162407) (lf 9298239969427482083368))))))
set_option maxRecDepth 524288 in
private def p21989 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ee34686988cd31a3433446678d36199a31fc69b0c7d184634d86108c1f1a9c30745e78d4a179a2e1c6a50b851936352864c8b1f1ad42c745f38d62163a21fc67f087d17be33e843e8bcf19ec21f416f8be605ba2e6c5ef02dd001e2e680068b87170c00344378326108c21b866f0d56179c093814b0d52153c2b8866d0d66187414c82ee85e70cd417942ef866a0bba178c33505e10ffe21283fe87b7109c1ed43dd884e0f721bdc42906f50dd61a2837486e30d141b84395868e0e52718c423086910c621184308867108c2194c0586763012081c42b0205306619d8c189be3120c6f84dff833237fa6fac4e51be9373e1a08dce8d0f01143434dcd835237326eec3351bb937862158de084a30cfc1284257867e095a1c1c42f070508760d3821c8443069c110421f834e087a200c42b080136ce0d48db2858f0cf416342cb867a0b2a166c33d05990c3619d830c860f0cec183430586760c120e5c1a50395071e0d281c6839b06940e64223834e088a13ec1a904f90a060d4828087570d2c1d543a586960e920e2c1a503890d861a4836087db10b41f643eb885a0faa1f4c42d07d10b1619e82c485930cf4164428583520a1213fc1a904fd0a0e0d48282844b069c112436386920d8a1afc34906bd0d6e1a4835a86bb0d241ae43a986960ea21f3c42d07cd10162158404880710ac20144078856101a711c3491c450e8e1a583a29b9710b46e54d138352344a6ebc33d1bad38be08e8e2d8ce2177635085dc9c57036c08045f18be205ba714c44d0a09180e35086028c2f1a8430b4e27808e0632712c4b50999120624085429c47013c24183629c4302bc05580229c3f09941338734874f0d2c1d34d55877235526f3c1930cf2052c2f6c6250bd930162ac83069803379c0a44b199632300458a83b3180910e621184389abf357c5c783bd1b25387625884af08b1386e338869f8d421a7a6c7c4230326105c21a4d69972e35a41db8d8e9c33164c2cd8578874f139407283a686130cec1844e17802a018a1d1c42b085a0e8a70ac48108fa16b2709c263107538461a580db074d30662ac83089633306458c83af163930661de83b71831376e2de8dda9c1f0d2c1d3430b86760c2a706c33b0ab20c2a705c5af09da15c212ac33f04a938261288d75897a12e422c4d499aea357c1b48d489aeb0dac1b38d749c0f166c2c885469c0b119c1a6462d8cd618b22ebc6230bad36d62418db49c0703c40a54e0189560ce4131809d048d37fe21185b9086d37f66f485bb0b5937ee1a4842f085a0d8a6fcc071041d37de13087229beb03941d542b3866e0aca6f9c349009202cc1b14df1856e36d213cc0231b7209e41644def885a36ec011812d0319182635986089bdb19bc6f5c6ab0bcd37a62aa855308b107260d281c89b6b06946da4de782d602fa6f2c5570afd378e2558261099537862ad839d080919d633b86749bbf00d46e080229bbb154409582ee9bb712bc2d64d1389ca0394140406f80de34522a4c03502be03e22a2c5490b261512685c3730bf133de32d86b30bb1333e1b58d0298af07b46d14b5b83ce08a46d14687888e11041af4683898a127a31dc491093d172e04c815302b206322e2c2fb03190de631483738d361a1a0d6c15d01920262037c06f17d2340c0178341033e345c22d8449088e110c220836506d6344c6858acf16b601141af83791a22172c1b98c571bb606b4113823b052a088c67b82f5199d0dce248807104620dcc6d1863b09161714341849e80df01bc6814ddb83ce321a2e5c5cb16b6344e6818d150892111c22089bf13820d941b58d0b159e01141af803306fe008c6e080cf00c9172e2fd85cb0c5a2fa4681802f0682116c1a683bd1a25375e2938115059101be688806f005e2fa2037c34108b61104037801d0026345c68a8be909220d946eb8d0b06be0de41b9863b0b8a17d43418da30916127a6ecc63b0d4a189a6ebc23100ee315a6eac013001601926e9c0130016374606580649b9f11ac01683c10699373627185630505372e293811507d137260c9816f086a17bc359866c9b8f178433b86a28d3b0f3407e44a582ea05cc12a85a30595128619b81070a260ad429786150d661a72081c557080903f6081800d01f901b603b809880d701b4004806a8877129421d84a09b8b370407c4dc38922128a6e0c0d701aa0632129c33f04a5160e21784bf070516062c085910b0536b60d48dac8d031a9431d46318b8a18c2303c6a50c0d194604c801b01f117262e486508b8f171c34046338b8e18ca127c33f049d17fe35285fe9b7f036c1e481009b7b19cc2e9c6930ba536ee0878113004536e6088810d004536de2ab8133080936d602781ca9b670364140450d80be018401145078a1a11142834db19b62213416887ec9b630b5416e87da9b5f36bc16f82d50ed536be42682d30ef521566d7885506222044204881290ab215c20488549b5f203418888529b5b036426d828095e70d941b58af29b570adc1734da3833e06b2668ccd11b4636ac5fe828919b13346668829f050e0a6c5f04da59b4a0a7c14d8bd09b570a341518bd49b531c1435d82630dd9369e5df829718e1368e6d18cd199a20a4c1548bd299a32fbc1478cd09b4b2ef41548c8e9b472f8c666829719f93686023804b03192eb601a8100846708cc11c823b1759) (q (ReplayFast.packedGroup 6 0xd944c24eed91a22494780897e93632494013802f051222ac4688eed1361279e49288bf08c627fc341849113cd270e1e38546917f234445f8eed138624941448efc917f22fc50b89f8924b249448f4f0b84b620e2784c4c510293c1e0218e9e93c30da44f0492591a23b944924f0584c61d9250bc8d11dca0dac1b38a169e0713647074dc38ad2370a505c49114153c0611382291dc225a277fc2d910093bf677589a49dc30cec19e833f043e3b8410e4efb81963a7a77cc1091d5e3bde6e3811c9deb098c4184ef3879a151a49bc4510a09249649b836512493bc626c80db0796383a777c009002a03fa776c1fb0be53bae19d833d067e3ba613f827d089a00540e64a0586760cf4502894d13293b9e03b82248ca7194c2fd4ee5867a0cfc771c483009e0732770c44b0026073276fc52907f53b661ef8ed5808a0d824b0c62d069918660228dd08bc318642f0811c850b0cec19e80e509ca0a12483c33b067e17da468c8d1120d254622e8682929b136c13f4949803603fa468ced512920a54147829711a225444b0894d02be3b4619d8ed101f9253676a894905123b644a64edd867a3b6e29e82e69db30cf417345f780ee087221ec5f70b8e17e41b98463046e131424f843d091d38461ef8e109daf036c07f4ed586760cf413f8e9509b6234415689609da70cf41724ed189fa0cc22f9c33d067e071602181c4866b0cd42a785f29d9f069c0d282509d9b16fc26644df89c6137a73fc0231c4239fa765c4f90a0235d2764c25304aa08540dd84588b27164c2d184cc8d53102c2a685b303261a8419086a88b0f027c32f865b0c9219b41bd85871d8538ee09e8e3a9d2316cc74840a7832e016473040a5814a029c01142ef824e153c1774ec78a4a0b32762c5b3081638c2734c1991cd13b0e0cc84389d83145408582b49c9f0c8c1058e4e9d7f10640a64ebd821214441ed4cab99560d9c65147f388321fca75dc1e9179919e633c8ebb17d607946454ebb83e607b45de4679954e2b4c0f38a828c3710e475b861b0cf13ae61e383ec9bbf01dc0d38dde9117104c208888a9b93064c094840d1b9238c2071c2d901c53ade16c81070a260ad275ac67108713ace08a83ec8e8f102c3a34eb1832e0482757c5110a55038e0838eaa81bf038c06f818c9d5b122c1b64eab8b6e391e0cb8e469d530cec098818c9d4f04c41854e6580b23992706ce9519a130661948e0c8c1704c460c45518aa2182a721c0af0382095271ac1991c6917a601880988bcb064407580591c86048a05cc127066a06440a385e90bca17742e680b902313a2e25f8e8a9d4b126411142f182d20bc2751c0eb031e052a750c5e10c313a7e0198064858b04341624219849e08646dc4e9d8d2e019213ac2751c413a6e32486729d3309cc6ee4e97882a065c7484e9581b209f2749c11507d53a4671886a98d5215c2747c3ab07a93a361a584029d1702cc12a460b8416380430582f09d130484743c16d018139ce0838e729d0b00cc0328e83802a03e2726ce4d0c8d187e2c985951cf9182e30f860a9d0300d404c4437883210da73fc21304a539ee0db8251049e168c73d4e7d836e095473dc183059539e61cb8dca9cef120c02783608d6302cc3584e75897e0e2a739c2d31c9139c6059838a9cbf064c0768e5f1b1d39be06c80fe9cdb110c22885089cd7197433846638cc619ba734c09f017d399e0438dee825f04b409780229ccb041c09045d58916016c2ea4e439c860302706c1311c19398e09680f502c1398621c8e5f9c5a048a72ec6730ba602fa72dc5930b3615fa72cc20b1891147e28f85ac89bf137c2d64247895a091a72bc04500c9395625f8e369ca716cc7184e51842208fa727c1270a9e0bc231cc6390ce5393632e83dc9c971ad42644e4983320164723c4391c5a0482722c24f04aa12e41114e438bba1742719c0591c66030a720c6090b9d38fe6dc82ca9c7b028c1bd4e3b8ac610122aec3510a2a042c1ee427b8aba04d413d830c9c7310a405185cc9c6f084412946af827a101a2f8cdeb0be117b62f686ae9c6b0304719c5d30ce610e2704c133080d381668584a29bf304f42b184069bef02a41294ddb8a0215e26e4cded02992d6e254835106f51ad634a84388d6700c434b806687ff04a42a6838f07fd1a5633a86948d6312fc12945d58182175426546ab8b9218aa354c67d0cdd1a9e6de80c08d4b07845e64697807e01040c645d58baa1a5a031c01300c51a862d984191c611a6e25a82508d33039427282828d27002400a81008b9700d42e54279867a09e2348c4231b911a3619f8e08886b16dc21a44a185b2128233bc5551bb519ae1358df686830d04702464b892a37e2252c177094906b601881ac8c4b118c5ad42478672091a107c1a3041d0dde1a28376856b0cdc15a41b5834206d20d9c1a103650d361a0834c86ab0d0c1aa4391868e0e421c9c3470725186e312861a8bc718942f145d58c4a17520b7c67702dd17ae33b85ea8c4719dc32545e18cee1782003c623000d17f631185fc8ca719ac329467f8d261a42324c6930c9118e634986388c0b1a4c30246598d421962309c6a10c251976350865c8c6f1a8431b467d8d561aa2331c6ab0cc5195e35586568c3f1aac30f45f38d6617ca2e6c6b30b99196e359865a8c8b1acc322461d8d66187230ac6b30c29) (ReplayFast.packedGroup 6 0x1e26216842f08ee11d43c3c9551c4627923c2c1e713051e06216842f12b6388c508467b806607ec49e44f3885a10bc4b18e2314410e962eb8a1482df16e472540d387fa034a0a2c4db01e7036414140a189b62392000c97301e628fc1e38a35149602844d28000814303cc4b98a3f079a23f4050842d07f214f44e3811711a2230a000c0f312e628fc1e688fd014210b41fc853d138e045c4618001030e1694215842f008a010c50d82cb06a20b4c4284001945227f40798973147e0f3447e8a4b078e28d406883ad07fa0e4c0008a5481e727f452d80f3075a05ba079c0f3005e24ea0a1ce1b0a5d03ce0a18a5b028a1344235834d0c5619ec27980f31495051652d842d085628d41a58df5135228fc0a283c907491dfe7178e308ec7065c3a1c11d0bba3ad2327cdd906810006248864f0b9218fc315837500020d023a0c0451bf505be1e083b502de23f22ebc42d085e1eea210c4db05050f66009809886a710b41f9416f874a28d20a2c29911f90286050816f149610ac3a18097028a1d8a0b7ca4b08561ddc2058774828b262452a8237127503ce2b48a54814324ec0a18a4b130a23f407982951352264c51a83b30f16028419484db04fe0cac3c081450f1a0b8c3c241459496261447e80f3052a26a44c98a35085613f44d28788828710b429489a281e7261407988fc8143261447e80a101e70ab452d40a1930a23f4015819f0f020b3c5258961111e1084215842f09d2295414a84691352264c51a834701a20ecc3a084fd1336286c1ec89fd069a189c31785d701e605140a189ab0f0e1dfc3c483530b6e14c42e186a3014205ba4d5c98511fa0a544d48993146a2694525474188561d024cdc42f085a13f41fc835d008a250a4c9c42d085624ca4c2c9851336264a4d2c3fd1451264e4c2893b14b600d407c80d9052e26a245fc02f117d26160af878a8f1b1d440d587608f17167c2cb89d90afa1e2c01a893b051e26a406c80ff079a28fa3c5c9d911fa0a9c49d47819326296c4c289c68e871d0c3c0878708321e2a3c0c40d08261e323a0c7810f0610343a049a387f228fa4c9c9c7132624ec15088fd13371a7451f4993938e264c4ec829b1275264e4e3815f132623f2123c0a3048d264e150893a930b0a8c49d4973885a0fcc51f496d8b7237fc34ac695099525960b2843892c310b43b94943947e22e41b589f2927b010c03443a5885a10ac1d243a389b20e8a1d2c0db074924ce1a58df48f7701141ae45738b6615ca3dac7bb08161ed2495c563027a0c2a48dc4911123119c4484917834a07fa3a3c423082a13ac21a8e1b0a551d0e3a187470e89244e2df8546921b00f40d9490392060a5c14c8a609207299c1568a8091ff155c20048f9889a072a47ac1f317a123be1fd851b07e500e623b80390365239617a828291c30adc0e548dd856e0a0246bc5271d65235619e81cf05c91aae355834c91a707446d148ab805e11bc1a6461985620a1430c8995052a239230cc61905620a1445588d311ae0ef44d148d391560a5447a83bb120623c476e828911b922ae46588ab11a6232c14a8964919708f448348ab88de00bc455834d0c5e17f446a823111fd22ae46582951355034e06988aa91ab11bc01785f31b46075c47c48cb84620a54237802f0be60d3431785fd1b46075c4d248ab89a60e5230cc2b1050a18644c9829511c1186615882850c311896142828f1329186614782a711ad128e24984a288db14f428342b1850a0ac423689171226246c14986248b4300c430c446d850a247c1588917067611b4196815f11aa232a236c2b1122e11b42d088cb005a22ac47745a186760cf40af83310b423b4417348d588da2354344833b11de241c197890d0ace24f42338493094608b448748ef8d120cec113823d127a24342338493012e0cc42b384a291ab00b4455c62d068224f2236c8ab125611b449948ab876a18964968edd128511b61de88cb125a00d40af8dbe88a30ff41ca42b19226114446585f305620cec19e833f050e246c0af832d047a24344878243104d11461458912850b0a14236891f06760cf419f827d1d2a09fc00d88cb08a2136c1128943121a18942d0832f115624cc2b4893c8b4316842cc85789157089c49e849312e61a2425146259286232c155891a88db0a14236846b123d11b6142833b067a25344a1428584e20a14237846d14090a16312896111560a14156896d14ad127e249849e91230d341bc849e850b0cec19e827f050a23bc4b68903076a2354228889111a600bc2f981d1045222fa4b9c62d1b9d22fe45f8da292db0cec19e894c92c30cec19e8e9491230cec19f8ee68c4b0cec19e8e95115618944b0836b1121258619d833d04fa249600a88d180623742312c8ab005e0a1419d833d067e0ab413e827f0036114426d822512e628e41db88bf0c4a263245fc9610bf522ae138833b067a3a5450282ad11c917ce4688eeb0be622fc4688ee513360d944ca46839a16127a2f9c9b1124a22fc23188d112da1a0c4c288ab0be6073c4bf8da30bf20dcc4f34985917e234477289e08d07285c4b689b1124a22fc23188d1143a1a0c6d181cf03ce17cc44f4683924a22fc23188d11dca17e41b98365130a282c3414a1d917e23447728365143925b649288bf11a23b941138ee11dda3bf4114836512d93bf645f88d11dca))) (q (ReplayFast.packedGroup 6 0x110c2208ee51496073c0fd861117521fd4608803d08f226141208601036518467728ec91496110c22084c5130a1fd460981fb175600f40e780b7048211dc300c6010c2209b2525ca4b098a3b82525ca4b18493b9622087d5098a2a3c77282011dce3bae6088367180d3b9e1be804f06bd3b963ea84c5151e3ace759875e9dc311c460d8ed18a7a0bb23eac7d518493b2673a8dfa904b30944128a909d7f2a34601836718192fb65f684c517d51f2e4058351101d1f263e587c88c7318e421c44c78b6a131a75dc025150d3ad617d807b1c891f2e1a887ca9d6701743e34eaf8b6e050a74bc2e10f8d3a4e03b824e9cff03ac3a14e6586a20f72730c7c704c2200272ec11d028f05a40a347d1891a1f42725c15f01f935361b4836b1a9938d6683836b15a919460af86509c67006c04c4dfb9002098c3904b4b811a0cca343c6871bf62d2a0a1c1430871384640b8dff85be1d7a3cfc0ef0f3d37ee6fd8bf9047216742ca857f103137ee5fc856d184137d61d68dd98a7a0fea6dbc5130a5d339e13287ea98af1c8413587c69847386c21c4ba785c21d7a263c513098e14bc347c69f0d1d2d36054824e96971a1c6124a558ce619fc263468788861a1c52a84c51e1208e41168be3175e01dc0f88221049607fc3f54a8191020b7c3bc4a558d0e110c52a8c0917f62fb411581f1177201dc110824b03fe1fac134836b0e32032c5484a5b863e20f252bc25d107529563438bed03e21f1c1038a4b8fea28fe6098365181128d640483151031238606e82808f8b042472346af808a0d7a343c4430d5e1f144708239045a2ebc03b8bf1044212fc1258687040123863e286af08862fec1158c09177201dc110824b11c11f163e286ae930b0e1c260493d86fa26923e2cf0918121f14470c20106ca1fd460947c583f61f12412c36918251a1e343836517e51e3e1c3824109811abe357878e8feb0df434347978886110452546af888616742ca857f0d5e08e41158bb900ee08841258bab03b628d441246af8b3a16542bf8bf717f613141168baf00ee22c4110824b1746076c51a87ff0f2e104c35787f4904b1fbc19187908fab30243e2c36b15211e3e2ce85950afe1f14470878f098a1f4441281db0ada2e9a3c7cbab1846076c51a87d50f1e10643e748e197f62e8c26281db0fa11f162ce85950afe11142218441127a1f1451f82b7130a23823e2c815091628d43ea87c506361e3a49ecbfb098a1f440f98a85006224f2525c24b0392004c1104a3f8b3a0c1c184824b00f6088251ac08d0fd61c6413487c694533b3c73f4a219aea3b2250ec1971cc1286e0ca8e3284f3115413c47478b5e1d1a21ec1e70879285e0c98ebe942b16cc74b4a0b832a399221bc315086d24560cc89148bcf10342f3445187661142445c40d11150ffe20883fe886b108c21a41bd822206f24b0c52712c12256013889485df0c6c17746a187923842325c1930d41068e0d1864a92bf10ac6db489d913a257a502c6f30e160c6c36349fd865e279e19981310619279633c81e303e22a3a4f0c5271d250ace28982b293b301dc039825293a338c474d837a939f0e5c4e3c133080926c615082a515250b5e02e82d71d6126ae2d1859d09ce38724d4c04d06b9269623d835e934716ac2d1842d02260fac4cec049031906f60de82ca933707bc0fa8eba933326645a6828f16352666153829117b526261dd83c1172511de23b81b29307260c14b82951705260e5a582ad19cd25ce4b98cef055a2d3a4b9c297052a2e6a44fc5f303aa074444f496b89be0a0a4b1c1a50692120c6f449619d6604541e383ea92b3105c5c6495592aa03c4075877092ab1cfc07787a8929f12dc22c491584c6027472e8dfe899312742d884c8916301dc11147898b2a16742bc47858b7615022f3c12909e5170e0c9814a89e7064c0a644d38b6e3aba267c2ad05322452228c0d108a100de01b88fd0f0d0eae0af8077047a3a021d1c4d907550d0e02180648077136c46e40378f12280c3c4892308c6067c1d189ef0f0a22743c3834309e622c4068802b129e368c2fa84cf12d627ac03885c3006e00ec46888ae899f00ac1d189ef129e368c2fa819f13d612442f384cf09a626644aa82a7139d255617a827f056e0a844da494f846e260a3dac7b50f6d1e163c48785124522c6458878c927716dc6e448b1879a0d4a44ec78706ca25523c4c3650f0f1e2444e836b085a10bc3c3485182be040606c810087470f1c1d14789819610bc1c587818b52165c266474182be3a02279c47308ee11d43c4889d0e822564428878d09e622c44c4867b129d13ce239847708ea1e2444e874110a21e344b1894f12e624ec27983cd0f01214623b84750f122274239895910a20a5415088b112c2253a4c4c28910a1261600a8280916310b421788b08f130dac3c4493b88ea1e3442882890536267449d89d092e70a8c42849638bae25644b0c1fb008623824a5c4fd066522c64ce8e2312952276216842f1162388c44e494f885a10bc4dc8e23129d1f3621587cd0f9e10343c74851885a10bc428495b80ee088249dc0d91217057c5d648e9856e09fa3c6c0010f1a23a247ec36513e523b604b8bac91cb006c080478d8f1a0d9447648c381b203e244ac46318ad223e2318da290a311dc23a890b1c4624a23c6c5d706d622523c5c09f1c69) (q (ReplayFast.packedGroup 6 0x170a62bc32118ad0f6e08583da8f7303ac07787b88f3f03ac3cf4dfb863a051e0cb84390cde37ac07581470e85379e6f38e309bdb06dc0ff471b832e065438d4bd983e607945ec497392e62f665ec8dfb184d36666f684f282a305446cc44c7890e131a6fdc299055a2f726efc36516f5360e2e980ba9ae339341bd4cf783fe06dc42546618212318467b81208cbf18046fd4649821e0ea22f1c10706a214541ee865f0cc219242f18b5b02ce04825becb7316fa0d945c74d6f97e60d945f84d4981de2872630c10918c1318e0bd82cc8c3716dc30d4c6186a214441ee461b832e186a62fc5b908712f664b98b1e9307260c5ec4bff840206dc17382069657204c3af81970ebe204c40288170b72186a574cd4915d1128624384a0954718046fd88148f1f2edc730881488b70c743d7421986d60da45ff41b38ef209743b2412d805e0d32030c78f089206cc0968c6108b608dc1148c5f154607ec5a6806100be02a42248447088616ac2ce85a9019201dc4588ddf0a1a04d40c6821901ba0c241738e9d16552a8e100824b08822a8a62fc44918c23b940964089811236e252ac48714a92c2628982d90a5d29562dc8a5508712bee070818c95e3204c2dc8e4688b7318406588150892116a550cac3040126161fd839707f1240e57882ad14d51e3e2218441130a31821aac47906a9116e0d9812d18c2110c220878f0402073c2218441130a1104773845b0496240c2628aa1004e368c2fa860715f6318c1b38c5e95f7068c6b783671aa12a865508afb0346181c2fa8da3005e2bb2481c45b12062bdc584836515dd240e0138da30bea181c6b881a3120535c66c183691ae131861c584bf0c02318440a4e45822a0b2a250c5b5094131866308ec89c3f00540324d779ac20d946bb4dbd8b6e30fa6becb091ad60d9c6be4d3f8b3a1654632c3290afd318673a8600987f066461ec439158b36f405d490d88f22432561c1b705cd2a765c7829519d529de07082748fb313fc2a0479781be0ea22e2c2d31c8d058e53b8295158504b609681b3035606cc30b812d176e387c0b187eb045208dc11a82670fd21e442dc80cd032602a422385ab0b3a16a403f80890b8a06bc3ec8e45043206343ed81051b761f9428a8dc908721f9c338865d07b60e3420245c5819611043cb8a9d0b8a30f41b38c3e8f2f11043cb8aa39dce29f6551890398c20d9c6324163845208dc11a8c5b0f2e30e40e887e90f2216742ca857f1a7e10643f74151920629e414a8ac4825b06cc3e38617102a07940f18e611026058c5a58a7d0152111c22085ab0b52066c03e808702ae0ca40c6812d02a1058e2038819011a058c3ce4e1f811a185a53ec79d0b7216742ca8ddb101a397c3af44078b3a16542bf41638642192c3378deb0b3a285c2f38125080e20420a8ca7d1c89053e0a7816302a105960158da2825b16ac2d48db91d520634722812d0382008a091c5b71439047e0918165023d31b60b4814a96572cac156829518da292c6784b2b973a2cac14b88b105ea2d4262bc4190c9637b40a846178c2e315c40a44378b6610da343c35f015e093a0d9c1b301961a1c70f81b29e1f09a43964f0d84d21cda38ecbd305322c420d9c71d040e06ca300c60104d209743914a579502097452b8f0b85be1d92784c7db05a61d3275fc7eb18230b843bc4a7d8096072a0d9c68703661c7430b8ebf176e185c22285a31e1236c453e82cb058e30445a64f0997ca2a0c1b58bea9d7f16542d18e9d0a8538d63f682671101347671a8d1c9d27099c24e87ee8e3b1c740658e929d3b13ec5a54bd9982a2c5c14c8bd89d271c7470f8686934701d44d14e1f9baa00c44d18dd50b5616a401881ad1d39339e02083ec983b25841fc46178c2e387c1348718976f339c12e82670fad1c7638e81b3183a110c220898508822edc1004c1d983a3a4c0d94ce799ce1faa75ac04f03913a4e53e87eb0ef201746f9ca7b03b62a3a60ec71d03661a1c60e826704ba1f5c53e844108e23afc2e2819b05da13ec1994c1d9da211c238ec71d03652ece60e822d17652ec660d84c518391c766f984410e3a08047738bb10c012ede7738bb18496209238ecdf31cea1c7253ec4410f2e3b9c412ca7d104a08b45db8369176137ce220826704ba09a438c872304023b9c1258825098a08b45db4a9181563a4a53eca91045a29f26ccc90315252be65818af39b320dac6b14ae996022bcc57447d982fa3ad4127472595f22c2c1b28af08e3b1f6438e82590e491f6612d82650fb1184602683e506c109d617b8282843309d40c1821884eb16ac2d485a3031a09d416642b3832e0aca300cf0b0e690ace28981070b6e0aca2e2c6010b8a1842673c2591071185e6738e1f0e390ace21c86710bba185c34f82b28c2312fc2d585a906c637cc009861085670acc08e82990a55180625f86008b8b12fc2d585a907ca269400980af0b893c065bb898917350abe07784ef055d3bf62468bea9ddb14f42384ee18b6e2fb60cb843887b300241ec41b3902a06cc5f64c1185ea04341414bed98222fb40ff8ee11dcb032c1034a3f947e3092770cdfb0ebe06dc609c2d3100930465f68bab8f8e0b6c3af4a4b85ea22c24d1c1570131194601a86508feb0de41a04611809a171672285c5049d18064d2835b002602bc4d18e4505f6093a0d9cec9016e) (ReplayFast.packedGroup 6 0x3c46400880b101e39344024ef7820e144c77b4ec98ce2177432c869f023e0f141b5852c92bf0e844af4dff82d237fc73fc38910291dfe16482c702220722374c5b30efd1b562d980eb083231b2369c6d50da638721cbc59d072e1002373c6e70dd211621f5c79f07d537fe39088171bfe1d7c4098169102a018473f86d70db23b2470e8f1f10313b2601c8f109cff00e40b488150966129c0cb8ea90cda1914338869f0b6e2004406880b013a03bc277837b143a0da42964e47862602e2717c0eb014d17b620d85ec8db716bc36d416982d21d7a36dc1931d2d09de029820682d305a40468e4682d3204c0b480390f3a16e4261878f1cfe16542d1827709fa09b4402857385c6150a13bc79d01d6065c2dc881908320c84718866f1bd6053a0b4c79d102616e440680ed082e363c3378deb0ae603f40a78039032e105c2dc8d8f0cde37ac0768169059e380c40482d3100a1b6436b88010ce2196473f80610b3a0a1c14f83c3071a38bc36d880b097612dc22c84f504ee2d4a36dc3390b72028c348812502521b6a717c03909861e3c2d181bd00c216ac2ce85a90b2a041408482c90596203c13b8e1511ae3b2422c4e03824e0c4c701457390261e7440680ed103216e46c7866f0cfa105c19084f1066603f42b984c516d105a62dc81499b1e19bc6f5841701da065c717816902911dfe0cb80ef082a1dfa78fc59d0b2a13e42bc4eff806a03e273fc813032e205c6ff8e7f032e3bfc3c44e7f902e20642768e7e9e3b06940d482c69e37125c4ad4eff89d239fe2da8e7e9c37386c296457d8b3a16542be4e9786423a5a764c4b7134931b60c78e310ce219bc2ee8deb18da047274bc41909da382e7058e309cff10e4338869f090e14b2723c4c31d9138b616c82b2929f12ec4a74039807212d440a41238b46048a5ecc41701da10cc5adce2d02352cae091860d08b1271e190879c87332e442628b8e85e70e744e3427181de13bc77b4209836e04546e584e5059900e640980390ebd048e1f7839880730184372803902460824138808d0f3909c62dc826d820e065c1698e7e8413065c62f873d097e168c36c8d750cda191430e86710cba202c40281b705c61f2c5a682cb058e203c104810504e209dc5ad8e65101205ac2c482f280731d7c03086e5102e12fc40584bd016e090409181cf0972168c0cb8ea90ce2197434f8c61101e1f4413680388fa306dc37181150d5e0b3435f88d68f9706dc1718e448dcb12fc25a838a8dc706dc10046dd836e0b8c10246db880a2042360c6d70db211621ccc39907cf0fa41f3811306bd18361a5834907cd09b677f8816807316e41368805165618340718db70bfe00e235fc1a90696139422c46a38d7e1b0422c46238db61b7422c452f8dc61b9422c41438a2216e40a1852f02ce1a8c3118b5a86df2f640a84123896a20543af84bf0b461f1c245805d1026065c2dc8c5f0ce218dc34f836d06de0d3c3e58123102e0b6c723810507d60fbc40685b91a91048e25a86170e7a018474b852d01c6048c40283c10fa22032717c19701da38bc6c74f199a2a079c5f447d191ae0d2c1cc8d748f3f0e641fd4761890e1f4239ec1a7034a2d322c2c79f0ec203c439e45319b760faa296c5310b0a14b24f2cecb0f1127461a789d083df27940f786789e2f1ccc12d88369e2b1abc51f4ddb816a063252dc5b70e463c5452d883d09da3b0c3388e0b0d3e105420584d31062376c41a4f158b6e296c41e87a109da3b0c20c8e0b8ce219bc34f867d0a5616247054d999b3210ca789c3290af519261f5864907cd01e603c82209dcb05ec1f64c6981de1e4a5d9cc6917650b5e08382d69c9b028c6b8c10b1ae117b62b885ed0295376e4e788329ae30d4428a8d708fb30fe43ec83fa98d308a411b8c68987b079c0e88a9a84cb3b9c357820080c309941c480608fb30e5c46b474783e607640f28ba88cc3065c3a384eb0b122852132c66100c2099439084b50e661c4c259859d0b2a129c395872301461f6439c8ddb0e5a30f478a8736987b03bc0cb85b705be3aa427781230ce219b434f86451dca0dea3ecc1970b3a129c18f85b3087219c433686590c8a0dec1a783510e5e30f439b87d90e5a03bc20a84f11c9a0f0c169838d11ae1c9a3ecc5950b460fbc3ec4e4d832e16cc21c86710cb203bc20a84f1143a0d9c1e24c3d869e065c2d984390ce21a7c29482df056613b4393852b1dca27842c48e4d07f63a4438a89cf08161cc2330c061096a1984789825b107612d412d87650b3a165461e8f15107930f602c84b504b620dc259882f013e06542d98c3c9e271984409875f0b3a16547898819102e3c5627d85789e2701840cc84b50b66200404e80591879198603084b3096a16742ca84a71e26376c330825b10621d9441b80ef05be16dc05346618a520fec409875f03320b7c754806f0cda0b9c322880b013e0dec1a789e1101e01643304f13896612d4789825b0eca20dc41780590b6e027c61f4f1390323c462d7875f1002204c02c809d187d3bde77b852a98af03ac62b4dfb85be16dc6fd4ee580a60da429882cf040d3aa62db84389d3b19c432c83c29ceb38bc219426580c212d412cc2651cea1c8412c87229ceb1c64132ce7504ca097c4004e758f8e096c3eb4e61822a0b32726c0eb0642192c20c86710cde17746f5811b02d2)))) (q (q (ReplayFast.packedGroup 6 0x9d60ae819c84e316ac2d48271016a09d241ac4ed0a591cbe06c80971dfd09e678e8085012a09e2395c0e507510abe39b87230e561ccc39780a30b6e0aba419c73705be1c4a413c2df0ef91f463e8884a904b01241f648218f5e201e13187a09007220c131883c86ab00f41aa47e1806201923e8c263104d01461ac80508f8b063c0758e5c8efb16dc02c8e4902da30fa3b9c7730e5d1b8637087328ee720cc131886e8dc31b8443d47458e6e384c44047438ef23c1438946e184c620da1bec37d0966188c370437d8b120e2c1be86e187f22ba213ac18d0dc209d2373c5d9109a20ec42d8863066e049c71c46e18b5616a406e8afa8dbf03ac3d6463987f601ba1b6c63906d91b6e23d83628da70adc10046d196420a645ef46cf89b60a02366c85906261eba360c5b710f51a8e14b8b508293012c0a446918326065c39f468f953a306a330cd63052e337232fcdaf00dd196e69c8d2306d62b7a112c4970449191e6d582008c4711ec1ad43eb88820faa309c8830f5e0c6c42c4589811e048a2bec04f134914c63d9840d10f114be6b98d9306d22bfa295c60d0a61131e38484ed0e1910d60d283f9057a235c1a582b285e31ddc0c787ac85670fec1fc85a305e20acc2388e1c87d7110c26043978a021e220a4c5ab0b3a16a42ca814886f735e41b38d64855f14441a8837b0c8e191432e866d12ca3992138c5ab0b5201d603a8073031906ce07082f704f90126024835e8357125c1104169904a08a411b8a7c829338540e641238072052409181690365053e078874482930524046814e829309c40b480390356048c0a4888114ae1ebc43d818f01d60c742db8c6d081a21d41cb886f02123be408e84e90bb215f432d832d1d7a0e3471d414982d200e40d581231102295c3d78869029221ea138c169007209c40d5814f0246167425388831102295c2d7831f07d610d443d8197055e102c1c3887510c2273c74d886e886b220c18f888110d2198443d43eb910622043d786db10f50bce06d80f885673ae41fc427182d206ac091883882d30e240a7c1230072053c389825b0ec9053e0b4812300720acc1f5825b0e66018401c825b0d72180435d8e1d0e72065c0a78715063e09c439682df0cc109c62ce803900c21ae430086bb1c3a0c7c17987310a9a102c2768e90829f065c2d7825b06461064718866d0cde18746f58e4f12761ca439882710e5a03b40a743eb906e00e4159859d05be296a0b4c1230072018430082b307d61bac3768e1d1e2e16dc2ce85951bf61e842bf8f1f1a7e0c3c418816910550fae01c81230566096c39980610072096c35c86010d763874263871507d60b7c0cb85b709de03bc104872f12be1cc42048ec90869131e16f814907d73c7c39642b39076096c39b42af89da16dc7054271827a3782134c40d02521a420a4c5b70291099e347852c835700e409184c314ae048c01c825d04ce1e8404681aa84cf00e412e8123107620dc12e85b5029220c40cb831d01d631b42068835072e20cc0848742843f125c10f41ab8986197a091c1ab02461dda104c1090a220b7c13841ab8356048c25a887a835706ac39e820902461c0c4f2803902460fec133823717610826104808d0355099e43e83fb090e365a104c03904ce048c03081ab0e7a168c43e87ad0e061fa443f85b5064635d424e87ad031e21fc43e833305be03ac2768b6b1df233ec6a3886d05ce1a7410441ab807209a40918732828713ac77b412382461dec09184b50ef2048c030803904ce1d3436286c31aea050c3b582e71b5e121c25384c71a2a12741fd8f1f0ef9050e24384bf0ede12e425e85a31bda1f4416781430ee5048e25a81231102048c03080390b7206ac78682af109a0b4c15942f187d60fb2159c1970b720abc42681070e86023407587b0855f12fc25c84bd0b4637b437187d1059e014c3e28870835700e425a8e348247048c25a81ab055e0b3c16c8cf6855f048c25a82af0566212a157c1ab05e21b920d5c123096a00e475f82ed0fd606ac77e412380c200e4372873d0246065c75486710cba12f425f84a70b4614ac16782d91bda1bc44208d7514aa318424e8845055e213a295c19700723aa4338869f0b6e129c295848714aa14b46db849d09d21e24427452b80c200e4372873d02460bc606586e28247065c75486710cba099c25e84bf094e168c09187e114aa35d46308e930fca0abe3c484d909f20fec1f34169832e3aa4336861d0ce21a7c30982df09de03bc157852b0e8608a42c482f08247099c36640399bfe05a436f84b1096612bc01c80610b2a129c2d186c10c46206c401852f014613dc091854310420b8c6b888068c4701846ff81690d8212c425984af0072165425385a30da6151c2a183ef09ee13f436886a30c461b3c37381970b663a6a369c4a7007205a425884b30dbe37fc360806105c61b4c0918f108da712c425984af094e168c31186cf0da6393436883ef0dae2caa360c81302d20e246ff85950b461d7c40686c10dc2151c2a184db09ea03bc40c85b30e420fcc0538dd718251b8636f8dff05c61b8408388048dc337fc16786c10dd2206427a87888d8305a425884af00c21b0236fcec1071205a2368c6e10dbe3872367c6d10d9e3872760c03904b13a867508ec09dcf11ec7734e9b86a23a6c21c416982d2205274dce9b1c79) (q (ReplayFast.packedGroup 6 0x332c1b58ca693f31104226850a83a7074c0ea8aa69397295461649958e56235a333c5a30cce0b2a4bfca8719c60a545bd496988de118c6824257834e095a48fcdcb1b6920b628e82c8905338742664625850a26544bf862512d227fc19d85ab0b320cf419f89f9099a131441682731051189648f88cb0c4a272a6abc01b001603e24b4c5f3048625a25c8cb911ac20edc6c349f787aa0fca45ec2d304c90e964fb83a51a8e22f21d2c00106ca0e926a3c36b000133ee27e8784872b13441ca4cf7953e02cc5444ce78c1604c40b080351cdd333627f84f708b132fe19f84bd0b5904ee09d8137004528ee0be84048ab7156c2af845891cb003c00f80fa8c83002c4724495877628ea20fc6410cd2107a1bbc2ad127d01c6214842500e212541bb4c6198da318464d4cab8b7e146c2a04ca18926381264ec15f109d326e212842319350e46212842709a20e4264dc569083931b6214842509220dc21c9c425084e03441c94c618d0219921bac49106e9234e23788d287bb317c73583dc98af13d427d894e98ab0cf428e85ac856b143c2d182b5035e0952544c04f1511313e6d081cc950f313c15682971691086654382191dd52a26241835e950f2a3c543836515110bf617e8ea4989f2c5414c8bd689af135c12844e189be09fa26ec4e109ba16b2626cb791ace0ecc6ac4b1d87760f0458e44d78156088a26ac4d709aa16b2625c1fb00d527062ac830c937f27044df818c987f146428b84588d6b1ad46f14c3d8b723b0a61bc5bb0af11926255809d0ba90f9e220844507ce19241d4801506bd30c65578cbf06d6327a5f5cbeb0fd509de13b872c98470d6c3118c1388fe16b25f5c7d704c61c625efce7704aa12fc31144cb9d9e008c710804304a9095e0d2825684cf121c13384ca87470f5c1d183d0899716d42654bb19aca0ecc6ab4ba9901a3c3c4344b9f902e3c344404049889a01225adc3bd1939019e0228066956332841b58ab096a3328465a83b716792cae1958580906716d44194b218b3a16442664037806e000258dc491046e254257dc7910fde0c6c3ef4adf8b7216cc44148738f5a21fc2098872941711bc5054271832a09c2360c5b50d811f2e28e87ca958b12b471e4ab38aae3822555c5271c892a7e2418eb48c170ca43054a9d808a339a34ac69518bd2a6e1f683f885ff065c5ad407b80f60bfc070813e80d3003c00b8068939f01144d246678086273a314c6670c51211623e81c68e8f042442246a58e8e1a923e7c491092631523e1cb011532075c54640e38f861f3c3a480e30fa52a560cb8e7494fb322c53dcc8106d62a9a090c05d0241296e1b583671afd295e0d3823e8e8f1d1c61e8df294ab07a454a496594aa25945478a7b03be2a0a4b2c96503d6074c54d496592ca2b4a52aca5503ea07740f48ba894ab29545d081e117d529560f681d5186d282e233846118492796231846908de35aa4e7c47d039125960eb8a9692b3312c1188cc08d4b1a94559895914fd1a964b286a5173d25960f681d51861257e55981eb14fd25660f681d7152924ee6548aaf06d232fa442c8d707f121e643c8ab3155a0d94555487999560da41b58c9a90db2c6c08b8be88e571394395485b805629aa426ca9f04622a0a420c22f108108ce5e68c4d04623322117c233189e08bc5e748419892325c1188bbe8d2b16e434a469185b22102178c69105e120ce62f84870d29132e24384ca8f2f168c23d83e70c4516a62d585a90f2d20865c383b516e91f466548cbf06ca327a3dcc7b90ef1170e094840d0b850226076895880ff01fc04447ab87f60e6c1fc430b842204c4192830a89a716dc61184d289d713ac20a8e908ecf019410046e786421ce2323c19718ad174634c88d6836b00f40da44358c8e081a159c71506361ca2132c7d10e4d051e13284b3028e048c25385a3086a021404a887d0e061ddc380885f106e065404f8059017617442e7865d0c8a318471e886d069e36ec159852a8b13081c15e8200886b051c2c48732855f1f8410042779dea21a2138c18f0e2909962c486e1028f051c25982af04ca066413885b7087219cc2e98277033202ec04f809d105d0df620587aa84cb09c40a384b3055e0b3c0cc85b7087219cc2e9837d00a6080417384b104ca10d21bec19901760df404f809d0ecd15f65aa8ccd052a2f8a157c2af0b120d0a157c2e7028e12cc2588589094e15f43f086af0032005c08882b313c20aba2bec20105ce051c259857d086b10d4574437d8b6e10e4755867302da360a0a3c2710b12048c3a186e7012e0b7c0cb8821028e0df2373c123012e16243a1819704e216dc41987151d2e213439c41478b6e16742ca86e7028d21360cb859d0b2a3aa4338866f0bba37ac38a87c50dcf0c3c2bf437d8b6e208474b880284e31dec091809704e105262d585a90292389c0e64343840e07fc13cc031068509c62c48745033a1c1c38484b3127622143738daf0b4606f42c481230b3a16543f08085012a09e41be8db90afe09c46eb46e78b121d140918879096622143d881970b3a165442d884d0afe041c50583270dcd24ee3d882cf05ce221442dc5890e8a048c07584b3096221e43848707084616742ca8085012a36e42bf832704ca216c1598e4713c204244384885910a065c62b87b090f3162439b486f958a38c2427c0d91dfd) (ReplayFast.packedGroup 6 0x170a163cc47177a08c464642698152174212ec4ad1d35091e2458de2841709ac2ea41b5976625645e4414d805e11bc35580d2817f02fc60141298a3a0b1a082c131060903ee69683651a7102fe6068365183502ee23788be814737342004021804e11a43418da2803b11bc6d1401988f206d2008c01d011e004438686d91b0a006437680bb0dee028c256870300421b240c98423003a0ce41a4834b02521034219866d0c8a2b142e68351020a1bec1c483ed0e0a146c12e8df281770e1c00e4021811a007638180110e1a352c37f8019004236a438286ed0d76027400e84530332245405f840d0b9e1b2430480971c02088436c820b18321bd2010c0110e1a16f435d8d4b0dfe1c0c1c281990dee00843648129081a3664187857f0ab20c4c37a40218d76004438680190dda0074229809704421b646f68c19048e082c37a401180421c0c00886c908163812010c7030b66004436480190dda008435d809d033238c433985d3017e025c6f640218022023436440118e06008400887090b5e02ec00c86ed06720d2c2118193083238c433686750b1e0cd435b402180321bb425584ad0e0a0e1437b401181f61c0c2d9801100421bfc0a686fb00321bb419c826902121b1207dc0190dda027405186bb070e1bda010c703069638ec21b86f480231c0c0c985b306961be40088e3b0dea049c18d854f0bd9004637c87030832064c0a0802100220d241a586ff07fe1bec46b86f10d8a03ec08380ed16fe2dd41b38bd887ff10640c985b307fe198c71840198a220064364834b0a9a38ec37f81290e1a1c0c2d983210326104c6f380eb0d89153628880190dea1c3436484370e05144e48f898306ca25ca00cc0190db2144436487030326352c37f840d02520c746cc4019811e0062288c08d003113ae46a88ca866f041c19b85f11d45131e2dc812901d635e20a6c3ef0299111e1fd8ae884df31dc66382971795006600c84b51bf5053628d860c81770d241a585130a221bc446b86fa803337ec26186bb088e1bdc120834b0e06066400c86d9012e1b2405d870d0b0e10643378deb029a3b3426340bb8696159c05d840d11fd02ee0cc809f086619cc2e98e690176016c6b3826f0876183c34240199bf61c0c35d84470dee0074008834b044e02640a08d2f0dfe13ac3868ae10df20064204815f0a9a31345ca83b71b192b8622386f7013e0d2c6c58dbd0e1213f42c0815f07a915361138199013e007422984330ce6174c73480bb1bfe08dc116805315c20ca41118bb489d734bc37f84470dee066404f834b0b66161c205854d10de19cc02985d31d9a1c246b38dff15c23a44275815f09d20f5437c4d67869235ec1b38d668b0f192c76285869c0b34bc37f4dff847239a2354c5bf1c49131e37a8e3b0dfe131c35445ed81e213c42f64d379a6e34f41d78d269bf7111c1c548ff91fe1bfa6f9c8330e11362e02c86c49b0b352c37f4d73833203042e986731879352e1a588fe888f12fc22346b78dea153471d86fe8b0f1bfc69786c88a070d442c3855c888f0d24059838282f705ec0b9816080331be400c86b7088e140a57ecd8b076e2e4a281c34907e611566b98d5d06ca364a223c7030d7a1adc1a4834b088e146c1f6818308aa0e2435d86f70e1a1b140cc809f0b6601644374455869212cc1c144478d6e1154223834b0a060fec537cd851aba0ed46ca46bd8b7a15fc2ce84cc8d6f1c0c69784090dfd006637c8021002203ec1c486bd0032004435b806500b229bc5738aeb076e29ca573c3b3075e29aa537c34b14de2bf41de8ae69a5f04cc7464d2586d2352a570c3491a4a34bc1b38ae09bdb1aec36c825b0dd9091e7348e41048d160e059858297b70aa45ed4de1888211344144ddb870a2a226dbc55719f60ea26d0cda10552232a6d0cda116460a4c5874da185220aac5f04d879d16269412a4d83870e2a226bfc0cb00d535e60c9840d1bcd35c6246836c950f16ec2a1854709fa0fca48fca87123d1f6e16987da99b3041c16c8eb0994301d46ed4c098e9a09ac38949378b76151a221c443126d2f764b780e51b95291642582d30ef1043e0878a4496a713641d44a0b8b4616542a349e593ca282c604845d180d2d1e27a84fb08b111de3f6888104d61cda107c26b0fc5000e1168243092611dc001820e917b22f43a14a458a360fa2520c83104c221a24e9cb1f05222f72335c66b1072097c39a499f896a051a4bfc077047d07c60f881e3183525b605482548e9309ac4b6463798be19c431b8eac8d6b122c2dc86b48e2f00e426647118e921c5c02e87108e93016c02c874892df149c730492d98fa0a545a1491f92fe302a478c91f1c45033e0678dd491ab0a5c15482ad168d232e4658295054e3362465cb6d051e2d4a2e8c1b704a90536093831b029906262e88dd6830b1fbc135873882ef1894520833b067a23c45228177129a267a0bbc92d0c32232c4b78231005e119c0c2833b031205dc0bf828f0512274c4df815f066223542b38ca11b45232e46589d3051e24b26b0c28b137d23c6496833b067a0ab414b88f11d2a267a28fc42d0a3d243e25a839f8b7a13320b3c1150a4e375c16681b705d904de09b839f0805030e6e080fe817b02f40b380c2912f17cc44b81d9121d195e71883c50cae19ba6acc2ed059530b654489e094ab0a645e849ff956e))) (q (ReplayFast.packedGroup 6 0x136c13f82f512ce0d1c0158181114e067c4da812d0bae189c31789b90bfe17f401e890d1b46083400346f98b3e0dd42d2818703c200dc0d782cb0dee10b43c68ef11b5a26d44de8991029a26ea2cfc3750b4a061c0f08037035e0b2c37b83530df21e341e6859e83c31bdc0f082a103c21bdc3c682a305360a244d68c9d13bd078637b8375139207843c686fd052e264237ec37513920aa464e89ae83c30d4c1ba80e903c20f544c989908df30a8437bc9230002060444d85d706ca24a20f0c37505160a644e4418b8bae26e20c0c1e10f1a165c21683f903c21e3437b817986ea062c0c38179030226fc49882a3148d1bde1ba8353030e1694368c037079a06bc16586d08b2f0dd41a985970b4a3bcc2a141e186ea0d4c2cb85a503c21bdc37c89c30a851be60f086f7132605e40c38375031610b40c083f91ac2268237bcd4713dd078602980e900020e341e9803703c21bdc1fe86f88df70a8449146f99a8e27aa37bc375006e06bc21582050ea90f4e1ba83530b2e10b42d2854307f20f4a37ac23109451bc637886f511be0a6c47146f585420a9c4d746f19232233c14e891c8da30dd40c5818702f206044df859f126119ee04680971545167e6d68289134110be1698848872b00cc07c437586ea0d4c1ca842f0cf6133c1ea442f86ea06bc000878706d20d944574395835e00da1bac00106ea10bc21683950a7a0fe21cac0e906a60f444c986d086eb10bc1a9878d079a23f44f9836b0de222e2002c375000a0e52267c993099d117e2fe801c885f117c3c0842f12220a5c15482ad12f225f464e878c885f227400081db08be167c2cb842f0af21bd44a084c50ad21ffc10080cb07151bd644e800103b610bc1c5808f011a032c10087cd046e1bd4463445f8002117c4c789471412079c1a983ad025a18bc2fe801d046e297a37ac36b14051bce230802d06990d4e1a98943000223f4378c5d714211bbe08487628da3268414a8930899f133c48288cf052e236a267c4cf135a0a544a3445f88be118c4a3451589fa38621edc51507b51a8e36882ad0d451bb61568b448d9725bc1734069991e2ef414b8c6e801f003c03486ca8dd72d0c596829716191b66026899c8dab2ff414c8bd48d9302c401145958b4616542a1447b88f6304a008c011168d1b1e0088de08d8b0044666455b8022156a361c011105104ee008813a8997004426546bb8022399a097c011025d1ae60088c3e8d6f004471f46b58022315a03fc01100fd1ab6008894e8d1b00444d5462180223b2a2f5c0111451029600880a48ae30044510456f802235d22a8c0111c391536008868c8a1b00446fe4505802237ba22cc0111bd1115e0088db8889300446dd441380221432011c01100450ffe0088458866f15a421d432394aa2eea034c1cf034a01a4352419383260ffa0a6c3af0299074e1878da083a307440e94319832e1ad218bc5570af10bbe01788d2803b00bc00e4273913e225a12dc0770a990916008824104ae3882121c1931bcd06c60cc886e8293063c5ec413d86421b52095c47d0291005e00b808d036104160958550802f069c11f86d7020a005c12b81a7027a3962082c1a9034e041460286f2802f06c40d481a7020a30143798311012e1b5a007c017034a003c3b341b194ae1b5c0d881a7108106c612186d7045608a40d842438486295c36b42438352069c0828c050de6069c3638317175e090c11b8c5a8487069c3638317189104f612b825b0d7104160d38105027a069435b8105027a069c1218baf18b608dc420424384ae04f40d3824310810416385813d044e06a40d383230632041436341b184ae06940d38bbf175e090c5d1413d836206a40d3870b0dae15c413986f3027a0c1435d856f0dfa0494377842505de1b1c12b801f034a003c36180f9031e03ac19b8b31048a2c92177c41305dd09ce0d481a504e61bbc22482e302511126385825708ae11240d281a70e0e14142768c991876090c62e427384e6095c0d481a5034e31446388243186515c636b85710dae1c2c2b783210d8d06c60d886d68ae3025c50241b183620bbe04b86c6836306c417781270de50bbe0d88141140a1c2c00f800f0bd6188435686f30e02153c17785b3083215c414c82970d8917ae2f581b1028228143858a170e011b1607c8b1283631c2c0d481a7060a04c4363832104ae1b2436281b10d951b2635d86ee8d8b069435d86cb05a20b9461a46bb835206940d38307060a166c63146b798562e8c1188c3884af1bac0d281a7169a1bac12b838b034a069c34d468393820cb218cc6d70e160c643794257816612fc12b405781d6015c08f456f8352069c19281048ac716c424e856e827b04f42b1467587be39da184c309060a12644ad466783c207b45d246638a6614e42d645cb9df6032c6e98041007e172a307c4b50ccd18362d185950a81182628c84848be3369c64c44118822106c20b888c8bdb064c0c887328ac706a40d38563061917563358bea841f21a4107872c8b9f30243bc45cd8b9a2b641b48d268b9b0d9c1b28ae28b1f16e43b1458795ce29ca2a6c23d05f9144667f8d0506d22b1a256cac906ca2b4a237c36706d6343a229c84d15a90ce628a833887ff105c701438f8b7e150a1a8c1d313950d2e28e82ca8693168c1f64339871e0f6a19acaeb15ea0d94582431b81d6) (q (ReplayFast.packedGroup 6 0xd945e04601863a0c7c3d945e1977e32641568b30858f0f541fd40c980fe0b1a062c0c9018913763208740846f041c2f08eb680c700c4031823686eb3b84338869f106908de0d6823684eb0d4c1ba40c5818a05e420941519306247c1b3815083fb092c0fe421b8f12061a0e5c59b09b901fe10d81cb044e01fc30086f10062268c6ea82748d7735dc6cb437d88320df2300c38900fd148603e86ba89bb126c290407f8436032c03f8600846f00c44d184dc843701fc38e8227043609641008385151208da38ec3890435132e1fc81b4843701fc5db82010c02360c11b4169819a031c08b407f843635fc265807f0436089c30b81691699132e03f869b02d301fc0b4444b8026132a17dc51519f50bae38e8bee82473a2c1af407f80fe12d410d8d7f0246390c0e58227070a08dc1af835d1512112c525896e8247086c03f8e250b7e36c4175838903de1fa43a687ed0efa1c6203fc2270436185c046822703960cb409181cb05f6089c10d86170152090412b833f00fe033408b48298b760782091c21b044e185c054882905ca048c12a8db51099048e25e8122909b032c11b4829844e086c30b808d0396089c1994821877a167a291c59f078235a2217c42f0eed132e00484ca8a3f147c29183fe8fff338414a8b78871f1ae41c747cd87e22ba23c6c1970e250dd61ba83d48247090412b812309721e1e00885948f0b16ec18b40df81be383a3c0c3c1077e35723b3c47b06bd1d8e3b18b7714ea0d9c5c047638ec60dac1b28a6c8ec729ac1b48b6e8e132dfc5ba836714e51486292852107fd14162dd824104ae14d41e980108437086c3b1850503fe06e43f04505844e072c3b1821b0062268c19f81fb152209d60d6819f0fc1086e10081b9036e06ec103833f039609d45ff821b02d2092c12d8701046e090412b833f0106024c1b0850504922eca10dc24104ae0cfc0e5822706660cb42ac81690e12086a13ac76304ea072a17fc2ff17d91d8e065876287ef0eb41fb4763840206e410380a90482095c19f81cb044e05a438482371cee276412d8bff0df61c3428d87850666066c35d4237843208dc2e6421b84361c34238822c8e1b14d429d812c82d31ac454481688e172a3460d836b18051c2612584bf134a05a2383c91f02a20dac4b9470185ce1bee29b853f02591bc62cc85ab099917366be8d4d15de0d9457b457b8f562a6a232c5cd0e02348211cc5951d9901862de84cd00c2048c2a884f50b2908d61dd8d44845316ec2bd41cb845208d40e584650e0e08e45f88e8b17f21bc41b286fb17e6273c12a4707845208d40e584650faa28fc37d80451b0d119611a81cb08ca2fc413c86f088cb08e411a81cb04f21f520e5c2350196072c11c84648397032c11a87d4825f072c0978457022d132e00a84ca8e0b0fbc73b416182fa05d40b047038b3616442a144658de22fc211ac237046a350c38282290e063a2c11a82371a8634a41b2836b1a662b944e784648e0708d411b8d430e061c16694836b01962b92381c237046a350c694836506d634cc572804f0fc11c06698836b15b51bfe67e82ad16a91bf60f381e515c51bee05787e0845b1ae40c3422b9d160e2a114c229045608b411c87d4845b08a45fc822b150a0dac5f8422b845208b411582391772032c113895b08962a8c1c28f14845b032c114822717f608b45d7895b08962fe455183850d5e35ba114c237046a08a406586f99a862b941b58d28845308dc1148235044e316c6a1895b089634a41138aa306d62b941c286af1a520d9469946f7856e3b8a378ca8506d62fe236cc2a517f91b566ea85e88da301143f0445181b2008a191c45106451ace2dd85ef88b215e2268c2a1054a2f42202c44907d904ee09d8404842f085c24d44798ab61002232c255007e1f82228c2ad12590cde6858336887f2c341518b42800b32a4617847900090ff62b6843a868b2f2459d829518e906862688450800b33046598cb1185e32f466181a108ca12441a283fd09a217bc21f863f0b92001234bc2a705522d0a33bcbbd053a2c32331c29b051231c209cc139026a008a183c9e7060d13ae27586d51625157e2af8a3b0705138627081e503ce2c2a2ebc2f50d31011e0258047022d172e07284e511b916b60a981168b3f167c2d28b8b07762dc22d2c3af07622dea2cfc821172d165e54f8ee305c6375a286c5b71612371c66c420b813e12a410544e197a2332c0f68ab689bf21b4546400180021b6226ec0010d6511ee000847a89ab00042e544cf8002198a216c00109c110ae0008ca08187000406143d3800232fa1d2c00112d501d6000807486eb000426e4353800213521a3c001184508360008c4e83c3000462a41d78002137a06fc00101bd067e0008696831b000433b418b800238520c3c0010a1906060008dc482f300046e0412d800216b208bc00103190346167899b03de257a01ec00102a6371201bc0010db20d7a00cc74301de09da003c0091d0500061d281870b4a0d4c1ba80010da200042cb842d07f205e2000c001099e0f4a000c007007a0b4c1a9803d000200dc0ef80070f1a045c1d686fb0de6189c2ff8019054224a42eb889a807b0dd44da800106d6229c1b2818a800f0dd42cf8353075a1bdc00081e1006e075c37c8295132203a4231842b085a24cc4de80d10de216940c381af0596) (ReplayFast.packedGroup 6 0x13340ee8543095e1b1409482d115560fca094c129040a01541c481d100fe14a468e87190e9a01645638ad3150610f400e412980aa158c0948aab0b7e14742a184db0a8e0e2400786c309fe0fca2b1c20505a229f223fc575099d117e1c4800f095e12c43c343db93d61f1a1abc35707e509d618083da80a3044c02840e380b21d32058c3ef04ea3a3a02ac055040a36c455583f903b9015610281d103ba0fe4555838914fa01fc07183fb075a130c02a823d1a3a117c5638a83005e158a02ac20503a207741fd83ad0986169c68e845f0e9a2b1c565805512350146058805088bf117c5f2847f1a01117e2338029069a246c317845f17cd162e37387148acb241c43688b080ab00bc02a8a828ac71f3c44840e38e22038a2afc77705be21f22aec55906590b5607a81530002008a0f4c7df062a1fba0eec1dd1bb62ba20eec593122607a40ee82d515560b2c57483851351143e27c850107fd140e09482d089932b5c1568a6885c30b84389433788d20cdc6d1447f89220082168c2d11e110f7603f8c3087b712642b241df9512077a0facda5138e272464c41df95560d6c4d4847f059507760ee81f5153107760ef81dd160107d60fa81dd18810ce66fc872a85ab0ce43ad82d50e950ce616f87dc83c7078c453416f82de0ce444f8acf114e1d8219cc16f111a272a0b7c16f03d32b3c6678d1482df03440b741e3906a07a40f1416f8b16003c3e98a0b1c0e2eac0b787570e1e0ce43ac85bf1226078428d874b0ea6140c1c2874e867306647038a0b09d230f4338866f0ce6197433e867f09921d7449b84fb09fa20a4287851b0d721d443a587530aba0f6c08583dd06721d3c1c6834f0abe1d52264c31f0ac613220b7ce07141613a438d87e913ce1f6c0b785bf03c105be3f7831f02dd162e3e98bab0e9a381c50584e90fd2279c2c589eb863e1fba4f3c8290fb5162e1c4819702df01fc3f587ef18be1274337816f0cfa158e2c585628fa715144f388a7159e272c3b0c7110fa60e243b08d1493cf151444649df851a2eea4e5c07f190d1bfe37f8be293930a8c5df45a780fe169a4e3cda518fd10262088415081127064e08b7293870a5466949c198060a5466e49bf96e62e141d78b8c89d7220c205887483a7074c27549bd92322fe236dc4bf0db5239600b815f11c9260e1c4878f007225b2162c15d02ae045a070c33d01c20b120e5c5a3039520862208e288b3f260c58640e181ba0382242c4b10909148e291859f077e20824ddc07f0ebd26e6075879092d725e4362496792d6259a3edc2db0fb518260e18608936b2ccc1d78b38935f327c59d83bd197926b6172843e9357122c3e349a19bf21a624c7cb35131e32ba4cec2ad17911f7616d82d30fb9257e153829518e10b4616d82d10ed51f0e2dd8542887f10fc3e149239e02257c491499b85420a2c5dd4999911a321a4c9cbbd165e0a54637499192aa2cea268c0391bee1e3a08fc0eb023d10fe268843e931f0ab45e14989978a0ab459b498385562f423e1cbbd0f86323a375c6eb17992236446874d05be1fb24bec4fb030d25e624c84970e191bae59f82ad19950c8e19186ea92d71234494888092cf24a43f5495f9e0226241de8d9c92b313143f5495184d61cca4a7ca410fc5251e022893c9287166c2c8854088f30ebc6c4439d873a11e20f8c1f11e3125062b78254926333d467c836519e524b672185ea9253122c24387ec924735b41df8d64923f003470b491d871201aa48cc919054e0a3c5a7491999ae0a545b4491797ae2c541488bf0921b2cfc5e6829518f1050e2d78142918f154c486423380fe08ca300c601118d1bd623486f48e2f01fc38b422f80fe08ba420c07f1081132603f84c8922b01fc4a845718e7a15c22a6c73d0a9922e627188b88abf12dc2af42ef80fe0bba39ec73d001d062e0d7818a82870b640a149118b6e35c2486c59b1b6d24161948ce68c9309ac324403980fe00e2170c2e10e6d23fe15382a916c11c7603f871d192523f605a8116913f227c3e348e39aba358c1df8b7291bf2ccc5e0829518e523766538bc1055a2cca46dc1271d4523563bb82db0fd10b261648f1d08ad20861d988211ab5078e0f18aae91a70c843d647ab87f21eac46b46b79e3a1ada467c3270d320f423f9c2df10d503860708116826b04d40b446f193321fca1f4c44907d11b1e2de86c7099a12bc008860c8a4735a42918d550b3d08e648b85bd0de2164c3638239031a004228fc51f0259232e2df86c6864703a419148c7938e20620e8c1d1177a2a0c0ec8ba0917f16f42bf435184321d8c153846483a30d440e881e503c62a5a45cc2f904fd021e03e8087004522be08985208f870ab459746678b6e13bc70d8d8e83ab1f0c3338c4103aa306a341c6830665229e5f48d1503da2b3a44fcba7102d22761cb889c838f06bc0e3818b8be6062a44ecf1f0aa1225e4d48896913725bc54f88d6912f2a7c763835a8fe72d9466a829517e91e4e3f987928f37041c3744679882e10543cd40d181a219e2446c2db05ba1dea437cc81190632246378c85029a2ef23dfcbc1194e0a5c639440988121efa436c4990259169e63f8bbd047632321a3c5bf0a82169c2df85411956166c1a3484d985a25ba41acc1b03ea2a323d9c36b15691df664a8aa906d6324238eccc104762f22320cbcd1786))))) (q (q (q (ReplayFast.packedGroup 6 0x5f2158c6ff02ee003c01a808305a90a1600785950e060e0c24d8273871e0e2a0bec0f708c900f60be803c84b31ebc403871482ef0a140bb82b104e609644c6427382ee1664527807f04e6189401a89c9075a0ed427145998c4a09cc15881770be60bbc2fd862d00fe00d44e489c7075a0eec76b8a3884e7073c6bf827284b30a5c4bb417782ee0cf416881771da609642d58599067e25ec26685d484b305dc769833d05a2023c2f981af067e09644bd41778be606bc0bb8edd03fd23b641a88ec89c73b5c51743058fc2010c50541318262138c182448193f21202525c1d305d9291e101816e90e70df44394a4181d631a251dc0331b7d28d663e8cef146a13146784a3599e22f8463e8cef03ce118c03f8ce3003a17e41b9863b19d124560fd8d7e8e83001c01f8009007a05640cf403782ba00dc16246979baa1d02249c493122909664c182588bc316f430b459f8bc21a5c2cf47f38fe61dc2112c56f04490fd617683f49453386c770471b8e361a8a510c06b00a90fd644683f500dd285e27a86c29423156463244c1835e17cc2ba8e6d0981037e06f81168c5318a41a64a0b83fe35fa504c7030af122be00b88ae940b073c6bf80d094072a8c61842fd8b020bf461b497d80723b3455141a5835e17cc0d2897c93e7147473e49ef9afe2aba4f5cd7f02dd0486084812093cf03f459d405f80be35fa4e9c3c91dad05a6063803d02d1272e1e480fc8a07140c44644058a3610124e4c62501760ac2373cc81177a322464783bb0175106e20d86e6938f0ebc45549c3825a0aec21649bd875a02ea4d4c96f151225823e4c7110f922ab24cec0590ebd1e5654f8794932b2a245744943806a02344a147b38f6632920e9c08d03a600d44a1c0c7019a06023fac3e101d626ea3e7c07f102516362c68eae8d471fd45f8456584320c0e3e7854283a71a8c047830303a6250c114808d13290c0e047820103a60b8c2b284830c221f4c773830302d11596046808f0d4616042b241d383a61a8e1008d830d4523d64a18c368d47023c3518b4b011a23d2351c2011b561a8c43c41d383a60802351c07f1cfe25cc26286a287c301fc3ce40df87c2037a13ac1d704ea04b24a4c94916652656300865a92bf11ec1b0479992de3b1c1b1431186221e62268c38909a1241e4ca8dd68acb18042324303920e14dc29f86fb06061592351c6a319e230a414a8b9c8abb15e42ae858092932cfc1b58a64928313f42c0493793862fc248cc91913a626f2495cd1915a20da46864913852e33aa47fcb0b14ea0ab454748fd866623d61968559186d232e20688748817102c0ca87328a6338dc19842cd801e115c3a582cc88171e343bb43e98e621ccc205873886fb0df4298439b80360e6c1f448a780fe205a442c28f1659174601c85d1154521760db8e8a8ff729943fbc885156d1ed601c8aa3067e04b23c6c1990f191a46598895f177d19e629283d28c132c0c55e82971519106e33c841b0ff912f612f883a892f00d407f429f83160732126cd5d15fe0dac6c941db81fe3b5c12640f3853e03cc668417f8d22218a01ec17f0079000e0ed800288a3383414f444f897a1822207c73d1281091e2dc824681ef03dc51a4409889e232a03cc49700f105c60d48450825f0694097403d82e200f218fc7b50812103a188c7f7081a1fea07bc311063e217207ac0f701ea008a37fc2e11dfd1b663d6831d1025116e22d8814849b03541f64079849a01e2149c2931775098e1318728853f1bfc453829f0db22c4a14fc29f053a2c8a37fc6ff11fe2fbc1558b10914f0a8414d82a316d9225e3a282df0e8522465b38bf7055a350219cc3390d3122161568a7e83a736ac0e94185830a220a1dcccb5167a0ee466340fb81f6348a436c3c91109214e0ad8155033d20d60068e1e90070aec17c812c8feb2d8c1568d2a8fe32ddc14a8cde8677267459d4135867604d23eec20105d91f4e0248ee28f9f0ab43b1456387f226142b147c18a7a2ba23dec36515751e564b788968e4b200c39c454d8e4a1192024c6b1009102be5ef80af01660d7213dc54d04f61d823c9caa105d91a1e5588cc48093012454484410d0d1e1e0b382e685ab056416a436f8d4a0adc1b744e189c2309c47a8a9286df0dbc19146798cf21b9a3b0c245049d1d6e532829515491d665a883b316b51d5e014802d14c108b60d381bb049608b2048c20105c63b8a040c0810122008a3aac2b71dd11d4e148895f17751d3e42983130f510afe15f82e68e97011c15e88fc8c270f7c71142b38c262bec0c2826b056501263588a890a9a012412746cb8d960fd2106c20105c60832364c24504a50f466d68d1307a11306260812c815b02b436447258a860aa410c471b854e0aa45bd400b80162522260c18b0981138e74a8db309c63a9a387c4570599158e772840288f311e45374235846a349a23cc4790776158a23cc4791ac51b9e3c987f08d7304cc201440f8f82103c3de467d8e5624ac34c465d963e0aac61346238c4619741498bda8cbb33b41478c1e8c4734ec66a829717e9158e1d88d528a8f3c2c41d45438e4a296c6a783691ad914464008ac51015106e20d8794806f0dfc01b44ad8002045c01b80ad004511be3fa843a85c3003471941dd8c4613320e8c51108de12b2094c2e10e31015610280550b7e0e2400788cb0b26) (q (ReplayFast.packedGroup 6 0x23141b8802d07420094529803106e200b41d083651cae287a063c025018e0dc449f88cd1132326c74f8f070cca0114484863106aa249a063c371005e0e8448088c50117089477d4025804a10a421180cb114201fc1c3808f103500960128371084e037c50089f511ce03340638569006a26040bc807f030215240b4808b0b0222bc41140df86e2037c1c883c907760ed41e08a31006a274a1e4c02911650e862358628872300a41b884950c9e288a06fc9011486262c03f8371149a0eec01a80c7019a10942138391146e36fc1e481530116037c40f83a110390e461b88a4d077600a42358390804b0dc4152886b00a60e240128a011366074c4c089fb084613140f987f8804b00941b880e9078222cc1b58a5291670dc4235834d0c5619a43278c9b144921ae074837110d60f0401680cb118a193c45946298c52326a435c0cb1159193e3278c6c906301fc4c043558852109c1aa46ab833e01921c8c6ab07211ede1b28a528f5327ec1b488ac8f07079c05d43c187760f0447b46ed8fd2097c41b437194ba25141b88a0706d6296220fc07f03ca368a1b8c8c9140e28b401880cb083e10a4212849106e2190c2fe81310039107e21484250846089c118823b12ea2774516806d02be12440a08a0714a20dc44bd841e86bb00041ae46198c321c52107c94f041e0904070419580b2065433886730bba174c74446798f0603ac3db457387f6321a1ccc0350185063e03f843e81c31dc41c48257106221a407087f310d615cc3d480fd12aa063c43383fb073207f22b9c0e10ae6022c406457390d61fcc1c488690ee201fc433819703f903861c488690ee20384406808d0f5203f44aa831d087a0ccc196855910ce16e42dd818f18be09b433888430bba14740f086790dda12e43f180110ae5038643380e101161ea2070c771071221a42dc8bed0ce2177413688430dda1f8c0db82e301c11bb602e82db023d169618988da87730ee44b585a51671094e01c82531545103e0dd840e85d70bac376817d052a28d2376c2970dd925e63ee82ca91730adc45c496b87720ecc1df8cba89ab2c7c0168c0682ef05dc26a474b82ee1d2a03cc17700f1257e0bb8a4a90a705dc429403782ee00da0b4c17702d1018e0bb8062915f05dc45741d382ee074a445c177138522260bb895e84eb05dc13a421b82ee086a443c17712d5200e0bb8802859b05dc16642d582ee0b52106c177041911fe0bb847e895b05dc256439d82ee0e723b3c17712f10b160bb82c48a3f05dc28f470182ee1c02386c1770ecd1bee0bb870c899f05dc37d404782ee011a097c177025d00060bb800088f705dc23d442d82ee133a215c177085910460bb842a818705dc06143a582ee0e9203ac17700e90d4e0bb835283af05dc0eb419f82ee067a0c6c1770319061e0bb8186830305dc0c0417982ee05e2096c1770259045e0bb811681bf05dc06f431f863e222c20888890832221a4bdc3bd12f5209638387bb0a251636277817c89af0a8c0be44a583062092207c4d7081d104e03f8bcd04763322062c0c51afd07f641984870b19038625280a90e7a39ec0db80e1042625b420981fc920f0fbc483498d890e28a22ffc1cf1afe1a9214ecb1316622da45b5807f0539000e30385ff000525ee1dd817c887b2da45898b3100fe2d8c5b5829d83ce02ec00e83ad087a3b7c5b2428785360a1c14e8b0e84f7084413d497783721d82234c46908c63322341c20704021bdc341496581e21cea0bfc17f0edd250e2f682710e7d1866189872887e30f7c1f8417782ee1862436c38914411a8626c86a0900f0f7c78147c981762fe23c0c8e30f020ef46ca406780ce03ea3c6c4650a860aac3b14753878e0fea0facc7f03ea2efc33182a1028a2cc23a5c2e311721bea0f6cb3f161a073c0f68d7f14c91d0603f8ca28dff043c6e58280818b05dc06246b9877a1bca226c177128508960bb8740834f069c112439b88ce18ea006c00d07350b6622682d889f3105427c45ad85c635fa205c78d0815148601a8099067f05640bb85ac841b0834103433d867a1d2a16ac03505a908b619f822c81230244103439d8336148202bc2db00ad0b66222839c846f0b6411b4625861e1d4a2f9c011186d16ae27e8c368b33077c4f044f9832e394a271cb210712003c2de857909f21b0a26ac1d305c90f6e4b38c8a871f2a2443c42b187f61f42142c205111909ce4ce8720848b0ab46b6417d82fa032c12286d1170509166ef8b9a82fb29e45bd836b173504c60e78d7e82230a2451a40b1906a080203cc4fd016101ce1e68dd880a3014401a801b01f2020c028c177001e3a0407a815302b2011c01a82d500e61354028805510da0b9a028c00f1d0203d40bb815302b2011c03984d507f201441c540738ca21bfc0ac8e6302a605dc26a83cd001e00d42388581056201cc2ca870300f20a1424d80ad04e501e600780770046011c4b2805504060f6c30b877c80e70f34328858107921bfc35c81591cc6054c0bb84d5001e00d429b853f00e601dc011804700f202d610082e480f3011c088870f022e01e413a40738a7e0ac437f865102b2398c0a983ef02ee13541e6800f006a05f40398245015a02d41c580470e2e04c442086a50f9104c6171813082fb0ac41e686ff0ca205640a9817709aa003c01a81170106115c098c1310b02) (ReplayFast.packedGroup 6 0x1d7a066c105073d031e082839f020a025c002808d018e05d40df8221019a0ca42bb812d057e014c0b082c5111607ec365834482c338445d48b9f0d82204c6a4875e819b05d404b81bf1c22001473680c7011a058406685d104a60b9c458860b09b618e428440cd837e05d40638105012e0b140668161000a39b404b8dab04aa256c33e81cc8443025c0028e6d011a15d42ac81611162094c0668699039b053440641bf818e041404b8005011a003c2dd84fb09ea28440e685750aaa11642078aa3037e0b8c21580cc837f003c27d845903fe081c0df87e0839b16ec0028105025a1bec0f085190a3607fc1038043039a023476a82fc82eb020c0828005011a05d4420815702ba15dc2ba812d06e20afa0bac175012e001404682231cda1d9c1a14175820a025c0028c190652284448280770b7639b411081750c3e36bc2d340c7818e3bbc04b8005020a023400780731d3e0e4c27d85350df608040c3896303760dda1c9cbff14050e0665e885519250dde551893a818f023477780c6858b38442b942bf840e080437d82be825734fc34c4105820a0ddc22282c5080e0e040af812a8703101c0ae808d001e001425d84b70a1e0e0455985a8858b025c25f8f1b18320a0c06e840707020b12095c08d001e001404b84bb096e143c35a8039029a04aa1bbc08d001e001404b84bb096e143c35a80390d5a1364203815f029a0dda1c8ca0b148d0dde26d803902571fcc0958992820b02340828342825737641a241058b3a0014046840702ae057408284b90a0a0dc45ff4105880e05740ab808d06ee0804082812a86ef101c0ae808d02ae0dc60cf87e0820b08042c48075067903363488625110a2c32002cb2b019a0414002808d0f120e7c551843e86ab05c41644105820a0234372410585de04140468581001e0e2c2c18e8b1cee06ec01489d90126112219fc1bb1cee112401442fd8b060e2a10dc5bb141105d60ba8ac304a9001604682ef0b020cac17e833f0b020ca41aa869905fa0bbc10d80cd011a0f541c58699077202cc1bf875507f600121aac0cd06460bf42c0832b05de023419fce7115450bf62c0832b05de086c0668105011a0b1417382b90ba20c8a177c5bd0f12133210dcb2b11ea14dc2dd82ef020a02340078eed043625f401c84cf030e154c2aa840e843723d47768537020a0234007833f05fa06ec10d433f8b760bbc08282e3011a0cfc13e875501610cfe066832285fb1e24128825501560bf2177c5591e2509e60208e9e83d71c445534105819a07ac03f843f020a16ec176410583d601fc13c808d0b020ca40828323056e10fa082c30f0bfe1e242bc84cd0aae096c12887190fbe1fac3f381050fad09e60f5807f135907ae04b808d03d607b630b85e10e2d07ae04b808d0f8e1c440f68d7f0fed05363ac89b516a1044e28a84fd0f85037e03f86d6819b057c2c0407191c61e044bd8b8c806f16fc27d8389001e285a014c157006d0096014802513c600a401281eb1431009606f80cd04f2044c0668071004a0bbc19f8a49138a28cc15088fb079a289c4e282a111f600d40a68e6f134d0cfe0f580cc85df033417780de8227033406f811305df0dac49c4113819a01c406f811306d62712089c0cd01be00940898279078e201a089c0db01ca0a8414488d8819b248403889b30542239c06680d90512265a066c02513e2239c1e6837680e3037c01280cd13e214f44fd892100e627d447382ef13da01c432a85fd02250bbe1778024819b037c13c80250a7a01cc0f58a4911f603341778a32819b24e406685c90c56271a0f5c36b01bf00942128423067e037c0f588b7113201cc45d8893077a22ac313862b0c9a19a4066841d116a159c1e3846c83d716840f542ef878e0fc20f5c1eb005200945078a0d0a7a1d4a0f5c029004a168450789270196312c0398957142623ac4c380710ca60bba06fc02901be22942d089b681bf037c44c88b7004a0a84144829b1126228c4548035079a214206fc33f06aa118406f892f019600bc0f583710c8617f46d182a1044e0a6c479869713a90dc65118c6d1485037e01480250b420dc447583cd1df6037c349437180521684150892686ab00a450c85a111810cfe01488ad0b42278a13cc36b1479044e4188894814b0f2c715408781b600d471588e502a6056404380a50226045a0b4c04d002a00d40a98159095900a61c8833f019605a44f4802904f105a619f80cb06ca289c636863d0c660dc41aa8168867f0cfc3d443918f6e280213cc35512a627ec1b4827911590dde24b88e686e30d941aa833f11f625740658f06867f0d9c1b288c082d32574625893905422712066c3b70725031e74f820680e30ecc1c940298c6a18fc636402586e200941d6802913ea0efc47389210552392c4e64029804a0eb41b883bb078224d41548e4b13ad00960b480c70052009419f8071019a2932038c37108d60d3431586690c4e1a04212842307421074515856b00e2276c1d58970867f05a4063802906e20cfc4598376867f0dc447b83a1120105a61b88a01067e27d2063c371018e28044fa8169067f31844f44169818e22b44fa802506e20efc1d889f111ce05a44f640c7804a0dc406383bb076a0f0424a88bb146205a674f8a3b01bf010401f833e818f031c5268935005e03363278a24818f0dc4063802d0742))) (q (ReplayFast.packedGroup 6 0x81a0cdc39f072e138a0b4c6ed0e65040607e819b07310136520873b01e21d4201ec1010b7e00f438b804d10f10406080803d071201ac1c485bf1c4a00dc18282e3106a06343678168820300f402685bf0e2e0e2400784090b2638942668541095e1e2443c80311baa063423881c90d7e05a201ec085012a025c1c2804d020200f42df84cd0712003c23885510c1a06d40e484e500d605420e4c40513ed06d61c4800f1b7e11c4461868c807b16fc2668389001e102435484710aa206740da8565007a08320dac3890b7e1334306800f106a0e540da83ef05b20f544998824836b0e2400783f3080a139428941018712003c2048b210b7e133425785f30b26021404a8097009a1b14080853d0a562ba441a8f0308020c7c22a4101820206a61c4834282030e2400784090b7e133425786c5164217cc3548097009a040442285ff083621b429e845482030e2400784090b7e133425786c5164217cc0428095012e013422b81a9105a183c08080d10836086449582a10ec506a629e81a79afe2ba20b4cb210e2e133478d830713fa03dc34840b5802a0e92026c385039200540098389001e013424b82d5000d01360da804d0a7a0e141c486d1151205a41ef83ef0a4602d417186a50fc505a61c285bf03b901360d48385006e06d429a85bf034e072402680150712003c0e589f90a160d6c1f38df90842073401481690de107361c281cb151200dc1c486d103aa080420d824c839716fc0d38389001e13fc36141c98b7e269426641b5870a2a241c486d100a906a61c28346834f0d4c26c84b30f2d068601f8382831b375413c8e9f007e14820c5c97b0175062603f80ba82f7009c42d414d8c9a06820a2c0331d3e214c07c41358542135a095ca9d0fc104360188dd5134606b41b8410580ee17a2072c4fb09ea15bc41440dd897a1fb2067c30f019e02e4366826b0c31033e30b8e510ba902e63c883130fbd02c66d587dc81430de437a406f8aea15dc058806f0b5613ec06781e10142018c0da8005011e02e2050c4db05ea028400d81a6817300e42c289e680df02c426d806f01721424173865e817301bc05883d080df02c406e81bf05760b0c1c884db14ee02e40728501074e040c06e81bf05860aec05885770aea0cac1938283002a22240828835050a01ba082c3891416080c0f1852f111a0c4468a84870fd5039606e84db0a1206fc16182bb016203941c840dd81ba018a072c0b1064e051446740dd817202c42bb84db0aea039408280dd064e0bb401c899881bb168c141801501ba05846ac410589b606a4030862107e9039606586d3040d02e60588dcb0d32136c07280b91bf20ea205cc0b11b961a6419384db0aee15d44f0847b0a4e06fc0d4812b0bae29dc28086210d5a1abc0ef868305d902c62ba8577019e02e42bb80cf0aea136c0d480b10d5a04142d5853d07e6077c0c48df9120d04161fc83fb12c211ec35781df15121f7205cc1e10171033e26d8281129a238409a80628163140427d83fa80c70014058832705c2033c2bb838509b60a041ec8a7700c63894160810480c7033c05882f50d3615dc0028327070a136c170828107b229dc2ba871702f61c340318878819f0014058832705c20f6417a818b175a06343588df915461cac0a680cf055e17fc3f140cf800a02c419382e105ea0634358810d0882136c14083d9056e0b040e482070bd2033c03a418d821a13ec00280b1064e0b840c58bad09b60a0417a85770aea063415b82c3098239ec3da8d7f02de03443f1814d0c2621e20c6c4fb064e0b845d684db05020bd42bb85ff031a06fc12888030a4e2a8c0ff8e0f029a1f8a0c6c2e10b460fac3b0824f0062060c4bc418b8a02043626d800501620c9c170828107b20bd42bb85750352072c0df87b5021905ee0ff82b90209043649e87e110f102c6058800509b60a0c170823d09b60a0c00a827f0d3215dc2ba891f02f6043415d888b127a235c0c585d510f1062e26d81a9031a154425880110a021f320bdc5770092160c712838a821b136c141891f04fe043400a816100aa0b2c55585d50a4a0d8443c416183160722058c4db050609fc05882b7106a081a082c19d08210326407881309a6205a063c389001e1542030c24104ae15ba002c0c7012e35fc030816f05da00140648559020a1bea064c0c7012e35fc030816f05da16ec0648de5011a001400786c70c2e13f41c04105880e0326063808d012e35fc030816f05da001400786c70a6a06fc35a838a80c3031c04b8005011a003c768810506520184064838b02c21ad423f4161911a0f6a064cd7f01a2243c1cf821f08be223406487c680c3003c0304105800a031c7688097011a003c082806180c2185a082c005018e3b446bf8097011a041444685a703d504162dd8a11018e001476885bb1bca13f404b81f510aa2f2c14d8c88819b31ec5e782951681031e0b080cd000a031c27e8501020a0234007838b0106024c0e6817b1082132c2bb85750936147a0e6c85d1d16160c1738daf067e169a0bdc08d018e058404b800509fa17dc30583291cb61c7402883c707f205ec1f686d1086902e61fc8527037d009601280b8837f15dc2ba812c82c305840668005018e13f404680971c22102c409881502eb07f440b4161800a031c27e809700fe3844066808d173e13a44098815131a) (q (ReplayFast.packedGroup 6 0x99445e879a808f102c1d680fd000a1c943a285af057e00d473780ef0286082413287731b9601f46eb401981de05f4392800504b2250c00c8745112e13bc37086670dc21b0420b80471cbd00661d681bd0032061c29141bd82fa1c94002825901121b820c3c17d0e4a001412c8187082e1b820c3c0ef0a660eb400c817d0e4a13ec294866b001e01fc5ca8b93170e131422e873508761a142e3848f08e611d402c8187055e2dfc4e7858682fb03bc278817d075a07742b385d50dc2102c1608adf082a195c5c6838d0a7a14cc0db81e3117a06f41b587e10b0d0066370838d003209dc3a182c10e4a00144a1825904ee105c2198277000a096420b8aa3057e0e3400c87430ce219bc32c8deb078616942748263041a08a62ac832704510b0620a84f11d3a13e215fc0351dad098e415826310b104860778120857b000477f4069887e327403442bb85a61e9215cc73f05be1ec2157c6b5030d053e077814e830300d40c0421f843e2c52152c0eb03c5030e0cc8bed01860bfa14ec1970d2906fe0df8330849f37e4704832c83d703ec357865a83bb159c127415f82be13720edc365182903b6076836706d633920e9c4f10a9e0c5450a41738a2e139a0b6c0090026070435b4145906a051209bc07f102901960328137071505660d5813682a729044b240f7800a1e72062ce871d55030e0b686a681530bac0ee82a303d5021e4cf839e808f0dac32b4017870a0e3c1004001800202a40ac8153008e07ec046807d02be005c01a808301ea030c062808705ce39c4048867b1275021e0ac81530152011c0af8017010600d407a81710002001403e82e3010d03160ac81530152020c00081fb011a00f41738bff070a0cf2054c08d02a6056401a86ab04020006176807d1afe2ba4041807d02be005c0a98159006a0b540008e6f092e030c76b80d506fe043c1b188f10549021e283862280fb021c03e83f2810f023404b805080fb025c03e808d00a101f6039815f002e054c0ac80351cde03dc0b9808700fa031408b81d30152226c0bb40f782be00d4737809702a6076c184800500e60fec01e867b01ee17c20edc097031a00d4737815f002e054c0ac88ef07f6020c22481170166274c0ed84a515120a74152cec705c90a761718201012209243e9429382be08fa0e6c1cd1b4d085e2b08216846f00244bb417382e608da0bdc4fd0f09009e013841e803f00bc0bd400d803e00320c8c07f03223002146c2cd05910a2e1b780d0850b252c47e4281859e140a11bc183115d07ae14682a5161d07760be8a3505160baa0dbc1b717262ddc1d78b88836f2ec41de8afc835b0cbc002832c82cf0a8414d829c82230a8c4ff406980d204444ef8bd082932f0453f836b179904b615e8249022d00960838024820301cc57440ed8f7a2b02070c00501f903261cf80b6815702ac55140b783ba02dc4dd405f802600240d6805f1346067a03cc5bb00f102de03f80b70f9e0324413872081930e2403f8815016e0b7c276807f131a204a05bc8a701c21f3c05b808d019102de2d980df007201fc05b8e73100a0b8c28e8e7d12f9038603f879d01d60c8406f85670f9e0ccc09e843d059e0b4c0038d57100a14741aa8033040d02ae070801101be02ac5cf89bb05c60a0c08387cf059e01fc40a85b91c91038600880c980fe1c82055c0110f9e0b3c03f828101560774002879d137603ac0538720815714a42b385c100220b3c064801101be00e417385d1036e059c29380ab04a204b424c81ea819314a43e7807f09da1c840cc80c8802303b406f803912da06ec6fb873d01c204040e98bff0ece0042080c29301c303b4002803912da2454178805300fe1e7414281af0482040408980e10ebe041c0a4410180fe26ec0758237102d03b607689bb00720a144b681af071201fc40a84a1102d03b603f875f01da037c01c896d037637dc39e8101055e221c0e942af82020a4e10380de82030a141c487cf00a6041c56f85c481db02a4080824101c200e403f8293011a1e74076896d070e2a243b14293850a041c1c4807f00a60b4c5788814829301fc0a48812850b00e406f8269050701fc40242818b6a2052056c449004602b41ac8349070509e65388b7306d62e3a12bc7d915d1068621e857d05420a2c5ea4137808a0682051c1370145094e07e895503c5093e2838120849b1dc4169884283e32fa46818d17190e01fc0f8801d0bf20dcc68a8b1b1a21088e68482ad17c905560aa815b022d08860178756843f00b40158eba841b09dc3a280190b19080e09682f9074907d615382a902f90446151811083db01fc55341eb8602088a0f1cb5f165e2c4403f8b57005e2d740f181e71a16223a0f1c07f098a0e6c5ac412189e205f206fc07f03c60e2440a807f102601fc3e389bb03c60e243c78039032e16e462f86710bba07d410188051c8604840f183890f1e090407089bb03d6260c268824901be01fc1f9805d073a397c3ce412180fe1f1c0f689bb03d60fbc090880e840701fc3e382d7137507d603f8baa83db0bb403f8a050f8d07ae0f18d7f13060e1c4ca41e383da078c01c8ecd0c2d078e03f87c700fe227c453848d03ba1d7c1ba881283bb01fc40c41d58a6a06fc27a84fb0add073615482928397072c09a84c883972a0c4d88a608053184401441c99e0e07fa0dac1ff1e0e) (ReplayFast.packedGroup 6 0x9b6008841084d3004423b426780222a8a132c0110cd5098e00885ce84c3003c362425d8022175212bc01104c9094e00882708487004413b423980221dca11ac0110e85089600886e0842f003c295420d80221d12104c00f0d5907e6008865083bf004474041db801e1162036c01100d902660088098839300441c5419d80220672011c00f0045071e0088718838b004439041bd80221ca20d8c00f07fd068e008872283430044396419780221cd20c3c0110e3d05fe008872682ef004438a417580221c4a0b8c0110e6505ae008873682c3004439c415d80221cc20abc763052a03b2007c011001d04362dc826b0f2203243d888270e7d032617187a51ce61cfa05ac0eb16f9021e11c80868143011477d406b95b22a140138aa903ce01fc572801d0bf20dcc58d8adc805f00bc2b483bb0141018e150843c80130bbc064838900d61af42ba838900c602d448780c90b7a01540b081c70012004c2c982c8816b02d4064891c816b032401e82e90b7a0e14487810d088214040ab8407117e1564223835f016a1e520abc3850712018c174879515d208640768073052a1d8a086c03d070a243c06483890d7a018c27182e90f2a111a064c0c9073d03b60768cdf19b60da455c40c9807a0e141c4800f133e22741588a89139e0802062c7ad10be027c2f240b780720322049c2e300ea0fe41c4871d02ba055c086835d15d1020e20588170e421d7c13980c5102501d60498389022a01d4293800f016e14ac6ed80b70712003c049811500ea149c2958bdd00460d6404140b785c60fec04b800101260e2408a8075070a05ac08685a1000a258405b859e82d70e240b5815d02ae10d42938787051905ae1fc838907f60144058820113522a243c640838712003c293803d0b3214ac4268dab0b42080203ac083033a01d2062cee10ce6174c062416797fe0b9c084402990f200a4618405f80be23420a7c3d707be0f5208dc2a31995009e693811b18b2350c69e814f087a2fe401780271a8a08d42b480a0829f34f462c8c951a8600b41de83410c4e181c69a807f1236068c13087c8824b35fc00881c88237350c2338d3d192a053c6a28235024a0de408d414f992a01fc69e8027087a0ef45fc80bb02ce24640e785ff0dfa33e426d80df02e208444744027992a00445fc8d4308ce009c23280fb031a0f344764027804e17ec31688ab1a6e1a8469c402780fe009c00e813115c5049603f8d3d1a6a370c6a1411b91562fe2050c0a1068104261c4830482070cd41bd836b1a4903de1c287ba81c3068414381e3054e0a445e940cb9c6219bc6f58059036205ac279408f8eca03ac3d0408d85a2168c3bf847d05010226167821a8023023c0084047829e19e2008c44d0712011c43d838710be12a43bb80890dbe1b640468011019610f4142855f10fa078c13384e912bd0236046800501ed011e04680cb0712011c3af87790b720e1c3b784a901c2040c3b8800505e21cfc4aa831d082e042412141038712011c3bc83870ede12a4008808d000a040a070c389008e1de41c3876f0952004404680e10112040e178883302061dea070c0e1011904263b1816b13a1040e1428940808f02340028047011a16ec2ae84fd01ef03f44aa801101962522044c0050119011e0468389008e2a044408ee10ce219bc2ee8deb000a116c3e287ae808f02240238197011a317c338866f0bba37ac07b8103059e001416f82b9070e0c74075831b03be046c43b81090fb21664438410381ee065c62f86710bba004404681fd023e00143d840f7870e065c62f866f1bd60224023808d019603dc167800505be077c15c831d0636095c43b40f780ba065c62f866d0c8a004406581fd10c61fb4254869506d22b14371883a8113065c00880cb071202241738daf01ee0e1c0bf84a914f61a5207bc8811c5a212a044c011011a032c044817709fa14f400280fd1321022604680f7020607c400282d3057603f40448842820703dc023808d01960e240c3800505a60aec522817501fa2554421831d0b72105c121812502060fcc1ef8708830f06f404641758712001416982bb148a211c18e84c681ef023427e85bb000a1572023c08d071220542dc8047100a09b407b4047871220540cb8011011a05d428e8c5f0ce219b433786590c8a37ac0c3880109561a5402381c505c60c643e341c58f8613f40dec00504a5011e36b82cf000a1f0c3ce84e909fa13ec27a80eb101a105c1e281931012156402386ad06ca14420c3c1750196061c36e8baa830f05d41c488150022032c0c384a7053a1b744d54187871220540cb8c5f0cda1874338860302ea16e4008808d04d220a43e38eb30aae156424581f9143a20444048295054e37720bac389102a065c0088e1102e9011e70882d310522012008c07f0712205400887cf0b7226ec5f6866d0c8a023400283e104da0e1c02387f5032e032c40088050a2209741a7880f13c2235c4e58762811b02dc065808d066618043be417f871205fc43081fd10c504fe10b813e81870164061413b8ab604ea0bec225011e1f820b8c2b70389050e01a817081c7038c38c407d984e076c605404780fe202a005c3ad006a03f407f8e6f000a0354392804700161dcc084807d0dd21b8203ec2cf105a22f2005c047075a03f40028725006a0afc0058e6f001e10142cb86e112de)))) (q (q (ReplayFast.packedGroup 6 0x21d202bc0370111009605e8059011a001401280870fd2235402b85e5018a177c04e8605106e3a2c0d781f709161aa443d4087817a0094002819d011a03ac02c8087059e179404d809d106e1aa4115818103f62992043c0370435009604680eb009a0c3c03f801b10260c9c42b802505c6032404382248193006c17187cb02260fca012c849085e009205ec777011a0014178804d01e2032405e810b064e013418780371afe1d343b8876d00b605ec0938775081a10cc336866f0c3a37ac6ee814b05322c1a085c005006e16ec2ae40f1811a0014178803700fe03c420b84330cde37ac701810a81e302340788779021a02e43ba410d8b7201341878dc8817b032405e80f183361dc2064c08d000a0bc4026830f006e16ec20b80f1086619bc3398deb0ba6380c2e181910eda08a406440bd821a1de461e86730ba602f2086c0590ef2013418780370b7630f4336861d0af2086c2ac855705c61dd43b58e990ed9042e3b682290ebd032618b8810817300dc3c2408d800a00dc0308177011a02e43d78c3d0b7203bc3c880c9043503be33985d30187016c05e40b9806e02e2046c037011a02e65908c36811b00140bb8061006e1ebc086821a80c300143d6404d8b0200de08580370a7a081c06880ef09ea13ec27e80050b7602e42bf842d00de0184026808d03c502e608580370a7a081c06880ef018613f400285750ab202e40a9843c806f03bc0618037003626ba01bc4fb0246076c08580ef006e030c10081bb022d048e2dd857f01de00dc08580c3135e006c10381d5022d042e0858123085a155c299853d09ea13f44928a87075204aa091c4f509f6082406381c88217042c27a84fb018e018406184fd000a03f408bc9af0033006411a410b8012001427e82b901fa030c37d8925118e26fc0db8b910f7213144d740ef800a13f407e40c3821616ec06184fd03c2093408580c30df603ba061c4fd09ea13ec063886910ce16e40308243000a06844aa80c30ee1042e00284fd0ab215d407e82ca815f0fbc00d82e3059e02bc12b823504b2089411c810b01d604f42c7828d152a05ec46540af87de02bc16040ff85c627ca07ac2770fd103ce1d681dc8027004c0ac40ed802a08da072c01b04d1038e0a3809e81bb0a34276820c81b30ce4291407b833a01ec08b40cf92fe050a051c9a10145027e00d82ed013e033c12f801b0fda02740b480e31b79033e0e38265021207ba04fc1a304ba05a43eb801b01ba0e14417809f00b636f2033c4890a1a076430d401b807a097406c803d019e006c06f8067047a35fc0248ae880cf00f400d815b0062019a025c03505e5006e06f804b007a006c6bf853d04c60b94076808301ca084c2ff828b038203d2076c263000a061410780010241039601e804b000a06143f585b1003635fc29e82cf07de02bc3f487e50432150c15686ee81530a5c076404b803614dc01e804b0f2202a401a884f01f2355c17282b30106035c0ce812c815300f4131801b1afe14f407580f302aa37c4383404b80360b9401e801b0bfe35fc776853f0a7a037c0e1808305620844097401b809602a407284f709fe01842168d7f007a037c13180ff05a214740b6801b09be0a8413c40ff809602a407284f709fe0184077c42d03e103960b980a9007a098c10780ef01ca078c01a8e6f01fa3bbc07f800501aa27e44168db50245039601e820f04c6012c05482db05a203940c287e901be074c32387df06161e420b9c04b0152037c0aa81a7085a092c0b982930d3905ce02580a9034e14cc29c83d3085a12e401e826304c2083c07780f282ab00f4115404b807a08ac01e804b039103ce6bf87628097037c3588211015203cc10980b31c0e00f40aa8173007a083c0c282630b22152c6bf84e9090203bc025815b140a07a2025c30f142a012c46a81e282e71c14160415581be1ac410880f31afe00f4097c2870662056a079ce070b3a166c054803d000a069427d84fd12c61a741318955089e1f6c0f140a98b2a037c054825104aa08440c1834b01be08f422840a98152037c2ca851d02da006c6bf8a05025d02a605480d9812e037a054c0df0e061654054803501b205542a28dbf02e603cc10d833082b707cc12440d98616084400386c90272036418640a98e06037c054830b007a098c1688a051372078a054c0a902ab09f413f801511f104be07181ca809700d40aa815b009604ba166c88d05da35fc4b380e315a509263f58027098a1be20f9c06b03e6009a110c001109d006e01a85eb00360d5210fc2490ae1007e110801f043d0b2e4aa874f08790b261478b48858b11a40b2413b8ad211ba041c6b1039100460088082801f003c09d40e38022038a005c01100150066008801882bf00440af42c380221b52055c01101550516008814480cb004403240ad801e02b2160c01105f904160088104831b00440c642bb80220eaa0eac00f03a906d600881b4819f0044067412b802204aa072c00f01c90206007808082d300440b4422b802208aa033c01100cd04e6007813884b3004412c418580220612028c01100a10ae600883048567003c38742b1801e17ba157c00f0d650a8e008840a853b00441f4429180221ed207ac00f01e90a360088724850f0044159428580220b82140c0110b1504a6008812884ef00444a8427380223a12138c0110bd9) (q (ReplayFast.packedGroup 6 0x1fc5e5806f17760144074890d0aea2f1446f86b9077a189c32680d3178e093c5a94051800a089c07c810101fe0142080c0f900fe078c0808b0d05120a6c596806f087904060c780f9844e03e403f8023000a2c341188b27020a252207cc005000e03e207fc0050d3a03e602580fc81ef00bc5e64019925203aa001c0030031037600180dc81e3000c16640838006020a005c003001503ae00187ea80cb000c03240e58006205206fc0030581035e001822a81ab000c12c40c98006259a063c0030519031600184ea817b000c60840b98006039205bc00304cd02be00182628157000c56f40a58006095a051c0030485027e00182388133000c11a409380061b02048c003107102260018860810f000c0cb408180061eba03dc003110101e6001885880ef000c41f40738006220a003c001000e23440398c3102020af406a8001006a230c00380770402027c00d8e8b0f320ba203bc07507960004003807302020af42418361021e372c1734075800203f2036c00310f501a6156804880bb046c645405193d609cc103404b80960f5402883ce8097160402580db0a91012e3c4805d000a0f5c0348285087e01e40254069800602ac02a4061800602aa02ec5810006018405581f900b901860bd8061000a01a4025c07f13761e74708804b0549018671d81ac80bb028c191405580920c8c2cf88dd0dd610fc1b583650ff6263c19d89471afe1d2c1fc814f07f501266658ca713fe0d942d0898e8083000c0e4403d833a00d400380f901ae03541368179013e0f34139837f040e000c11a8259044a191c1468e19015e15ea01cc11d020e1d1a019c051006a39bc028815f006a274c017866310dd00be039802f026200cc000803901fa230c01e402f804601cc01a8001007203f4461802f007b0eb405d87be805f088403987bf04de00f415d8041052e00bc622404180e6138201ec1cd0be200ae1478a34804733240158ab5004602846568365194900e60008035044e07e40368840805732941b58cc8804733243d98cc11afe073c5a08bcf004618bc2fe82c5054e325c113805e8047000c6528b4119920dac3798ab5075a0edc1b28cb9195a3b641ab81c8803b04041a840178f82150a006c36b004d00260e3805d02e9000e0018d7f007a000c176803d070a002402a8a890006003404f84b501be074404a8db10f5624b2006c0551bb621e2004c0091862000c0b7859300aa027c5748db51cee013c0248cf71cf2375c0068115010201ea004c38500aa2a2422340038352008c01e8003012e00041fd80170b42017c5be80bf054e03ea001c02301fa005c161822703f62794011803d001200740e784c30b420fec5be87d1017e115435d82a70056059407d83370bea08f42838c43000631aa011c03d0012164c0118039040e08040008ddb00ed00e60458023807a164c00b8031007202246e98023021216840218041090a02441fc856307da01841e384710362031c03a8087013101d601e807505cd02462d087d08113249400b4039802e00e46e9803d133e164c468892507f216840218a9d016e121403083c7130a11c40d88097010f067409f819e807300f400b803901ee02dc492899f075a164c00e809716fa02fc1d183d700b237e415381bf1a4500e62c980311ba6168410b4017802e0e1401e80090b2602dc04b803900ef2ba4081856310e501863cf83f8804306740cf401d835200740108c250112073c030818d010e06246644061870a00742e680399512080200ec089004227940e780610072009c03b868b0bfa007405b8bcc80ef130c31d83fd1b0100e603080890042073c0fc807701760eb401c892280ef00840fc806101122c7c26a8c2109860ef448d8c1680c301fc5e680210476009c004807700c208ca03bc6a9070a0ccc049816680c3096c03b802103f200244ad81ab043a0bd4030897281131d040108c0713ca073c044868b0bfa05945bb808d8002355c0ef40899ad62794261863b1aa100860e784c3044e025c4f280891ad6354460384910c7600843458aed0bfa09cc0b28b768113025c04a8227039e02246128d9b01760ef41dd83af1732367c0528d908113279411384c30112127c31d843b1b02319c2b6823d004d022611381cf0d1617f400e80891bb607ec10c4089839e089c34585fd003a1a243168097040209cc04384d50681021e1d68d5f1bb2248a030c6fb0885016603f878280af011c6408d051a0e2f940f3807f12d204940f181650bf20dcc58d8d00808f2b1c56a8a83008e01ac11d805700b1011e0308a8315a20aec229804701a202ec1d781d103e219d4566406183da2a0c56381e315a20ef402cc0d10175015e56883ad077a0ebc0f182bf1599011e02a8ad3154e17fc1028958807300e4283846d0b7e1aa476683850e2e011c048893a807316f41cf80050e2e00e401b82011dce0fec49d40399bb200e42de839f0e2e12cc023c9cf0fa100e64fc860106660e140f54025817a009401c8057000a0bec02389e6804b015c01240398012018402c80870036099c01c80ff0506041c09b807f000a094c02685bb01d60b4c0d681190ab2176414886150a360ad440780b30bc6202a043c057044a072400d80371d161ac410a8471045901860308057811a01341878059006e16ec0758057023e029c2ed85b91bd60c6c2bc80b91642) (ReplayFast.packedGroup 6 0x299a00ac00d00061824330836b12262be2007c00d055200aa006c009002e00340038015001e000c371894d1ca2018400c400d8012005c00a800f000608040dc800d019e023200ac01500110066001877d054e252200ac017001e000c10086f7003a1532006c00303ea1a8c006806a801f3274004800f002e00640018201117202c400182010076005415b85cb09b614ec37d86ff053e1b6c5744019801e005c29e80030161005e00182070011003e00780170026000c02a8071017601640f288fe801f000c02a800f03ca079c47f400f8026003c05d83ad01b1005e007801715e60ab45b9400f801e237401180190006006c10088b9056e3b9c380401b805202e200cc0030605005e0018902801f000c0e5813503c60ab4111836b1a3d000e0458003001e002c001800f003203840098131002e1bc2007c01b001e001c15c400f801e00842d08b7c8043000c15385a101f5003e00d800f0a7a249446886cf008a30746ec400f8006003c0f182a70b4224c200dc0190e5e063200cc00303ea04c4009871b0316224200bcdf50175000e02f80190572245400b82e712de0514098801300360fe44e089bd01ae000a00dc0130262237c1a283f70175006615c89150032005c0a289250a7a00c44688097047a1d84022834501aa02d404c4019802e05142d08512802f249400b842105ee006200bc1450012005c02f88d1047a00fc02280ed00aa038c0334017828a005c2d681b30033017c46880970041005e09a81310026014c0f18057055a062c68d400f8536018a005c00b054e24da005c2c90879001641b800f106e068c04885b90332005c002830f0eca006441e800b064a1e8420c80ca803300940d14005906e00143b280170c8e01b2002c837107a0134002400f800a003a005c83d001620ac21b87a08017025c00b40058a8e068c00585b70eca001404780a68017002c03b85b90ed238bc0d1400f907a068c41d8091001e06642a381fc802f004c400400f812230f4338869f090e159c06e85470a59002e00287a28003006c0da82cf00360064074808b00020b8c10082a3035e003c0058099014a0fbc01c8ea1013d003e04582010a7e14dc01a89d3000e06ec0dc80750e0a020c776800f055e005c10c824b04ea02a2000c2e70116006c00c800101fa1b8c01e401b8032006c1768019140a006c0784019805e04940a4802f01a2081c02d804b079a1a1c00c80370836025c019405b829200bc068801302221b9a017c05b005e052202dc02f01421902025c04b01ee0492025ccc500262f3401780d100ba328c05d8879075e1a8465b400b8146002c04c404783ea1972004c009008e013400282f1061e016c009804b010e07140bb8c5f064e19bc0de8deb032606840bd815d063605d2025c047004a0026037805b015601a4004837d008e006c02582f101de38c2037c06902ee016c05582f100120df4718815d0cde37ac14085e680d3002402d80470036012c03480c5053a03bc61e406980b602ac21886730ba6011c00d804b0026030c04b81c480130024034406d812e1e82034c06f00b602ac023801b00e61e2c0cc8069009610e433985d30182026c03c80810f4e18dc25f806c80f3011c00d806f0266035c06f84030cea27ba037c05b00e6066403480ab008e006c0258079008210e470486730b3a174c060809b013a0e0c037809080f302043d0809d1ae501ce02d80ab0096021c03981a3063205d2039c05b0096021c24582a306da0d3c06f406980b602ac025827100d2021c0b0864b0ce619fc245836d048e0d3c06f81a280d3016c055804700361e2c138804b087219cc2e980c1013a01a40398865107a160c037c34f09160db2034c271008e006c02d80ab087219cc2e980c1013a026c3c580690096122c02d801301ca10dc04480911caa01e2034c05b0832011c00d80ab04e210e433985d30182027404d804b0f1601a41b6806d869e019a034c4a70e92022425f809080cf0e0c020405b9afe011c0b8802510fe019c0a088d3009609c403685b10416217c3248837097e02cc02d8013102614c403540678026204c04b87ac80a30a5455e40479afe012c023808700f602f402d8050808f0a8c6bf80c9009601a405c80f504d602bc2ff8093001224440948a2900ce2874023834f09d205fc07482b702a101a6151806910fa05ac3bd8c5f111a0652034cd7f00960b7417680470013012c02d800880a30bb4023404b809614a4078404b8fd203ac02587ef0b621d3405c8a1b038d012e3f68025038d00a6294802880930dac4e040038006028a014c48d0031008e1228b76802700a442080230062089c6e88041002612fc2254023805201fc011877d04760522014c02900fe089c0fc80548053089c02f83dd044e017c025853d0092208403f822700520cca025ca0500fe008c024805101d612740c3875d00961ff2028c22700be081a025c5b914350126028806f00fe03a40348049044e012c1918bc113122f2c19c8dcf178e0534313406f80fe01bc0028227019a2efc5e08413045e04141b58a7e819b01fc028806f000a089c1538841020a1df2037c07f00a203a4002822700de033448680d304620a546228105154a0dac46f40d380de01fc02880e9121a03e41d688df0de6189c3268bbb17962f140698bc7078e0144074807f068903e60028227050a))) (q (q (ReplayFast.packedGroup 4 0x764cd801c805f00cc01781210095000e0018676800b087c0024057800601f2029c0030c8101460018148809b09ec002404b8482031a024c76100090116001870a807f000c48b403d800602fa01dc2410ded00e60018b1c806f000c10c40358482038a019c241014500be12080988057000c51f402980061f52012c0031631008e0018b148043000c5e4401d80062c3200dc003177d00660018bbc802f000c54540158006303a007c003162d003610880048017000c5f9400797e2000e0048003040e002c00a800d1232009c003800e802b005400380010026073c00b80bb075a242c06d8478802f0054003800b001a337c14b8d6c802b002c00981cf001a000c10087f1017600743478675036d002e006801500320034005836b002d006600080070c45005600d8019000e005200cc01b00320034024401b80060004010853d0046006c3c980b68037073c00d40238002000c00688df06d61d6a00dc0130002008429e8003003e223c2fc83730bf618b4231823d00460a54012836b069a006c53180f30945009600688df0ffe124c59440238006007c231800d004a0dac0114025801a237c3ff849318a5008e5338abf077a0d32010c00d00061c1a00ec00d0006055a00dc00d0006058a00cc00d000601445384017801a000c03582a7051e) (ReplayFast.packedGroup 3 0x25404b8085015a001400680e70272003c11e8919007e13141b5891b002d003e0df823e801b136c15b803b11d200343e94005808a001416340078016009c0fd80070b4200f2003c031000a374c49280071bb20f1c02080ad07f1001e2d0802b044e015c00a8007008e0aac262800f004500564928031000a08f4024803500c9003e01c8365001e0054016813a804f01442d08052800b0024002803d000a1684022400580160b8c76d84710a7e000401382010e0e00dc3e98ee703ae00ec00240278002002c1718edb00aa11c40fd89250b42144c689827d045200c41ea802f0099002e15c8206800f001c01383650015)) (q (ReplayFast.packedGroup 2 0x2a000c021000a000c16780130022000c000853d00a9000e01080050026000c7088018800700040ff8019087e081c001801d0a6614e402189250036014c49e8202800b00240068007000900360be8004800f000402240058016009c11380070402011400f80370052013c73b8a890cea3b9c1f283e3004a) (ReplayFast.packedGroup 0 0x24002800100c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21989 : (runProg 6 (evenMask 217) (s21989,get4 s21989 0) p21989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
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
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h36 h44 h70 h76 h82 h88 h90 h96 h100 h102 h104 h112 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u101 := (R u104 (R u102 (R u70 Z1954 70) 102) 104)
  have u98 := (R u104 (R u102 (R u70 Z1963 70) 102) 104)
  have u110 := (R u104 (R u102 (R u70 Z1965 70) 102) 104)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21989 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5316 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z6563 u98 98) u118 118),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R (R Z2342 u101 101) u110 110),(R (R Z7251 u82 82) u98 98),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,Z3501⟩,⟨⟨(R u70 Z281 70),(R (R Z5750 u32 32) u96 96),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R Z1285 u90 90),(R Z6751 u82 82),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2635 113),(R (R Z7502 u88 88) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3794⟩,⟨⟨(R Z510 u90 90),(R Z6163 u118 118),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1491,(R (R Z6875 u44 44) u116 116),Z1491,Z1491⟩,⟨Z3008,(R (R Z7644 u98 98) u101 101),Z3008,Z3008⟩,(R (R (R Z4538 u32 32) u96 96) u112 112)⟩,⟨⟨(R u79 Z750 79),(R (R Z6363 u88 88) u98 98),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2013 104),(R Z7142 u116 116),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R (R Z7812 u101 101) u110 110) u116 116),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩,(R Z5037 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5404 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1072,Z6600,Z1072,Z1072⟩,⟨Z2401,(R (R (R Z7287 u82 82) u110 110) u116 116),Z2401,Z2401⟩,Z3595⟩,⟨⟨(R u15 Z315 15),(R Z5975 u88 88),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1302 26),(R Z6790 u116 116),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2777 u38 38),(R (R (R Z7527 u88 88) u98 98) u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3861⟩,⟨⟨(R Z590 u44 44),(R (R Z6195 u82 82) u98 98),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u26 Z1519 26),(R (R Z7051 u82 82) u118 118),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u127 Z3057 127),(R Z7688 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4788 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6432 u44 44),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2121,(R Z7176 u82 82),Z2121,Z2121⟩,(R u127 Z3256 127),(R (R Z5091 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5600 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,(R (R Z6682 u44 44) u118 118),Z1129,Z1129⟩,⟨(R u113 Z2525 113),(R (R Z7389 u44 44) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3666⟩,⟨⟨(R Z378 u40 40),(R Z6019 u116 116),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1381,(R Z6815 u116 116),Z1381,Z1381⟩,⟨Z2855,(R (R (R Z7559 u44 44) u88 88) u118 118),Z2855,Z2855⟩,(R Z4060 u76 76)⟩,⟨⟨Z671,(R (R Z6228 u82 82) u118 118),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7093 u88 88) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z3118 u116 116),(R Z7729 u110 110),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R Z4914 u76 76)⟩,⟨⟨Z960,(R Z6476 u44 44),Z960,Z960⟩,⟨Z2156,(R (R (R Z7205 u82 82) u88 88) u98 98),Z2156,Z2156⟩,(R (R Z3316 u96 96) u112 112),(R Z5189 u112 112)⟩⟩,⟨⟨⟨Z179,(R (R Z5729 u32 32) u96 96),Z179,Z179⟩,⟨Z1189,(R Z6731 u82 82),Z1189,Z1189⟩,⟨(R u49 Z2544 49),(R (R Z7451 u98 98) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3724⟩,⟨⟨(R u65 Z449 65),Z6126,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,(R Z6835 u110 110),Z1414,Z1414⟩,⟨(R u113 Z2955 113),(R (R Z7595 u98 98) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4292⟩,⟨⟨(R Z720 u110 110),Z6290,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1815 u100 100),Z7117,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z3165 127),(R (R (R Z7761 u44 44) u98 98) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4945 u76 76)⟩,⟨⟨Z980,(R Z6534 u98 98),Z980,Z980⟩,⟨Z2219,(R Z7226 u82 82),Z2219,Z2219⟩,Z3437,(R (R Z5260 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5352 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R Z6568 u98 98),Z1023,Z1023⟩,⟨Z2349,(R (R (R Z7255 u82 82) u98 98) u118 118),Z2349,Z2349⟩,Z3536⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z5846,(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u26 Z1290 26),(R Z6755 u82 82),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2665,(R (R Z7508 u88 88) u110 110),Z2665,Z2665⟩,Z3816⟩,⟨⟨(R u15 Z519 15),(R Z6171 u82 82),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1496,(R (R Z6881 u116 116) u118 118),Z1496,Z1496⟩,⟨(R Z3015 u90 90),(R Z7651 u98 98),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R (R Z4548 u32 32) u96 96)⟩,⟨⟨(R u79 Z754 79),(R (R Z6392 u88 88) u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z7160 u116 116),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z3237 63),(R Z7836 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z5049 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5440,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R (R Z6620 u101 101) u116 116),Z1077,Z1077⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7292 u82 82) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3635⟩,⟨⟨(R u79 Z334 79),Z5987,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1306 26),(R Z6795 u88 88),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u63 Z2814 63),(R (R Z7534 u44 44) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3874⟩,⟨⟨(R u15 Z622 15),(R Z6200 u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1536,(R Z7072 u98 98),Z1536,Z1536⟩,⟨Z3071,(R (R Z7695 u98 98) u118 118),Z3071,Z3071⟩,(R (R Z4838 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6440 u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2134,(R (R Z7185 u82 82) u116 116),Z2134,Z2134⟩,(R u127 Z3260 127),(R (R Z5141 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5604 u32 32) u96 96) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R (R Z6691 u110 110) u116 116),Z1167,Z1167⟩,⟨(R u113 Z2529 113),(R Z7400 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3684⟩,⟨⟨(R u70 Z390 70),Z6027,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1390,Z6820,Z1390,Z1390⟩,⟨(R Z2883 u40 40),(R (R (R Z7564 u88 88) u116 116) u118 118),(R Z2883 u40 40),(R Z2883 u40 40)⟩,(R (R Z4148 u32 32) u96 96)⟩,⟨⟨(R Z693 u6 6),Z6242,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7097 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z3123 u116 116),(R (R Z7736 u44 44) u98 98),(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R Z4921 u76 76)⟩,⟨⟨Z966,Z6492,Z966,Z966⟩,⟨Z2166,(R (R (R Z7210 u44 44) u82 82) u88 88),Z2166,Z2166⟩,Z3324,Z5200⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5735 u32 32) u96 96),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1198,Z6736,Z1198,Z1198⟩,⟨(R u49 Z2548 49),(R (R Z7481 u44 44) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3746⟩,⟨⟨Z459,(R Z6132 u98 98),Z459,Z459⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z6843 u44 44) u98 98),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2965,(R Z7611 u101 101),Z2965,Z2965⟩,Z4312⟩,⟨⟨(R u15 Z731 15),(R Z6310 u98 98),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1828 36),(R Z7125 u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z3194,(R (R Z7765 u98 98) u110 110),Z3194,Z3194⟩,(R Z4964 u76 76)⟩,⟨⟨Z984,(R (R Z6539 u98 98) u101 101),Z984,Z984⟩,⟨Z2238,(R (R Z7233 u44 44) u82 82),Z2238,Z2238⟩,Z3454,(R (R (R Z5264 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5368 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1051,(R Z6584 u44 44),Z1051,Z1051⟩,⟨Z2355,(R (R Z7262 u82 82) u116 116),Z2355,Z2355⟩,Z3547⟩,⟨⟨(R u70 Z290 70),Z5958,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u26 Z1294 26),(R (R Z6762 u82 82) u118 118),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u49 Z2706 49),(R (R Z7512 u88 88) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3829⟩,⟨⟨(R u79 Z555 79),(R (R Z6180 u82 82) u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1505 26),(R Z7041 u82 82),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u63 Z3024 63),(R (R Z7662 u44 44) u101 101),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4735 u76 76)⟩,⟨⟨(R u15 Z760 15),Z6404,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2104,(R (R Z7165 u44 44) u118 118),Z2104,Z2104⟩,⟨(R u127 Z3248 127),(R (R Z7840 u116 116) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z5062 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z5457 u32 32) u96 96),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1083,(R Z6659 u110 110),Z1083,Z1083⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z7317 u88 88) u116 116),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3642⟩,⟨⟨(R u79 Z344 79),Z5996,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,(R (R Z6802 u88 88) u110 110),Z1343,Z1343⟩,⟨(R u127 Z2837 127),(R (R (R Z7541 u44 44) u88 88) u101 101),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3880⟩,⟨⟨(R u79 Z647 79),(R (R Z6216 u44 44) u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z7084 u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z3097 u44 44),(R Z7702 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z4854 u32 32) u96 96)⟩,⟨⟨Z922,(R Z6454 u98 98),Z922,Z922⟩,⟨Z2142,(R Z7193 u82 82),Z2142,Z2142⟩,(R u63 Z3266 63),(R (R Z5146 u32 32) u96 96)⟩⟩,⟨⟨⟨Z139,Z5627,Z139,Z139⟩,⟨(R Z1177 u88 88),(R Z6699 u110 110),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2534 113),Z7412,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3703⟩,⟨⟨(R u1 Z415 1),Z6106,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1396 26),(R Z6825 u110 110),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2920 49),Z7577,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4256⟩,⟨⟨(R Z697 u6 6),Z6250,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u36 Z1770 36),(R Z7105 u118 118),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z3140 63),(R (R (R Z7745 u98 98) u101 101) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4930 u76 76)⟩,⟨⟨Z971,Z6500,Z971,Z971⟩,⟨(R (R Z2184 u98 98) u110 110),(R (R Z7214 u82 82) u88 88),(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,Z3394,Z5205⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5741 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,(R Z6743 u44 44),Z1235,Z1235⟩,⟨(R (R (R (R Z2593 u82 82) u98 98) u116 116) u118 118),(R Z7490 u88 88),(R (R (R (R Z2593 u82 82) u98 98) u116 116) u118 118),(R (R (R (R Z2593 u82 82) u98 98) u116 116) u118 118)⟩,Z3760⟩,⟨⟨(R u26 Z478 26),(R Z6150 u44 44),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1471,(R Z6847 u98 98),Z1471,Z1471⟩,⟨(R u26 Z2984 26),(R Z7632 u118 118),(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R u79 Z742 79),(R Z6343 u118 118),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1892 u38 38),(R Z7131 u98 98),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3200,(R (R Z7774 u101 101) u118 118),Z3200,Z3200⟩,(R (R (R Z5005 u32 32) u76 76) u96 96)⟩,⟨⟨Z988,(R (R Z6551 u44 44) u98 98),Z988,Z988⟩,⟨(R (R Z2289 u100 100) u112 112),(R (R Z7238 u82 82) u98 98),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3462,(R Z5294 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5372 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1063,(R Z6591 u116 116),Z1063,Z1063⟩,⟨Z2364,(R (R Z7279 u82 82) u110 110),Z2364,Z2364⟩,Z3578⟩,⟨⟨(R u70 Z294 70),(R Z5963 u82 82),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R u26 Z1298 26),(R Z6774 u44 44),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2744 113),(R Z7521 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3847⟩,⟨⟨Z586,(R Z6188 u82 82),Z586,Z586⟩,⟨Z1509,(R Z7047 u82 82),Z1509,Z1509⟩,⟨(R u127 Z3049 127),(R (R Z7682 u110 110) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4773 u32 32) u96 96)⟩,⟨⟨(R u15 Z767 15),(R Z6412 u98 98),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2112,(R (R Z7170 u116 116) u118 118),Z2112,Z2112⟩,⟨(R u127 Z3252 127),(R (R Z7847 u44 44) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z5071⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5461 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1091,Z6670,Z1091,Z1091⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7351 u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3656⟩,⟨⟨Z359,(R Z6012 u44 44),Z359,Z359⟩,⟨Z1370,(R Z6808 u98 98),Z1370,Z1370⟩,⟨(R u127 Z2847 127),(R (R Z7555 u88 88) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R (R Z4006 u32 32) u96 96)⟩,⟨⟨(R u79 Z658 79),(R (R Z6223 u82 82) u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7089 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z3109,(R (R Z7724 u44 44) u116 116),Z3109,Z3109⟩,(R (R Z4858 u32 32) u96 96)⟩,⟨⟨Z949,Z6460,Z949,Z949⟩,⟨Z2146,(R (R Z7200 u82 82) u118 118),Z2146,Z2146⟩,(R u63 Z3272 63),Z5175⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z5660 u32 32) u96 96),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1183,(R Z6707 u116 116),Z1183,Z1183⟩,⟨(R u113 Z2540 113),(R Z7441 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3710⟩,⟨⟨(R u65 Z440 65),Z6119,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R Z6829 u98 98),Z1404,Z1404⟩,⟨(R u113 Z2946 113),Z7587,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4272 u32 32) u96 96)⟩,⟨⟨(R u70 Z708 70),Z6260,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1809,(R Z7110 u101 101),Z1809,Z1809⟩,⟨(R u127 Z3154 127),(R (R Z7757 u98 98) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4934 u76 76)⟩,⟨⟨Z976,(R Z6524 u116 116),Z976,Z976⟩,⟨Z2204,(R Z7218 u82 82),Z2204,Z2204⟩,Z3432,Z5219⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5746 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1277,Z6747,Z1277,Z1277⟩,⟨(R u49 Z2610 49),(R (R Z7498 u88 88) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3764⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z6158 u116 116),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1480,Z6855,Z1480,Z1480⟩,⟨Z2997,(R Z7640 u116 116),Z2997,Z2997⟩,(R (R Z4528 u32 32) u96 96)⟩,⟨⟨(R u79 Z746 79),(R Z6352 u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,(R (R Z7135 u98 98) u118 118),Z1977,Z1977⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z7791 u110 110) u116 116),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩,(R (R (R Z5009 u32 32) u76 76) u96 96)⟩,⟨⟨Z996,(R (R Z6558 u98 98) u116 116),Z996,Z996⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R Z7245 u82 82) u116 116),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3491,(R Z5307 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5323 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R Z6564 u98 98) u118 118),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R (R Z2343 u101 101) u110 110),(R (R (R Z7252 u44 44) u82 82) u98 98),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,Z3510⟩,⟨⟨(R u102 (R u70 Z282 70) 102),(R (R Z5751 u32 32) u96 96),(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨(R Z1286 u90 90),(R Z6752 u82 82),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2636 113),(R (R Z7504 u88 88) u101 101),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3810⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6166,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1493,(R Z6877 u44 44),Z1493,Z1493⟩,⟨Z3012,(R (R Z7647 u44 44) u98 98),Z3012,Z3012⟩,(R (R (R Z4540 u32 32) u96 96) u112 112)⟩,⟨⟨(R u79 Z751 79),(R (R Z6364 u88 88) u98 98),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2029 u101 101),Z7144,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R (R Z7815 u101 101) u116 116) u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩,(R (R Z5038 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5407,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1074,(R (R Z6611 u44 44) u101 101),Z1074,Z1074⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3613⟩,⟨⟨(R u15 Z320 15),Z5979,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1303 26),(R Z6791 u118 118),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2778 u38 38),(R (R (R Z7528 u88 88) u98 98) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3863⟩,⟨⟨(R Z591 u44 44),(R (R Z6196 u82 82) u98 98),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1520,(R Z7052 u82 82),Z1520,Z1520⟩,⟨(R u127 Z3061 127),(R (R Z7692 u44 44) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4802 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6434 u110 110),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2130,(R Z7177 u82 82),Z2130,Z2130⟩,(R u127 Z3257 127),Z5100⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5601 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1130,(R (R Z6683 u44 44) u118 118),Z1130,Z1130⟩,⟨(R u113 Z2526 113),(R Z7391 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3670⟩,⟨⟨(R (R Z379 u6 6) u40 40),(R Z6020 u116 116),(R (R Z379 u6 6) u40 40),(R (R Z379 u6 6) u40 40)⟩,⟨Z1382,(R Z6816 u118 118),Z1382,Z1382⟩,⟨Z2859,(R (R Z7560 u44 44) u88 88),Z2859,Z2859⟩,(R (R (R Z4078 u32 32) u76 76) u96 96)⟩,⟨⟨Z678,(R Z6230 u82 82),Z678,Z678⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7094 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z3119 u116 116),(R (R Z7730 u116 116) u118 118),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4916 u76 76)⟩,⟨⟨Z961,(R Z6482 u116 116),Z961,Z961⟩,⟨(R Z2159 u44 44),(R (R Z7206 u82 82) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3317,Z5195⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5730 u32 32) u96 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1192,Z6733,Z1192,Z1192⟩,⟨(R u49 Z2545 49),(R Z7458 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3735⟩,⟨⟨(R u65 Z450 65),Z6128,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1429,(R Z6836 u116 116),Z1429,Z1429⟩,⟨(R u113 Z2956 113),(R Z7596 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4298 u112 112)⟩,⟨⟨(R u15 Z726 15),Z6292,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,(R Z7118 u98 98),Z1817,Z1817⟩,⟨(R u127 Z3166 127),(R (R Z7762 u44 44) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4951 u76 76)⟩,⟨⟨Z981,(R Z6535 u98 98),Z981,Z981⟩,⟨Z2223,(R Z7227 u82 82),Z2223,Z2223⟩,Z3439,(R (R Z5261 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5365 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R Z6570 u101 101),Z1025,Z1025⟩,⟨Z2351,(R (R Z7256 u82 82) u98 98),Z2351,Z2351⟩,Z3538⟩,⟨⟨(R u70 Z287 70),(R Z5849 u112 112),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u26 Z1291 26),(R (R Z6756 u82 82) u101 101),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u36 Z2666 36),(R (R Z7509 u88 88) u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3817⟩,⟨⟨(R u15 Z531 15),(R Z6172 u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1497,(R Z6882 u116 116),Z1497,Z1497⟩,⟨(R Z3016 u90 90),(R Z7655 u44 44),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R (R Z4550 u32 32) u96 96)⟩,⟨⟨(R u79 Z755 79),(R (R Z6395 u88 88) u118 118),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z7162,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u63 Z3238 63),(R (R Z7837 u110 110) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z5050 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5443 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1078,(R (R Z6623 u101 101) u118 118),Z1078,Z1078⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7296,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3637⟩,⟨⟨(R u79 Z340 79),(R Z5990 u98 98),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1307 26),(R (R Z6796 u88 88) u98 98),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u63 Z2815 63),(R (R Z7536 u88 88) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3875⟩,⟨⟨(R u15 Z634 15),(R Z6210 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1546,(R Z7080 u118 118),Z1546,Z1546⟩,⟨(R Z3094 u44 44),(R Z7696 u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4851 u32 32) u96 96)⟩,⟨⟨(R u26 Z875 26),(R Z6442 u118 118),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2135,(R (R Z7186 u82 82) u118 118),Z2135,Z2135⟩,(R u127 Z3261 127),(R (R Z5143 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5605 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1168,(R (R Z6692 u110 110) u116 116),Z1168,Z1168⟩,⟨(R u113 Z2530 113),(R (R Z7406 u44 44) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3686⟩,⟨⟨(R u104 (R u70 Z392 70) 104),(R Z6102 u82 82),(R u104 (R u70 Z392 70) 104),(R u104 (R u70 Z392 70) 104)⟩,⟨Z1392,(R Z6821 u101 101),Z1392,Z1392⟩,⟨(R Z2884 u40 40),(R (R Z7565 u88 88) u116 116),(R Z2884 u40 40),(R Z2884 u40 40)⟩,(R (R Z4210 u32 32) u96 96)⟩,⟨⟨Z694,Z6244,Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7098,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3124,(R (R Z7737 u98 98) u110 110),Z3124,Z3124⟩,(R Z4924 u76 76)⟩,⟨⟨Z967,(R Z6494 u98 98),Z967,Z967⟩,⟨Z2172,(R (R (R Z7211 u82 82) u88 88) u110 110),Z2172,Z2172⟩,Z3326,Z5202⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5736 u32 32) u96 96),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1201,(R Z6738 u98 98),Z1201,Z1201⟩,⟨(R u49 Z2549 49),(R Z7482 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3756⟩,⟨⟨(R u26 Z471 26),Z6135,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z6844 u98 98) u110 110),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2977,(R (R Z7624 u44 44) u116 116),Z2977,Z2977⟩,(R (R Z4326 u32 32) u96 96)⟩,⟨⟨(R u15 Z732 15),(R Z6312 u98 98),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1834 36),(R Z7126 u118 118),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z3196,(R (R (R Z7766 u98 98) u116 116) u118 118),Z3196,Z3196⟩,(R (R (R Z4980 u32 32) u76 76) u96 96)⟩,⟨⟨Z985,(R (R Z6540 u98 98) u101 101),Z985,Z985⟩,⟨Z2240,(R (R Z7235 u82 82) u116 116),Z2240,Z2240⟩,Z3456,(R (R Z5265 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5369 u32 32) u96 96) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1052,(R Z6587 u110 110),Z1052,Z1052⟩,⟨Z2358,(R (R Z7263 u82 82) u118 118),Z2358,Z2358⟩,Z3566⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z5959,(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨(R u26 Z1295 26),(R Z6763 u82 82),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u49 Z2707 49),(R (R Z7517 u44 44) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3830⟩,⟨⟨(R u79 Z556 79),(R Z6182 u82 82),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1506 26),(R Z7042 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 Z3025 63),(R (R Z7678 u44 44) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R (R Z4740 u32 32) u76 76) u96 96)⟩,⟨⟨(R u15 Z762 15),Z6406,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2105,(R (R Z7167 u110 110) u116 116),Z2105,Z2105⟩,⟨(R u127 Z3249 127),(R (R (R Z7843 u44 44) u110 110) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z5066⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5458 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1085,(R Z6663 u116 116),Z1085,Z1085⟩,⟨(R (R Z2476 u40 40) u44 44),Z7321,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3644⟩,⟨⟨(R u79 Z346 79),(R Z5999 u101 101),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1364,(R (R Z6803 u88 88) u116 116),Z1364,Z1364⟩,⟨(R u127 Z2840 127),(R (R Z7552 u44 44) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3881⟩,⟨⟨(R u79 Z648 79),(R (R Z6218 u82 82) u110 110),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z7085 u88 88) u98 98),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z3100,(R Z7703 u118 118),Z3100,Z3100⟩,(R (R (R Z4855 u32 32) u96 96) u112 112)⟩,⟨⟨Z940,(R Z6455 u98 98),Z940,Z940⟩,⟨Z2143,(R (R Z7197 u44 44) u82 82),Z2143,Z2143⟩,(R u63 Z3267 63),(R (R Z5147 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5656 u32 32) u96 96),Z141,Z141⟩,⟨(R Z1179 u88 88),(R (R Z6703 u116 116) u118 118),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2535 113),(R Z7413 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3704⟩,⟨⟨(R u1 Z426 1),Z6110,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1397 26),(R Z6826 u116 116),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2932 49),(R Z7578 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4262⟩,⟨⟨(R u70 Z702 70),(R Z6255 u98 98),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1783,Z7106,Z1783,Z1783⟩,⟨(R u127 Z3151 127),(R (R Z7754 u44 44) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4931 u76 76)⟩,⟨⟨Z972,(R Z6514 u44 44),Z972,Z972⟩,⟨(R Z2185 u110 110),(R Z7215 u82 82),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3395,Z5206⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z5743 u32 32) u96 96) u112 112),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u26 Z1236 26),(R Z6744 u110 110),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2594,(R (R Z7491 u88 88) u98 98),Z2594,Z2594⟩,Z3761⟩,⟨⟨Z481,(R Z6151 u44 44),Z481,Z481⟩,⟨Z1473,(R Z6851 u44 44),Z1473,Z1473⟩,⟨Z2986,(R Z7633 u98 98),Z2986,Z2986⟩,(R (R Z4470 u32 32) u96 96)⟩,⟨⟨(R u79 Z743 79),Z6346,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1894 u38 38),(R (R Z7132 u44 44) u98 98),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3203,(R (R Z7787 u44 44) u110 110),Z3203,Z3203⟩,(R (R (R Z5006 u32 32) u76 76) u96 96)⟩,⟨⟨Z989,(R (R Z6552 u44 44) u98 98),Z989,Z989⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z7239 u82 82),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3465,Z5297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5393 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,(R Z6592 u116 116),Z1064,Z1064⟩,⟨Z2367,(R (R (R Z7284 u44 44) u82 82) u116 116),Z2367,Z2367⟩,Z3579⟩,⟨⟨Z300,(R Z5964 u82 82),Z300,Z300⟩,⟨(R u26 Z1299 26),(R Z6776 u116 116),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R (R Z2750 u101 101) u118 118),(R (R Z7522 u88 88) u98 98),(R (R Z2750 u101 101) u118 118),(R (R Z2750 u101 101) u118 118)⟩,Z3854⟩,⟨⟨(R Z587 u44 44),(R Z6190 u82 82),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1510,(R (R Z7048 u44 44) u82 82),Z1510,Z1510⟩,⟨(R u127 Z3050 127),(R Z7684 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4780 u112 112)⟩,⟨⟨(R u79 Z786 79),Z6414,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2113,(R Z7171 u116 116),Z2113,Z2113⟩,⟨(R u127 Z3253 127),(R (R (R Z7849 u110 110) u116 116) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z5072⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5462 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1094,(R (R Z6675 u44 44) u110 110),Z1094,Z1094⟩,⟨(R u49 Z2510 49),Z7352,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3661⟩,⟨⟨(R (R Z375 u6 6) u40 40),(R Z6015 u110 110),(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨Z1371,Z6809,Z1371,Z1371⟩,⟨(R u127 Z2849 127),(R Z7556 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R Z4008 u32 32) u96 96)⟩,⟨⟨(R u79 Z659 79),(R (R Z6224 u82 82) u116 116),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7090 u44 44) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z3110,(R Z7726 u44 44),Z3110,Z3110⟩,(R Z4904 u76 76)⟩,⟨⟨Z950,(R Z6464 u101 101),Z950,Z950⟩,⟨Z2153,(R (R Z7202 u82 82) u88 88),Z2153,Z2153⟩,(R u127 Z3291 127),Z5177⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5661 u32 32) u96 96),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1185,(R Z6708 u116 116),Z1185,Z1185⟩,⟨Z2541,(R Z7442 u118 118),Z2541,Z2541⟩,Z3716⟩,⟨⟨(R u65 Z441 65),Z6120,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1408 26),Z6830,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2947 113),(R Z7588 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4282⟩,⟨⟨Z709,(R Z6276 u44 44),Z709,Z709⟩,⟨(R Z1812 u100 100),(R Z7113 u44 44),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z3162 127),(R Z7758 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4935 u76 76)⟩,⟨⟨Z977,(R Z6527 u118 118),Z977,Z977⟩,⟨(R Z2212 u44 44),(R (R Z7222 u44 44) u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3433,(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z5747 u32 32) u96 96) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1280,(R Z6748 u82 82),Z1280,Z1280⟩,⟨(R u113 Z2632 113),(R (R Z7499 u88 88) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3765⟩,⟨⟨(R Z507 u76 76),(R Z6159 u116 116),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1481,(R (R Z6860 u101 101) u116 116),Z1481,Z1481⟩,⟨Z3002,(R Z7641 u118 118),Z3002,Z3002⟩,(R (R Z4532 u32 32) u96 96)⟩,⟨⟨(R u79 Z747 79),(R Z6354 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2002 u40 40),(R Z7136 u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3225 u118 118),(R (R Z7792 u110 110) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩,(R (R (R Z5010 u32 32) u76 76) u96 96)⟩,⟨⟨Z1004,(R (R Z6559 u98 98) u116 116),Z1004,Z1004⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z7246 u82 82) u118 118),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3495,(R Z5308 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5341 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z6566 u98 98),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z2344 u110 110),(R (R (R Z7253 u82 82) u98 98) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3512⟩,⟨⟨(R u102 (R u70 Z283 70) 102),(R (R Z5752 u32 32) u96 96),(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1287,(R Z6753 u82 82),Z1287,Z1287⟩,⟨(R Z2645 u116 116),(R Z7506 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3811⟩,⟨⟨Z512,Z6168,Z512,Z512⟩,⟨Z1494,(R (R Z6878 u110 110) u116 116),Z1494,Z1494⟩,⟨(R Z3013 u90 90),(R (R Z7649 u98 98) u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z4544 u32 32) u96 96)⟩,⟨⟨(R u79 Z752 79),(R Z6366 u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z7158 u44 44),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z3233 63),(R (R Z7833 u44 44) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z5040 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5416,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1075,(R (R Z6615 u101 101) u110 110),Z1075,Z1075⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3620⟩,⟨⟨(R u79 Z328 79),Z5983,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1304 26),(R Z6793 u88 88),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2779 u38 38),(R (R (R Z7529 u88 88) u98 98) u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3866⟩,⟨⟨Z618,(R Z6198 u82 82),Z618,Z618⟩,⟨Z1534,Z7057,Z1534,Z1534⟩,⟨(R u127 Z3062 127),(R (R Z7693 u98 98) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4810⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6438 u116 116),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2131,(R (R Z7183 u44 44) u82 82),Z2131,Z2131⟩,(R u127 Z3258 127),(R (R Z5116 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5602 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1135,(R Z6686 u44 44),Z1135,Z1135⟩,⟨(R u113 Z2527 113),(R Z7398 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3680⟩,⟨⟨(R u70 Z380 70),(R Z6023 u118 118),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1388,Z6817,Z1388,Z1388⟩,⟨Z2872,(R (R (R Z7561 u88 88) u110 110) u116 116),Z2872,Z2872⟩,(R (R (R Z4080 u32 32) u76 76) u96 96)⟩,⟨⟨Z684,(R Z6231 u82 82),Z684,Z684⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7095,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z3121 u116 116),(R Z7731 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4917 u76 76) u112 112)⟩,⟨⟨Z964,(R Z6483 u116 116),Z964,Z964⟩,⟨(R Z2162 u44 44),(R (R (R Z7207 u82 82) u88 88) u101 101),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3318,Z5196⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5731 u32 32) u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1194,(R Z6734 u88 88),Z1194,Z1194⟩,⟨(R u49 Z2546 49),(R Z7459 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3742⟩,⟨⟨(R u65 Z452 65),(R Z6130 u98 98),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6837 u118 118),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2958 113),(R Z7602 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4300 u112 112)⟩,⟨⟨(R u15 Z727 15),Z6298,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1821 36),(R Z7123 u44 44),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z3175,(R (R (R Z7763 u98 98) u110 110) u116 116),Z3175,Z3175⟩,(R (R (R Z4955 u32 32) u76 76) u96 96)⟩,⟨⟨Z982,(R Z6536 u98 98),Z982,Z982⟩,⟨Z2224,(R (R Z7228 u82 82) u98 98),Z2224,Z2224⟩,Z3451,(R (R Z5262 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5366 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1026,Z6579,Z1026,Z1026⟩,⟨Z2352,(R (R Z7260 u44 44) u82 82),Z2352,Z2352⟩,Z3545⟩,⟨⟨(R u102 (R u70 Z288 70) 102),(R Z5865 u112 112),(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u26 Z1292 26),(R (R Z6759 u44 44) u82 82),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u36 Z2667 36),(R (R Z7510 u88 88) u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3823⟩,⟨⟨(R u79 Z550 79),(R Z6174 u82 82),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,(R (R Z7039 u82 82) u88 88),Z1499,Z1499⟩,⟨(R Z3017 u90 90),(R Z7656 u110 110),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R (R Z4552 u32 32) u96 96)⟩,⟨⟨(R u79 Z757 79),(R Z6398 u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2083,(R (R Z7163 u44 44) u110 110),Z2083,Z2083⟩,⟨(R u63 Z3241 63),(R (R Z7838 u110 110) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R (R Z5053 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5451,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1080,(R Z6627 u101 101),Z1080,Z1080⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7308 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3639⟩,⟨⟨(R u79 Z341 79),(R Z5991 u98 98),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1308 26),(R Z6797 u88 88),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u63 Z2826 63),(R (R Z7537 u88 88) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3878⟩,⟨⟨(R u79 Z645 79),(R (R Z6214 u44 44) u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z7082 u88 88),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R Z3095 u44 44),(R Z7700 u44 44),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R (R Z4852 u32 32) u96 96)⟩,⟨⟨Z887,Z6448,Z887,Z887⟩,⟨Z2136,(R (R Z7188 u82 82) u88 88),Z2136,Z2136⟩,(R u127 Z3263 127),(R (R (R Z5144 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5606 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1171,(R (R Z6695 u110 110) u118 118),Z1171,Z1171⟩,⟨(R u113 Z2531 113),(R (R Z7408 u88 88) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3697⟩,⟨⟨(R u104 (R u70 Z394 70) 104),(R Z6103 u82 82),(R u104 (R u70 Z394 70) 104),(R u104 (R u70 Z394 70) 104)⟩,⟨Z1393,Z6823,Z1393,Z1393⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z7567,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,(R (R Z4212 u32 32) u96 96)⟩,⟨⟨(R Z695 u6 6),Z6246,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1737 u38 38),(R Z7102 u44 44),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z3127 63),(R (R Z7739 u98 98) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R (R Z4926 u32 32) u76 76) u96 96)⟩,⟨⟨Z969,(R Z6495 u98 98),Z969,Z969⟩,⟨Z2178,(R (R (R Z7212 u82 82) u88 88) u116 116),Z2178,Z2178⟩,Z3327,Z5203⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z5739 u32 32) u96 96) u112 112),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1203 u32 32),Z6739,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u49 Z2550 49),(R Z7488 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3758⟩,⟨⟨Z472,Z6136,Z472,Z472⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z6845 u98 98) u116 116),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u26 Z2978 26),(R Z7626 u44 44),(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R (R Z4328 u32 32) u96 96)⟩,⟨⟨(R u15 Z735 15),Z6314,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z7127,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨Z3197,(R (R Z7767 u98 98) u116 116),Z3197,Z3197⟩,(R (R (R Z4991 u32 32) u76 76) u96 96)⟩,⟨⟨Z986,(R Z6547 u98 98),Z986,Z986⟩,⟨Z2241,(R (R Z7236 u82 82) u118 118),Z2241,Z2241⟩,Z3458,(R (R Z5266 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5370 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1053,(R Z6588 u110 110),Z1053,Z1053⟩,⟨Z2360,(R Z7264 u82 82),Z2360,Z2360⟩,Z3572⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z5960,(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨(R u26 Z1296 26),(R Z6765 u88 88),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u49 Z2719 49),(R (R Z7519 u88 88) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3831⟩,⟨⟨(R u79 Z557 79),(R Z6184 u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1507 26),(R (R Z7043 u82 82) u98 98),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u63 Z3037 63),(R (R Z7679 u44 44) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4757 u32 32) u96 96)⟩,⟨⟨(R u15 Z763 15),(R Z6410 u98 98),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2108,(R (R Z7168 u110 110) u118 118),Z2108,Z2108⟩,⟨(R u127 Z3250 127),(R (R Z7845 u44 44) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z5069 u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z5459 u32 32) u96 96),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1087,(R Z6664 u116 116),Z1087,Z1087⟩,⟨(R Z2477 u44 44),Z7332,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3645⟩,⟨⟨Z349,Z6007,Z349,Z349⟩,⟨Z1366,(R (R Z6804 u88 88) u118 118),Z1366,Z1366⟩,⟨(R u127 Z2841 127),(R (R Z7553 u88 88) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3885⟩,⟨⟨(R u79 Z656 79),(R (R Z6219 u82 82) u110 110),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7086 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z3101,(R (R Z7709 u101 101) u116 116),Z3101,Z3101⟩,(R (R Z4856 u32 32) u96 96)⟩,⟨⟨Z941,(R Z6456 u98 98),Z941,Z941⟩,⟨Z2144,(R (R Z7198 u82 82) u110 110),Z2144,Z2144⟩,(R u63 Z3269 63),Z5173⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z5658 u32 32) u96 96),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R Z1180 u88 88),(R (R Z6704 u116 116) u118 118),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2537 113),(R Z7426 u101 101),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3706⟩,⟨⟨(R u65 Z434 65),(R Z6114 u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1398 26),(R Z6827 u118 118),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2940 113),(R Z7583 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4264⟩,⟨⟨Z703,(R Z6256 u98 98),Z703,Z703⟩,⟨Z1791,Z7107,Z1791,Z1791⟩,⟨(R u127 Z3152 127),(R (R Z7755 u98 98) u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4932 u76 76)⟩,⟨⟨Z973,(R Z6515 u44 44),Z973,Z973⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z7216 u82 82),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,Z3399,Z5207⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z5744 u32 32) u96 96),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1273,(R Z6745 u116 116),Z1273,Z1273⟩,⟨(R u49 Z2597 49),(R (R Z7496 u44 44) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3762⟩,⟨⟨Z492,(R Z6154 u110 110),Z492,Z492⟩,⟨Z1478,(R Z6852 u110 110),Z1478,Z1478⟩,⟨Z2992,Z7634,Z2992,Z2992⟩,(R (R Z4472 u32 32) u96 96)⟩,⟨⟨(R u79 Z744 79),Z6347,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1896 u38 38),(R (R Z7133 u98 98) u110 110),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3210,(R (R Z7788 u44 44) u116 116),Z3210,Z3210⟩,(R (R (R Z5007 u32 32) u76 76) u96 96)⟩,⟨⟨Z990,(R (R Z6555 u98 98) u110 110),Z990,Z990⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z7243 u44 44) u82 82),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3488,Z5304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5397,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,(R Z6594 u118 118),Z1070,Z1070⟩,⟨(R Z2369 u38 38),(R (R (R Z7285 u44 44) u82 82) u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3589⟩,⟨⟨(R u15 Z308 15),Z5968,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1300 26),(R Z6777 u118 118),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2768,(R (R Z7525 u88 88) u98 98),Z2768,Z2768⟩,Z3858⟩,⟨⟨(R Z588 u44 44),(R Z6192 u82 82),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u26 Z1517 26),(R (R Z7049 u82 82) u110 110),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u127 Z3051 127),(R (R Z7685 u116 116) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4781⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z6416,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z2115,(R Z7172 u118 118),Z2115,Z2115⟩,⟨(R u127 Z3254 127),(R (R Z7850 u110 110) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R Z5077 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5463 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u70 Z1110 70),(R (R Z6679 u44 44) u116 116),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u49 Z2514 49),(R (R Z7360 u98 98) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3663⟩,⟨⟨(R (R Z376 u6 6) u40 40),(R Z6016 u110 110),(R (R Z376 u6 6) u40 40),(R (R Z376 u6 6) u40 40)⟩,⟨Z1375,(R Z6813 u44 44),Z1375,Z1375⟩,⟨(R u127 Z2850 127),(R (R (R Z7557 u44 44) u88 88) u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4052 u76 76)⟩,⟨⟨(R u79 Z660 79),(R (R Z6226 u82 82) u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7091 u88 88) u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z3113,(R (R Z7727 u110 110) u116 116),Z3113,Z3113⟩,(R Z4905 u76 76)⟩,⟨⟨Z951,Z6472,Z951,Z951⟩,⟨Z2154,(R (R Z7203 u82 82) u88 88),Z2154,Z2154⟩,(R u127 Z3292 127),(R Z5183 u112 112)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z5662 u32 32) u96 96),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1186,(R Z6711 u118 118),Z1186,Z1186⟩,⟨(R u49 Z2542 49),Z7443,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3719⟩,⟨⟨(R u65 Z446 65),Z6122,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1409 26),(R Z6831 u101 101),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2952 113),(R (R Z7592 u44 44) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4284⟩,⟨⟨(R u70 Z711 70),(R Z6283 u116 116),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1813 u100 100),(R Z7115 u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z3163 127),(R (R (R Z7759 u44 44) u98 98) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4936 u76 76)⟩,⟨⟨Z978,Z6531,Z978,Z978⟩,⟨(R Z2214 u44 44),(R (R Z7224 u82 82) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3434,Z5245⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z5748 u32 32) u96 96) u112 112),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1282 u90 90),(R Z6749 u82 82),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2633 113),(R Z7500 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3769⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z6160 u116 116),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1482,(R Z6870 u110 110),Z1482,Z1482⟩,⟨Z3003,Z7642,Z3003,Z3003⟩,(R (R Z4534 u32 32) u96 96)⟩,⟨⟨(R u79 Z748 79),(R Z6360 u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2009 104),(R Z7140 u44 44),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3226 u110 110),(R (R Z7794 u116 116) u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩,(R (R (R Z5011 u32 32) u76 76) u96 96)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R Z6560 u98 98) u116 116),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2300,(R Z7247 u82 82),Z2300,Z2300⟩,Z3496,(R Z5309 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5348 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z6567 u98 98),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R (R Z2345 u101 101) u110 110),(R (R (R Z7254 u82 82) u98 98) u116 116),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,Z3517⟩,⟨⟨(R u70 Z284 70),(R Z5843 u112 112),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u26 Z1289 26),(R (R Z6754 u82 82) u98 98),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u36 Z2664 36),(R (R Z7507 u44 44) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3813⟩,⟨⟨(R u15 Z518 15),(R Z6170 u82 82),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1495,(R Z6880 u110 110),Z1495,Z1495⟩,⟨(R Z3014 u90 90),(R (R Z7650 u98 98) u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R (R Z4546 u32 32) u96 96)⟩,⟨⟨(R u79 Z753 79),(R Z6367 u88 88),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z7159 u110 110),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z3234 63),(R (R Z7835 u44 44) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R (R Z5047 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5432 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R (R Z6619 u101 101) u116 116),Z1076,Z1076⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7291 u82 82) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3632⟩,⟨⟨(R u79 Z331 79),Z5984,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1305 26),(R Z6794 u88 88),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2806,(R (R Z7530 u88 88) u98 98),Z2806,Z2806⟩,Z3868⟩,⟨⟨(R u15 Z621 15),(R Z6199 u82 82),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1535,(R Z7068 u88 88),Z1535,Z1535⟩,⟨(R u127 Z3063 127),(R (R Z7694 u98 98) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6439 u116 116),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2133,(R (R Z7184 u82 82) u110 110),Z2133,Z2133⟩,(R u127 Z3259 127),(R (R Z5140 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5603 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1153,(R Z6688 u44 44),Z1153,Z1153⟩,⟨(R u113 Z2528 113),(R Z7399 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3683⟩,⟨⟨(R u104 (R u70 Z383 70) 104),(R Z6024 u118 118),(R u104 (R u70 Z383 70) 104),(R u104 (R u70 Z383 70) 104)⟩,⟨Z1389,(R Z6819 u98 98),Z1389,Z1389⟩,⟨(R Z2880 u40 40),(R (R Z7563 u88 88) u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩,(R (R Z4146 u32 32) u96 96)⟩,⟨⟨(R Z692 u6 6),(R Z6232 u82 82),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7096,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z3122 u116 116),(R Z7732 u118 118),(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R Z4920 u76 76)⟩,⟨⟨Z965,(R Z6484 u116 116),Z965,Z965⟩,⟨Z2165,(R (R Z7209 u82 82) u88 88),Z2165,Z2165⟩,Z3320,(R (R Z5197 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z5734 u32 32) u96 96) u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1195,Z6735,Z1195,Z1195⟩,⟨(R u49 Z2547 49),(R (R Z7465 u101 101) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3745⟩,⟨⟨Z455,(R Z6131 u98 98),Z455,Z455⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6842 u98 98),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2961,Z7604,Z2961,Z2961⟩,Z4310⟩,⟨⟨(R u15 Z728 15),Z6304,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1822 36),(R Z7124 u110 110),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z3177,(R (R (R Z7764 u98 98) u110 110) u118 118),Z3177,Z3177⟩,(R Z4958 u76 76)⟩,⟨⟨Z983,(R (R Z6538 u98 98) u101 101),Z983,Z983⟩,⟨Z2236,(R (R Z7230 u82 82) u101 101),Z2236,Z2236⟩,Z3452,(R (R Z5263 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5367 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R Z6583 u44 44),Z1046,Z1046⟩,⟨Z2354,(R (R Z7261 u82 82) u110 110),Z2354,Z2354⟩,Z3546⟩,⟨⟨(R u102 (R u70 Z289 70) 102),(R Z5942 u116 116),(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨(R u26 Z1293 26),(R (R Z6761 u82 82) u116 116),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2669,(R Z7511 u88 88),Z2669,Z2669⟩,Z3828⟩,⟨⟨(R u79 Z551 79),(R (R Z6178 u82 82) u88 88),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1500,(R Z7040 u82 82),Z1500,Z1500⟩,⟨Z3018,(R Z7657 u116 116),Z3018,Z3018⟩,(R Z4734 u76 76)⟩,⟨⟨(R u15 Z759 15),(R Z6400 u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2084,(R (R Z7164 u44 44) u116 116),Z2084,Z2084⟩,⟨(R u63 Z3247 63),(R Z7839 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z5057⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5456 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1081,(R Z6658 u110 110),Z1081,Z1081⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7315 u44 44) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3641⟩,⟨⟨(R u79 Z343 79),(R Z5992 u98 98),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1314 26),(R (R Z6801 u44 44) u88 88),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u127 Z2834 127),(R Z7538 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3879⟩,⟨⟨(R u79 Z646 79),(R (R Z6215 u44 44) u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z7083 u88 88),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z3096 u44 44),(R Z7701 u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4853 u32 32) u96 96)⟩,⟨⟨Z917,Z6452,Z917,Z917⟩,⟨Z2141,(R Z7191 u82 82),Z2141,Z2141⟩,(R u63 Z3265 63),(R (R Z5145 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5607 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1176 u88 88),(R Z6698 u110 110),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2533 113),(R (R Z7409 u88 88) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3701⟩,⟨⟨(R u104 Z397 104),(R Z6104 u82 82),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1394,(R Z6824 u44 44),Z1394,Z1394⟩,⟨Z2912,(R Z7573 u44 44),Z2912,Z2912⟩,Z4254⟩,⟨⟨(R Z696 u6 6),Z6248,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1765,(R Z7104 u116 116),Z1765,Z1765⟩,⟨(R u63 Z3128 63),(R Z7740 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4929 u76 76)⟩,⟨⟨Z970,(R Z6496 u98 98),Z970,Z970⟩,⟨(R (R Z2183 u98 98) u110 110),(R (R (R Z7213 u82 82) u88 88) u118 118),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,Z3392,(R Z5204 u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z5740 u32 32) u96 96),Z194,Z194⟩,⟨(R Z1204 u32 32),Z6742,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u49 Z2551 49),(R Z7489 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3759⟩,⟨⟨(R u26 Z475 26),Z6146,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1470,(R (R Z6846 u98 98) u118 118),Z1470,Z1470⟩,⟨(R u26 Z2981 26),(R Z7631 u116 116),(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R u15 Z741 15),(R Z6330 u44 44),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z7128 u98 98),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨Z3199,(R (R Z7773 u101 101) u116 116),Z3199,Z3199⟩,(R (R (R Z5004 u32 32) u76 76) u96 96)⟩,⟨⟨Z987,(R Z6548 u98 98),Z987,Z987⟩,⟨Z2271,(R Z7237 u82 82),Z2271,Z2271⟩,Z3460,(R (R Z5267 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5371 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1058,(R Z6590 u116 116),Z1058,Z1058⟩,⟨Z2361,(R (R (R Z7269 u82 82) u101 101) u116 116),Z2361,Z2361⟩,Z3575⟩,⟨⟨(R u102 (R u70 Z293 70) 102),(R Z5962 u82 82),(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨(R u26 Z1297 26),Z6767,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2739 113),(R (R Z7520 u88 88) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3832⟩,⟨⟨Z579,(R Z6186 u82 82),Z579,Z579⟩,⟨Z1508,(R Z7044 u82 82),Z1508,Z1508⟩,⟨(R u127 Z3045 127),(R (R Z7680 u44 44) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4768⟩,⟨⟨(R u15 Z765 15),(R Z6411 u98 98),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2110,(R Z7169 u110 110),Z2110,Z2110⟩,⟨(R u127 Z3251 127),(R (R (R Z7846 u44 44) u116 116) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z5070⟩⟩,⟨⟨⟨Z88,(R (R (R Z5460 u32 32) u96 96) u112 112),Z88,Z88⟩,⟨Z1089,(R Z6667 u118 118),Z1089,Z1089⟩,⟨(R Z2478 u40 40),(R Z7340 u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3654⟩,⟨⟨Z353,(R Z6011 u44 44),Z353,Z353⟩,⟨Z1369,(R Z6805 u88 88),Z1369,Z1369⟩,⟨(R u127 Z2846 127),(R (R Z7554 u88 88) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3980⟩,⟨⟨(R u79 Z657 79),(R (R Z6222 u82 82) u116 116),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7087 u88 88) u101 101),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z3107,(R Z7720 u116 116),Z3107,Z3107⟩,(R (R Z4857 u32 32) u96 96)⟩,⟨⟨Z948,Z6459,Z948,Z948⟩,⟨Z2145,(R (R Z7199 u82 82) u116 116),Z2145,Z2145⟩,(R u63 Z3270 63),(R Z5174 u112 112)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5659 u32 32) u96 96) u112 112),Z158,Z158⟩,⟨Z1181,(R Z6706 u116 116),Z1181,Z1181⟩,⟨(R u113 Z2538 113),(R Z7429 u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3708⟩,⟨⟨(R u65 Z437 65),Z6118,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1402,Z6828,Z1402,Z1402⟩,⟨(R u113 Z2943 113),(R Z7585 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4270 u32 32) u96 96)⟩,⟨⟨(R u70 Z705 70),Z6259,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1808,(R Z7108 u98 98),Z1808,Z1808⟩,⟨(R u127 Z3153 127),(R (R Z7756 u98 98) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4933 u76 76) u112 112)⟩,⟨⟨Z974,(R Z6519 u110 110),Z974,Z974⟩,⟨(R (R Z2188 u98 98) u110 110),(R (R Z7217 u82 82) u98 98),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,Z3420,(R (R Z5211 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5745 u32 32) u96 96),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1274,(R Z6746 u118 118),Z1274,Z1274⟩,⟨(R u49 Z2598 49),(R (R Z7497 u88 88) u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3763⟩,⟨⟨Z503,(R Z6155 u110 110),Z503,Z503⟩,⟨Z1479,(R Z6854 u118 118),Z1479,Z1479⟩,⟨Z2994,(R Z7638 u44 44),Z2994,Z2994⟩,(R (R Z4524 u32 32) u96 96)⟩,⟨⟨(R u79 Z745 79),(R Z6350 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1897,(R (R Z7134 u98 98) u116 116),Z1897,Z1897⟩,⟨Z3216,(R (R Z7789 u44 44) u118 118),Z3216,Z3216⟩,(R (R (R (R Z5008 u32 32) u76 76) u96 96) u112 112)⟩,⟨⟨Z995,(R (R Z6556 u98 98) u110 110),Z995,Z995⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z7244 u82 82) u110 110),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3489,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5398,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1071,(R Z6595 u118 118),Z1071,Z1071⟩,⟨(R Z2370 u38 38),(R (R Z7286 u44 44) u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3591⟩,⟨⟨(R u15 Z309 15),(R Z5974 u88 88),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1301 26),Z6781,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2776 u38 38),(R (R (R Z7526 u44 44) u88 88) u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3860⟩,⟨⟨(R Z589 u44 44),(R (R Z6194 u82 82) u98 98),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u26 Z1518 26),(R (R Z7050 u82 82) u116 116),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u127 Z3056 127),(R Z7686 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4783⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6430 u44 44),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2116,(R (R Z7174 u82 82) u88 88),Z2116,Z2116⟩,⟨(R u127 Z3255 127),(R (R Z7852 u116 116) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z5081⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5506,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z6680 u44 44) u116 116),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u49 Z2524 49),(R Z7368 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3665⟩,⟨⟨(R (R Z377 u6 6) u40 40),(R Z6018 u116 116),(R (R Z377 u6 6) u40 40),(R (R Z377 u6 6) u40 40)⟩,⟨Z1376,(R Z6814 u110 110),Z1376,Z1376⟩,⟨(R u127 Z2852 127),(R (R (R Z7558 u44 44) u88 88) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4058 u76 76)⟩,⟨⟨Z669,(R (R Z6227 u82 82) u118 118),Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7092 u88 88) u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z3116,(R (R Z7728 u110 110) u118 118),Z3116,Z3116⟩,(R (R (R Z4910 u32 32) u76 76) u96 96)⟩,⟨⟨Z953,(R Z6474 u44 44),Z953,Z953⟩,⟨Z2155,(R (R Z7204 u82 82) u88 88),Z2155,Z2155⟩,(R u127 Z3295 127),Z5186⟩⟩,⟨⟨⟨Z173,(R (R (R Z5728 u32 32) u96 96) u112 112),Z173,Z173⟩,⟨Z1188,(R Z6712 u118 118),Z1188,Z1188⟩,⟨(R u49 Z2543 49),(R (R Z7450 u98 98) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3721⟩,⟨⟨(R u65 Z447 65),Z6124,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1410 26),(R Z6834 u44 44),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2953 113),(R (R Z7594 u98 98) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4290⟩,⟨⟨(R u70 Z714 70),(R Z6284 u116 116),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R Z1814 u100 100),(R Z7116 u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z3164 127),(R (R (R Z7760 u44 44) u98 98) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R (R Z4941 u32 32) u76 76) u96 96)⟩,⟨⟨Z979,Z6532,Z979,Z979⟩,⟨Z2217,(R (R Z7225 u82 82) u118 118),Z2217,Z2217⟩,Z3436,(R (R Z5247 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u102 (R u70 Z277 70) 102),(R (R (R Z5749 u32 32) u96 96) u112 112),(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨(R Z1283 u90 90),(R (R Z6750 u82 82) u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2634 113),(R Z7501 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3771⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6162 u118 118),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1490,(R (R Z6874 u44 44) u110 110),Z1490,Z1490⟩,⟨Z3005,(R Z7643 u98 98),Z3005,Z3005⟩,(R (R Z4536 u32 32) u96 96)⟩,⟨⟨(R u79 Z749 79),(R (R Z6362 u88 88) u98 98),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2010 104),(R Z7141 u110 110),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z7795 u116 116),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩,(R Z5031 u76 76)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z6562 u98 98) u118 118),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2318,(R (R Z7248 u82 82) u98 98),Z2318,Z2318⟩,Z3498,Z5311⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21989 ok21989)
