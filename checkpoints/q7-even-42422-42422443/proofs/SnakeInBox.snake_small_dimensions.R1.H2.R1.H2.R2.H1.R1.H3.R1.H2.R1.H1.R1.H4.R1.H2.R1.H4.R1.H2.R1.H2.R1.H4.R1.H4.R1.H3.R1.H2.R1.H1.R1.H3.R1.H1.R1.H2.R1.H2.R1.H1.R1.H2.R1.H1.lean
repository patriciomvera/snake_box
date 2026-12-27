import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s32995 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195187) (lf 9002812823478508863496) (lf 57349)) (node (lf 2214830105) (lf 138551552344116) (lf 101166479147050) (lf 2214830105)) (node (lf 127008023109831) (lf 1008892084880834588) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 105012488142856) (lf 15638257831) (lf 15638257831))) (node (node (lf 79790579942186610048679940) (lf 3195235) (lf 103363488645132) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 702640708586242064) (lf 990889780730953778) (lf 57727112241161)) (node (lf 999912930287337614) (lf 8265105207707556298792) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 105014367191076) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175837705) (lf 1116982327450206224) (lf 103364025778196) (lf 26939175837705)) (node (lf 103365704188044) (lf 954842291477315600) (lf 127555966173288) (lf 103365704188044)) (node (lf 16577650839) (lf 7600878309163263246382) (lf 16577650839) (lf 16577650839)) (node (lf 2056315) (lf 111063493705802) (lf 2056315) (lf 2056315))) (node (node (lf 1261025489527685128) (lf 107213658587176) (lf 9002902910864219226148) (lf 1261025489527685128)) (node (lf 9076653869361651925158) (lf 837764092583575576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 963886874261880904) (lf 794719) (lf 794719)) (node (lf 1056865) (lf 115461539594322) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1204363) (lf 3440961) (lf 909801896486141960) (lf 1204363)) (node (lf 319523) (lf 927848738104918074) (lf 97861098684464) (lf 319523)) (node (lf 12101424440460528091144) (lf 7600833269868454576168) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638257833) (lf 76972189941772) (lf 15638257833) (lf 15638257833))) (node (node (lf 5033385995) (lf 3277173) (lf 103363488907276) (lf 5033385995)) (node (lf 1044936279962468516) (lf 6346382602065745772560) (lf 134153036562548) (lf 1044936279962468516)) (node (lf 50033618231379) (lf 8043564137036567134252) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576213) (lf 1098983323579875366) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3422724115) (lf 10939334680) (lf 945837291111841812) (lf 3422724115)) (node (lf 3288719405) (lf 927820693310603280) (lf 134148203872324) (lf 3288719405)) (node (lf 104576584825607806998102042) (lf 8043708253324154880046) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 70926889558125) (lf 12819333228) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8043618171440365453450) (lf 107213927022636) (lf 891803990382477350) (lf 8043618171440365453450)) (node (lf 1414197357163462682) (lf 1116988373152940056) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1153045214564941984) (lf 9150539936938691559502) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293449) (lf 630578717843881992) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 1044909887320621064) (lf 4630814725)) (node (lf 125905692598437) (lf 136350381572168) (lf 111055641018416) (lf 125905692598437)) (node (lf 5436432453) (lf 9297942731852075089960) (lf 5436432453) (lf 5436432453)) (node (lf 8389501035) (lf 105015709696020) (lf 8389501035) (lf 8389501035))) (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 1044912086343876620) (lf 80999653353768227677749252)) (node (lf 96218878664843) (lf 756683907067609104) (lf 990902981044699210) (lf 96218878664843)) (node (lf 8929206032956583854226) (lf 8264979109117012951084) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896951) (lf 1098983323848310826) (lf 7986896951) (lf 7986896951))) (node (node (lf 15944596496389) (lf 783712100156727324) (lf 9002776810074652622884) (lf 15944596496389)) (node (lf 92487031319406406267060242) (lf 9298113855443775946768) (lf 9003002008747719229510) (lf 92487031319406406267060242)) (node (lf 6241869909) (lf 9150593962542034059310) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345000124) (lf 7248535620) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682637) (lf 878304193596047406) (lf 945847186716393510) (lf 121506840682637)) (node (lf 139100905906333) (lf 1135026961187029016) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990891) (lf 105012756471820) (lf 1990891) (lf 1990891)) (node (lf 3522841) (lf 666607518889443336) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 666609717912698892) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 1117009268907638868) (lf 127550328799280) (lf 88859811120682653817520134)) (node (lf 7315628101) (lf 927833887450136616) (lf 7315628101) (lf 7315628101)) (node (lf 16040714415) (lf 1098983322371915796) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 89619861766160) (lf 103364025516052) (lf 5301739535)) (node (lf 26941055082509) (lf 9297933711458680799248) (lf 12617351236) (lf 26941055082509)) (node (lf 121510330785941) (lf 8265123224305089069100) (lf 121510330785941) (lf 121510330785941)) (node (lf 1693423836756607080) (lf 105015978377266) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 1237015) (lf 1008895937198424092) (lf 891813892295540772) (lf 1237015)) (node (lf 1387172460461703188) (lf 1008892084880637976) (lf 1099005860212703312) (lf 1387172460461703188)) (node (lf 139103322218715) (lf 1117012562409111604) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 1044946171204460618) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 102265520603188) (lf 990883184735125542) (lf 221199)) (node (lf 581699) (lf 774704902646890524) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 765686709819359240) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 765686706665242632) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 90119) (lf 3424565) (lf 909828288926007304) (lf 90119)) (node (lf 2214797329) (lf 954870335600754742) (lf 1098981674580869162) (lf 2214797329)) (node (lf 1035941177349128326) (lf 1008892084880998428) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781927) (lf 666609717040283660) (lf 16577781927) (lf 16577781927))) (node (node (lf 92918464454789) (lf 3178857) (lf 76973062094860) (lf 92918464454789)) (node (lf 57727649128457) (lf 79168327057424) (lf 9002902918560800620594) (lf 57727649128457)) (node (lf 5436465225) (lf 9150566937645734903848) (lf 5436465225) (lf 5436465225)) (node (lf 9224480056519836713138) (lf 105015709843494) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907356971112272592904) (lf 107212852920344) (lf 81369229721620) (lf 82209907356971112272592904)) (node (lf 61026049810471) (lf 1134986279256490000) (lf 1044943972181000260) (lf 61026049810471)) (node (lf 16711950551) (lf 9150404811357684154414) (lf 16711950551) (lf 16711950551)) (node (lf 8255135803) (lf 120959098355804) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 963877533915988008) (lf 990882084149657636) (lf 6107144219)) (node (lf 136901614297257) (lf 963864884028997656) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843423) (lf 981902372551442504) (lf 1843423) (lf 1843423)) (node (lf 2105593) (lf 1044956066809110620) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1044909887320522760) (lf 1597587)) (node (lf 1368227) (lf 981891933633462330) (lf 108863999754288) (lf 1368227)) (node (lf 6107553867) (lf 8264916056523206393896) (lf 6107553867) (lf 6107553867)) (node (lf 1117020816129425576) (lf 1044940126306500620) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476770955) (lf 3408249) (lf 990868890010025996) (lf 11476770955)) (node (lf 1044936279962452104) (lf 702640711539064848) (lf 115461069619268) (lf 1044936279962452104)) (node (lf 102158438002440724053245970) (lf 94562832252972) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461525) (lf 105015978311722) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570453523) (lf 116559171977240) (lf 990873289130475540) (lf 5570453523)) (node (lf 3288719377) (lf 1008885487811231760) (lf 120953527566404) (lf 3288719377)) (node (lf 121510733373595) (lf 7896161322331974303790) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227619420) (lf 108858027065412) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10478164982626875817996) (lf 963877534184423468) (lf 1098969576328527910) (lf 10478164982626875817996)) (node (lf 138001394393267) (lf 927841584031383576) (lf 138001394393267) (lf 138001394393267)) (node (lf 942183) (lf 9298122896727891165262) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 7453115184498247565320) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3408207) (lf 945830695786921992) (lf 10000375941)) (node (lf 1026913085091496068) (lf 954876383787122766) (lf 127550328700976) (lf 1026913085091496068)) (node (lf 6241738821) (lf 927833887449972776) (lf 6241738821) (lf 6241738821)) (node (lf 13429788191944845590572) (lf 891817739512496148) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 86321394720901) (lf 3506559) (lf 990868891083964428) (lf 86321394720901)) (node (lf 6862972516324592599178) (lf 8043537100045640073232) (lf 12348915792) (lf 6862972516324592599178)) (node (lf 51132995624981) (lf 1008900880974020652) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 12617244720) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801155093) (lf 89620667072540) (lf 891802890870849572) (lf 46732801155093)) (node (lf 133603213598867) (lf 9298122862643030704144) (lf 111057922818122) (lf 133603213598867)) (node (lf 68725718605853) (lf 954865381221548084) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 108864469598278) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730837) (lf 927848737299611694) (lf 1098969576328691750) (lf 121508719730837)) (node (lf 1135011022429847708) (lf 6420223628153316507676) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990819) (lf 12819300447) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 6567779555349635563528) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3473755) (lf 846766899294666764) (lf 13355901063)) (node (lf 127005875364007) (lf 1008923977362178134) (lf 1098993765584617520) (lf 127005875364007)) (node (lf 12249052440094292082700) (lf 1008898681950765096) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 2097390) (lf 860285396368900132) (lf 2097390) (lf 2097390))) (node (node (lf 9731956875) (lf 89619861930000) (lf 990873288056373268) (lf 9731956875)) (node (lf 11068262641749675245580) (lf 783705504831881232) (lf 108864268501062) (lf 11068262641749675245580)) (node (lf 16443416725) (lf 9298276000423524368428) (lf 16443416725) (lf 16443416725)) (node (lf 136905775456441) (lf 105015306485810) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838675991) (lf 1135014318951071772) (lf 1098979475154960420) (lf 5838675991)) (node (lf 65424633258007) (lf 783718697226534936) (lf 1098999263142969436) (lf 65424633258007)) (node (lf 139103053766813) (lf 1135043453861691444) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 115461539381328) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 113262784528436) (lf 101166478655530) (lf 1319067)) (node (lf 1663171) (lf 8043555121041219354652) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 101164197339144) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 101164196954120) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 101164197445640) (lf 1138821)) (node (lf 6509830161) (lf 981891933365026870) (lf 93465736675370) (lf 6509830161)) (node (lf 40136939708425) (lf 8265069172313467502620) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 860285394758287372) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 92368171745412) (lf 3244397) (lf 103366442188812) (lf 92368171745412)) (node (lf 101716168335497) (lf 927820693310210064) (lf 990889781804892210) (lf 101716168335497)) (node (lf 44535523123217) (lf 9298275998224501112872) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727597867061) (lf 91265841004582) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88520417976457) (lf 107213926793240) (lf 1098959680724041748) (lf 88520417976457)) (node (lf 11142328842320922066958) (lf 7896026197850478526480) (lf 945866977925742660) (lf 11142328842320922066958)) (node (lf 16644751572) (lf 927837185985019950) (lf 16644751572) (lf 16644751572)) (node (lf 16980598971) (lf 134153237889140) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 783720904101576748) (lf 990882085223497764) (lf 10537361547)) (node (lf 136351858475176) (lf 1135001672419213336) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843297) (lf 1008926169741606984) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 127556167499880) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 891787498379329544) (lf 1409359877)) (node (lf 29140078370853) (lf 113260637044808) (lf 134152767569968) (lf 29140078370853)) (node (lf 99740291233317385788735498) (lf 6715398561528040243240) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 1098983321835044876) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3539321) (lf 8117459182130410602508) (lf 11476885643)) (node (lf 32438613270539) (lf 8264843985735028801552) (lf 134152767569988) (lf 32438613270539)) (node (lf 133605092925651) (lf 1008900880973856812) (lf 133605092925651) (lf 133605092925651)) (node (lf 1117027414004498644) (lf 909832139498405930) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161191059) (lf 119859854393368) (lf 846768000416923684) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 7896134284241535614992) (lf 909835981749305414) (lf 11215841098488869093392)) (node (lf 8191345281055680184474) (lf 9298113871936450363438) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 6375997508) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386186389) (lf 1116987276527599660) (lf 101166210383910) (lf 103914386186389)) (node (lf 7010609527555859234970) (lf 117653516124184) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 9298167932724164952142) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 630578721870413832) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3539279) (lf 1044909887589253128) (lf 1105927)) (node (lf 56628003282983) (lf 1008919579315667022) (lf 990900775847247920) (lf 56628003282983)) (node (lf 6241738765) (lf 1008898681950601256) (lf 6241738765) (lf 6241738765)) (node (lf 13503516619794991923246) (lf 81370236452884) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6346382602072256233604) (lf 107212047581200) (lf 828752501322055700) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 6420241635954756255760) (lf 120958627971164) (lf 8633913991695749628042)) (node (lf 64327672045637) (lf 8265069181109560524844) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 6375997488) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 837759151358033948) (lf 90167201628196) (lf 117108525670547)) (node (lf 1089973376418857106) (lf 9150593946049359642640) (lf 9002956974950468698186) (lf 1089973376418857106)) (node (lf 8389402717) (lf 116553870278708) (lf 8389402717) (lf 8389402717)) (node (lf 1007735) (lf 1044943972181205062) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615939732) (lf 981880387217866798) (lf 909818391442309158) (lf 8117414157133615939732)) (node (lf 1564847) (lf 7822176177757792567324) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 12818677855) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 9002749773083725561864) (lf 3440927) (lf 3440927)))) (node (node (node (lf 22541666164743) (lf 3375457) (lf 9002749775282748817420) (lf 22541666164743)) (node (lf 8486322021408760414342) (lf 1008926176385433690) (lf 134148204101680) (lf 8486322021408760414342)) (node (lf 44535523139655) (lf 8265069178910537269288) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 90166329376804) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 954852740864573456) (lf 7305712375291212873748) (lf 11745222795)) (node (lf 95119232770189) (lf 8043564121643404345360) (lf 1098989372370223178) (lf 95119232770189)) (node (lf 12617996332616565440534) (lf 927837185984856110) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712114409) (lf 990889780932476978) (lf 16712114409) (lf 16712114409))) (node (node (lf 12282159239) (lf 878296496611885096) (lf 103365099749412) (lf 12282159239)) (node (lf 1396180759362289686) (lf 963862685005709336) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 139103053717661) (lf 7896134305132256542774) (lf 139103053717661) (lf 139103053717661)) (node (lf 1958079) (lf 127550328922192) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 117660831105076) (lf 93463857463338) (lf 1269911)) (node (lf 1630279) (lf 783712101901647900) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 74773166587912) (lf 7047274567) (lf 7047274567)) (node (lf 3391789) (lf 74772159791112) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 103363220471816) (lf 1138823)) (node (lf 15100813457) (lf 1135007172595253302) (lf 1098971775352045610) (lf 15100813457)) (node (lf 57729796874309) (lf 6420241649148895789096) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751456828358694338600) (lf 76972189843468) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2885787659) (lf 3211631) (lf 101164465651724) (lf 2885787659)) (node (lf 128105521160357) (lf 1008885487810838544) (lf 111063292379210) (lf 128105521160357)) (node (lf 6510223377) (lf 783720897994670124) (lf 6510223377) (lf 6510223377)) (node (lf 112434528969722038816768052) (lf 990896932522786854) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 87970662170760) (lf 13086654488) (lf 909808493958610964) (lf 87970662170760)) (node (lf 1071961176664260774) (lf 837748700360425488) (lf 115454224498756) (lf 1071961176664260774)) (node (lf 51133398278219) (lf 1008901980485648430) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 12617244752) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 819749701120606252) (lf 801731996492890150) (lf 14698111123)) (node (lf 32439015923739) (lf 95662343831576) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095471648) (lf 1135043453861691464) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293443) (lf 134148204101727) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 909801896888844296) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 117660831105096) (lf 127555966140464) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 7822203205952626606120) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250187) (lf 860280997248581652) (lf 16846250187) (lf 16846250187))) (node (node (lf 24740957921293) (lf 3391869) (lf 909804097791148044) (lf 24740957921293)) (node (lf 90068884532267570048622626) (lf 6420223621556246741008) (lf 1044943977549987910) (lf 90068884532267570048622626)) (node (lf 133605092909203) (lf 7600878308063751618604) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147507) (lf 990896932791222314) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161240211) (lf 136352529055768) (lf 828755800930730020) (lf 14161240211)) (node (lf 63225878470707) (lf 7896161305839299887120) (lf 108858899562566) (lf 63225878470707)) (node (lf 1810525) (lf 9298122879135705120814) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 120952655151172) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88521223348365) (lf 95662008336430) (lf 909830489962528806) (lf 88521223348365)) (node (lf 9224227823600260169882) (lf 981897974504865816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 9150593986731289870426) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 7305577260705321746440) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 666609715228344332) (lf 4765048839)) (node (lf 56628540203047) (lf 1135020368882270286) (lf 990902974870536240) (lf 56628540203047)) (node (lf 5436383245) (lf 8264961092519480180776) (lf 5436383245) (lf 5436383245)) (node (lf 1958063) (lf 1044940126843371540) (lf 1958063) (lf 1958063))) (node (node (lf 774704907278172292) (lf 878294295977984016) (lf 846767999343181844) (lf 774704907278172292)) (node (lf 59926672416811) (lf 7822194185559232315408) (lf 111063291478084) (lf 59926672416811)) (node (lf 14832804051) (lf 9150539918246993887276) (lf 14832804051) (lf 14832804051)) (node (lf 2039929) (lf 12818677808) (lf 2039929) (lf 2039929))) (node (node (lf 116558702747794) (lf 954870333855924252) (lf 7305712384087305895972) (lf 116558702747794)) (node (lf 64324987412501) (lf 774704900767711256) (lf 990907372917112912) (lf 64324987412501)) (node (lf 6241820701) (lf 1008919572671742004) (lf 6241820701) (lf 6241820701)) (node (lf 14093889000144529899614) (lf 111057050402890) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 270363) (lf 1116999921649516590) (lf 91266713518118) (lf 270363)) (node (lf 175930450772000) (lf 9150341751067296202780) (lf 175930450772000) (lf 175930450772000)) (node (lf 7852630117) (lf 860277697908342792) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 7453232278088559411208) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 765688905688498188) (lf 22541666230281)) (node (lf 22542605918217) (lf 1117015865977405536) (lf 990893085037396018) (lf 22542605918217)) (node (lf 131405532717255) (lf 8265096200508301541416) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 90166329475108) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 981874338628845584) (lf 101165002522644) (lf 13892968591)) (node (lf 103365704237220) (lf 819734300642934800) (lf 134153036005456) (lf 103365704237220)) (node (lf 16577650899) (lf 1008901980485484590) (lf 16577650899) (lf 16577650899)) (node (lf 141303956185273) (lf 12819333304) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330320810210796666888) (lf 878301994170105896) (lf 90167201792036) (lf 10330320810210796666888)) (node (lf 135802102669491) (lf 1134999473395925016) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135030266232520860) (lf 954876376337989704) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 134148203995216) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237135) (lf 123158389325876) (lf 101166478819370) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 8264925057125391384604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 74773166686216) (lf 6912794663) (lf 6912794663)) (node (lf 3440943) (lf 74774038839304) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 103366442156040) (lf 90117)) (node (lf 2214830097) (lf 107214598111286) (lf 909830490230964266) (lf 2214830097)) (node (lf 118211393151111) (lf 1116978477548339228) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911047) (lf 74774039224328) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605864921497911300) (lf 3260771) (lf 76970377740300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 756683904919994384) (lf 97863783186482) (lf 26940786647049)) (node (lf 1071978770998050958) (lf 9150548923247225389096) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 90167202013220) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361882121) (lf 1116999919636250640) (lf 103364026007572) (lf 44531361882121)) (node (lf 1433647) (lf 963849490866274320) (lf 134153036005484) (lf 1433647)) (node (lf 9076798001593970114710) (lf 7822239238048180518958) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 12819300432) (lf 8389615731) (lf 8389615731))) (node (node (lf 1261025489527668744) (lf 927833893154439208) (lf 909817290051633188) (lf 1261025489527668744)) (node (lf 9076653869361651925142) (lf 94562832187416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 981901273039798344) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 115455969452114) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1335435) (lf 3473729) (lf 74772159954952) (lf 1335435)) (node (lf 352291) (lf 954870335869190202) (lf 97861903990832) (lf 352291)) (node (lf 12101532530700077023240) (lf 7822194198753371848744) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16712016101) (lf 945860934504169484) (lf 16712016101) (lf 16712016101))) (node (node (lf 5033517067) (lf 3309941) (lf 103363489136652) (lf 5033517067)) (node (lf 1044928033423917192) (lf 6420169578360718196752) (lf 108863999754308) (lf 1044928033423917192)) (node (lf 63227757748243) (lf 8264925065921484406828) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104933028069) (lf 105014769352746) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570207763) (lf 13086818328) (lf 990873288056635412) (lf 5570207763)) (node (lf 26941189365777) (lf 954842291477479440) (lf 990907372917112900) (lf 26941189365777)) (node (lf 121510733439179) (lf 8265069182209072152622) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 12617351263) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 927836092177694764) (lf 91264834207782) (lf 1286173)) (node (lf 1414197357163397146) (lf 1135002771930857496) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 843877) (lf 8043744299713359953998) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 828739306377019400) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 74774039101448) (lf 9463472261)) (node (lf 774711505958748292) (lf 136352529055816) (lf 5369266224) (lf 774711505958748292)) (node (lf 6241787979) (lf 819747494782468136) (lf 6241787979) (lf 6241787979)) (node (lf 68726792478765) (lf 105015978131476) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 86321394720907) (lf 3359103) (lf 76973062357004) (lf 86321394720907)) (node (lf 129204361732267) (lf 7600815242275805528080) (lf 111063023321162) (lf 129204361732267)) (node (lf 8929206034056095482002) (lf 927836086473392172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 105015306240048) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 783715955829489692) (lf 101166076002340) (lf 29139004497941)) (node (lf 102816619585683) (lf 8043744265628499492880) (lf 9003056051943247773766) (lf 102816619585683)) (node (lf 51133398294557) (lf 9298167915131978907694) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606779068) (lf 134153237332036) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121508719763613) (lf 95668450951214) (lf 990883183661187110) (lf 121508719763613)) (node (lf 103916332482716) (lf 1117015860944044056) (lf 103916332482716) (lf 103916332482716)) (node (lf 1925315) (lf 105013293342740) (lf 1925315) (lf 1925315)) (node (lf 3277083) (lf 9002677715489687502856) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 6272631652368769122316) (lf 11208351879)) (node (lf 100617059377319) (lf 1135023667417153620) (lf 7248412720) (lf 100617059377319)) (node (lf 6241689613) (lf 954855485617012776) (lf 6241689613) (lf 6241689613)) (node (lf 17181819112) (lf 860278799299035172) (lf 17181819112) (lf 17181819112))) (node (node (lf 5301723147) (lf 107212047810576) (lf 81368424251412) (lf 5301723147)) (node (lf 59926672416805) (lf 783705503489703952) (lf 134153036005444) (lf 59926672416805)) (node (lf 134704470319253) (lf 9150566939844758159404) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554793) (lf 105015306387506) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677910035) (lf 1008913529384468508) (lf 101166076264484) (lf 1677910035)) (node (lf 1387172460461588500) (lf 1116978477548142616) (lf 134148204101712) (lf 1387172460461588500)) (node (lf 123709890977949) (lf 1135026961187029044) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 111063493083210) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 10939334708) (lf 1044926380263669798) (lf 188431)) (node (lf 614467) (lf 7600833263271384809500) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 74773166424072) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 828755799051681800) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155655) (lf 3359031) (lf 101164197216264) (lf 155655)) (node (lf 270361) (lf 963870386754863158) (lf 93463857627178) (lf 270361)) (node (lf 1035945575395639430) (lf 1116978477548503068) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 860277698176778252) (lf 15503777959) (lf 15503777959))) (node (node (lf 756683911430455428) (lf 3211625) (lf 828760197366693900) (lf 756683911430455428)) (node (lf 101716168335525) (lf 819734300642705424) (lf 990889780731052082) (lf 101716168335525)) (node (lf 6510223439) (lf 9298140890235679752232) (lf 6510223439) (lf 6510223439)) (node (lf 2007157) (lf 105015978278950) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849072140) (lf 92369915805720) (lf 945837291111743508) (lf 82209907429036952849072140)) (node (lf 61026049777679) (lf 6863008529720864587792) (lf 108858899480644) (lf 61026049777679)) (node (lf 16711950549) (lf 9297978763947629002798) (lf 16711950549) (lf 16711950549)) (node (lf 16980599027) (lf 127556168122472) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 1008898686447255592) (lf 1044925280483409956) (lf 6107389979)) (node (lf 12416630952) (lf 981879282806915096) (lf 12416630952) (lf 12416630952)) (node (lf 1827035) (lf 1008923970718318664) (lf 1827035) (lf 1827035)) (node (lf 17249018081) (lf 120959097733212) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 74774039003144) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1008908582051905594) (lf 111063023042608) (lf 1400995)) (node (lf 7181295691) (lf 9150359772062875484200) (lf 7181295691) (lf 7181295691)) (node (lf 1925227) (lf 1044912086343999500) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 3424633) (lf 76973062258700) (lf 13624254603)) (node (lf 1400875) (lf 7600761199080276983824) (lf 120958627840068) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 954857684640104492) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9298276040563618513108) (lf 103365502296106) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10134659219) (lf 116561319460888) (lf 1098959680724369428) (lf 10134659219)) (node (lf 3288703017) (lf 1116971880478736400) (lf 1098999263142838340) (lf 3288703017)) (node (lf 138003407855819) (lf 8043735274921919152174) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227553884) (lf 111063492804676) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10478164980977407000588) (lf 981879287706239020) (lf 846774597621006374) (lf 10478164980977407000588)) (node (lf 103916399583387) (lf 1008908577555300376) (lf 103916399583387) (lf 103916399583387)) (node (lf 942187) (lf 8265123242996786741326) (lf 942187) (lf 942187)) (node (lf 3440913) (lf 630578719991365640) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074117765) (lf 3440975) (lf 9002956938666584981512) (lf 11074117765)) (node (lf 1026915284114751620) (lf 963883580894396494) (lf 7248314416) (lf 1026915284114751620)) (node (lf 7315480645) (lf 954855485616848936) (lf 7315480645) (lf 7315480645)) (node (lf 1957999) (lf 909832138022010900) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 10939293748) (lf 9003001976861882023948) (lf 95117487743109)) (node (lf 8633913991695816810658) (lf 8264898028930557345808) (lf 134152767570000) (lf 8633913991695816810658)) (node (lf 64327135158341) (lf 1116987273641525292) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 12818350128) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801187861) (lf 107212853116956) (lf 90165322580004) (lf 46732801187861)) (node (lf 837769598262853778) (lf 8265123208911926280208) (lf 1098989367538090058) (lf 837769598262853778)) (node (lf 6510321749) (lf 1008908577555300404) (lf 6510321749) (lf 6510321749)) (node (lf 1056887) (lf 108858027147334) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730829) (lf 954858789453594670) (lf 8560181054193896308774) (lf 121508719730829)) (node (lf 138551150084252) (lf 756690502795198492) (lf 138551150084252) (lf 138551150084252)) (node (lf 1597603) (lf 12818571332) (lf 1597603) (lf 1597603)) (node (lf 3490077) (lf 828752500516749320) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 738667309266403340) (lf 13356032135)) (node (lf 6715398561535624495238) (lf 1117010368419266646) (lf 120953527566384) (lf 6715398561535624495238)) (node (lf 12249124504285802479628) (lf 1116985074618269736) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 17181819112) (lf 105015709827108) (lf 17181819112) (lf 17181819112))) (node (node (lf 9731956871) (lf 107212047974416) (lf 1098959680723877908) (lf 9731956871)) (node (lf 11068532859376786292772) (lf 7600842263873569800208) (lf 111063291527242) (lf 11068532859376786292772)) (node (lf 134705007206549) (lf 819750793317351470) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130745) (lf 97862910869554) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838921751) (lf 774711497837576227) (lf 103365099421732) (lf 5838921751)) (node (lf 65424633159703) (lf 92362466721816) (lf 65424633159703) (lf 65424633159703)) (node (lf 139103322218709) (lf 7822257256844736544822) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023663) (lf 115455096930384) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 116559171977268) (lf 103365501911082) (lf 1319063)) (node (lf 1728707) (lf 8264916049926136627228) (lf 1728707) (lf 1728707)) (node (lf 134155989721252) (lf 105015978033160) (lf 134155989721252) (lf 134155989721252)) (node (lf 3326247) (lf 103363220209672) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1098979473275912200) (lf 1204357)) (node (lf 794657) (lf 1008906383028650038) (lf 8117459198623085019178) (lf 794657)) (node (lf 57729796874311) (lf 9150512887853136592924) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757368004680) (lf 105015709630476) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 92368641532038) (lf 3260781) (lf 101164465553420) (lf 92368641532038)) (node (lf 128105521160359) (lf 954842291477086224) (lf 1098976173398786098) (lf 128105521160359)) (node (lf 53331750412305) (lf 783720896652492844) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528305913909) (lf 91265841102886) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 720655664502898824) (lf 95668450738200) (lf 891794095449096212) (lf 720655664502898824)) (node (lf 96218744414351) (lf 8264961079325340647440) (lf 990902974870536260) (lf 96218744414351)) (node (lf 16644833494) (lf 954858784151896110) (lf 16644833494) (lf 16644833494)) (node (lf 16846315739) (lf 12819333188) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 878297596391964716) (lf 1098968476817391652) (lf 12550643867)) (node (lf 136351858475176) (lf 95661001654296) (lf 136351858475176) (lf 136351858475176)) (node (lf 12987084341976450695248) (lf 1117012562409111624) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3219847) (lf 127550597431391) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 7748524298456525225992) (lf 2483101701)) (node (lf 55528357437477) (lf 113262784528456) (lf 12617023536) (lf 55528357437477)) (node (lf 129207314800843) (lf 6862972514117985091624) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 860277698713649172) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3187075) (lf 909804095912099852) (lf 13624369291)) (node (lf 58827831877675) (lf 9150287701274697891856) (lf 909835988728627270) (lf 58827831877675)) (node (lf 118211795902611) (lf 1116987273641361452) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135041812513980628) (lf 105014769614890) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013723795) (lf 123156241842200) (lf 747687703466000420) (lf 12013723795)) (node (lf 1466419) (lf 8265069165716397735952) (lf 8117477228414757322822) (lf 1466419)) (node (lf 9224371956933029675162) (lf 8043744282121173909550) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067049149) (lf 115461539381316) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914386186381) (lf 1116999921515298860) (lf 891813892429758502) (lf 103914386186381)) (node (lf 9224227824150620029098) (lf 123151745351704) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 9298276019115222040654) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 6051198663690790535176) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1006706695) (lf 3211601) (lf 1098953083654602760) (lf 1006706695)) (node (lf 30239321546759) (lf 1117005968225271886) (lf 1044943972181000240) (lf 30239321546759)) (node (lf 7315480589) (lf 1116985074618105896) (lf 7315480589) (lf 7315480589)) (node (lf 1958123) (lf 945860935041040404) (lf 1958123) (lf 1958123))) (node (node (lf 702640716170477700) (lf 734172510832263184) (lf 738671707312914452) (lf 702640716170477700)) (node (lf 1417261) (lf 774698304234946576) (lf 1098999267706437724) (lf 1417261)) (node (lf 51132995510293) (lf 9150512896649229615148) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 115461539381296) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 878304192388087836) (lf 1098968476816900132) (lf 117108525670533)) (node (lf 8929061901273685835922) (lf 9298167898639304491024) (lf 990902975944425546) (lf 8929061901273685835922)) (node (lf 6510321693) (lf 123151745351732) (lf 6510321693) (lf 6510321693)) (node (lf 1007727) (lf 108864469827654) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615939724) (lf 1008901984982138926) (lf 9002920926362240368678) (lf 8117414157133615939724)) (node (lf 21475229728) (lf 7895963154052764991516) (lf 21475229728) (lf 21475229728)) (node (lf 7852597349) (lf 860264503768612872) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 747672308155727880) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133852209159) (lf 3408225) (lf 747674507178983436) (lf 40133852209159)) (node (lf 8486322024707295297670) (lf 1117012567442522202) (lf 103366442500146) (lf 8486322024707295297670)) (node (lf 100948774286038799349235726) (lf 9150512894450206359592) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679219) (lf 891817740586237988) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 954870333050617872) (lf 801722102901522452) (lf 13892706443)) (node (lf 103915460059277) (lf 8264925050528321617936) (lf 120958896275536) (lf 103915460059277)) (node (lf 12618104422856248672278) (lf 954858784151732270) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641238713) (lf 1044940128856637490) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642887) (lf 783718705078321192) (lf 909817289648930852) (lf 14429642887)) (node (lf 1396180759362191382) (lf 981877083783626776) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1135030266232520916) (lf 9150512902146787754038) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445859000902036996286) (lf 12818677840) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269903) (lf 119857706909748) (lf 990885382684278826) (lf 1269903)) (node (lf 47834058006599) (lf 7600842270470639566876) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274535) (lf 891817738707189768) (lf 7047274535) (lf 7047274535)) (node (lf 3457325) (lf 945830694041813000) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1044938476770623496) (lf 1204359)) (node (lf 123156108116112) (lf 1135014320695902262) (lf 990885383758381098) (lf 123156108116112)) (node (lf 44535120437257) (lf 6715389554328785485864) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757367775272) (lf 891789698409218060) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 5033271307) (lf 3285391) (lf 990893082487259148) (lf 5033271307)) (node (lf 128104447385737) (lf 1116971880478343184) (lf 12617973840) (lf 128104447385737)) (node (lf 53331750363153) (lf 7600842279266732589100) (lf 53331750363153) (lf 53331750363153)) (node (lf 112434676543674628493180980) (lf 1044940128051331110) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 87970662154376) (lf 100066497314840) (lf 7748542319452104507412) (lf 87970662154376)) (node (lf 1071961176664260750) (lf 7896044212248988041232) (lf 120952453726276) (lf 1071961176664260750)) (node (lf 51133398212635) (lf 1116988373153153070) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846119099) (lf 115461540249682) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 878301994438541356) (lf 101166210220070) (lf 12550627467)) (node (lf 67623924949035) (lf 927837185984806936) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450596896) (lf 7896161339924160348238) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3350935) (lf 5460866824533992112136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3424585) (lf 8117477194329896861704) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 119859854393416) (lf 12617351216) (lf 88255274414891845003001860)) (node (lf 1053955576127045770) (lf 7895990182247599030312) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250155) (lf 105013292957716) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946296333) (lf 3416479) (lf 9002920912068589207564) (lf 1946296333)) (node (lf 90068884478223274941366282) (lf 756683905725431824) (lf 108864000065606) (lf 90068884478223274941366282)) (node (lf 8929206034056162730178) (lf 7822239236948668891180) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147495) (lf 1044928579018416170) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161436819) (lf 138551552344088) (lf 846770199440212004) (lf 14161436819)) (node (lf 63225878437907) (lf 8043735258429244735504) (lf 1098987168514834502) (lf 63225878437907)) (node (lf 6510321755) (lf 8265123225404600696878) (lf 6510321755) (lf 6510321755)) (node (lf 139104664395965) (lf 127556167467076) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914654638229) (lf 107214061076526) (lf 103365233967142) (lf 103914654638229)) (node (lf 103916399599773) (lf 1008919572671741976) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990887) (lf 9298276025712291807322) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 666607517010395144) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3293523) (lf 7453151215494289850380) (lf 9597689991)) (node (lf 88858040197222780681601030) (lf 963886881576763476) (lf 111057922768944) (lf 88858040197222780681601030)) (node (lf 7315628113) (lf 837761894499958824) (lf 7315628113) (lf 7315628113)) (node (lf 16040943823) (lf 1044916484390510612) (lf 16040943823) (lf 16040943823))) (node (node (lf 774704907479523460) (lf 774708755769425936) (lf 846770198366470164) (lf 774704907479523460)) (node (lf 24741897609229) (lf 7895981161854204739600) (lf 12617121860) (lf 24741897609229)) (node (lf 16443416787) (lf 9298113870836938735660) (lf 16443416787) (lf 16443416787)) (node (lf 1693423836756623476) (lf 7248535600) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 116558232961156) (lf 963877533110681628) (lf 801730898994544676) (lf 116558232961156)) (node (lf 64324987297813) (lf 783712100156669976) (lf 115455969345616) (lf 64324987297813)) (node (lf 68725718556701) (lf 1117005965339246644) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 945866978798223434) (lf 2105595) (lf 2105595))) (node (node (lf 270359) (lf 1135002774548742190) (lf 8117513239619590307878) (lf 270359)) (node (lf 175930450772000) (lf 9297915703657241051164) (lf 175930450772000) (lf 175930450772000)) (node (lf 7315693637) (lf 860278797419986952) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 747672310303211528) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 846770197829599244) (lf 40133852274697)) (node (lf 57727112241189) (lf 1135030262339436640) (lf 103366039044146) (lf 57727112241189)) (node (lf 113813078204559) (lf 9150539916047970631720) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 945860936114782244) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842263877932630150) (lf 981891930814890000) (lf 945857086750343188) (lf 7600842263877932630150)) (node (lf 95119165653132) (lf 837748699420852240) (lf 115461338267730) (lf 95119165653132)) (node (lf 14430134423) (lf 1116988373152989230) (lf 14430134423) (lf 14430134423)) (node (lf 17249018041) (lf 12819300420) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330320810210796666888) (lf 837761900606865448) (lf 1098968476817063972) (lf 10330320810210796666888)) (node (lf 101717107859607) (lf 783720896249823256) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135028616763703452) (lf 963883575726948424) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056893) (lf 990907379560972370) (lf 1056893) (lf 1056893))) (node (node (lf 1564815) (lf 136350381572148) (lf 891813892698193962) (lf 1564815)) (node (lf 98531217785703672605851654) (lf 9150368772665060474908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 945860934235734024) (lf 16040927463) (lf 16040927463)) (node (lf 3506479) (lf 1098953083654111240) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 101164197117960) (lf 155653)) (node (lf 270365) (lf 927841589735833654) (lf 103365502173226) (lf 270365)) (node (lf 1035945575865442498) (lf 954848888547246108) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 1098983321566609416) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760605869319544422404) (lf 3309923) (lf 76971183046668) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 774698303697911824) (lf 1098976173398458418) (lf 57727649128485)) (node (lf 1071978770998018190) (lf 9298122875837170237480) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 1098983323445657636) (lf 16846315699) (lf 16846315699))) (node (node (lf 44533509398541) (lf 1134996725959720976) (lf 1098981673104474132) (lf 44533509398541)) (node (lf 26941189349415) (lf 1008885487811067920) (lf 108857020432452) (lf 26941189349415)) (node (lf 15101255893) (lf 7896026214343152943150) (lf 15101255893) (lf 15101255893)) (node (lf 8389615707) (lf 12348809296) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 927848736896958504) (lf 8117477209723059650596) (lf 1269787)) (node (lf 9076653869361651826838) (lf 927836086473162776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 1117009263874179144) (lf 778327) (lf 778327)) (node (lf 2105597) (lf 1098993770618060882) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1597579) (lf 3506497) (lf 945830694041976840) (lf 1597579)) (node (lf 417827) (lf 963872585778118714) (lf 12617973808) (lf 417827)) (node (lf 12101532530700077006856) (lf 7895981175048344272936) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638241449) (lf 945832893937762316) (lf 15638241449) (lf 15638241449))) (node (node (lf 9597722763) (lf 3252619) (lf 909804095509397516) (lf 9597722763)) (node (lf 8560118005452542083208) (lf 702640710196887568) (lf 111063023042628) (lf 8560118005452542083208)) (node (lf 102158438020456222141603906) (lf 9150368781461153497132) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028053) (lf 860285396771553322) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3422740499) (lf 113260637044760) (lf 81371108868116) (lf 3422740499)) (node (lf 3288719401) (lf 963849490866438160) (lf 115455969345604) (lf 3288719401)) (node (lf 121510733439131) (lf 9150512897748741242926) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 134153237921908) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10477894764999764770828) (lf 954870334929666092) (lf 1044926379994775590) (lf 10477894764999764770828)) (node (lf 103916399648939) (lf 4832264216) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 8265105228598277226574) (lf 942181) (lf 942181)) (node (lf 3178765) (lf 846753704886501384) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 1098953083654373384) (lf 10000343173)) (node (lf 1026915284316102818) (lf 138549404860488) (lf 115454224400432) (lf 1026915284316102818)) (node (lf 7315529803) (lf 837761893560385576) (lf 7315529803) (lf 7315529803)) (node (lf 8389501029) (lf 105013293121556) (lf 8389501029) (lf 8389501029))) (node (node (lf 95117487743115) (lf 3383707) (lf 1098955282677628940) (lf 95117487743115)) (node (lf 102815948431499) (lf 7822176171160722800656) (lf 1098989372101787722) (lf 102815948431499)) (node (lf 1744981) (lf 954857684640268332) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 12819300400) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 783712101566103580) (lf 103365099257892) (lf 46731190542357)) (node (lf 133603213631667) (lf 8265105194513416765456) (lf 945866977925791818) (lf 133603213631667)) (node (lf 8389369947) (lf 9298276001523035996206) (lf 8389369947) (lf 8389369947)) (node (lf 1139548161054572732) (lf 134148203995204) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 103914386137229) (lf 107214061240366) (lf 1044926379994939430) (lf 103914386137229)) (node (lf 138551150198956) (lf 1135030259721961496) (lf 138551150198956) (lf 138551150198956)) (node (lf 1925283) (lf 12818571312) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 6125057697579801018376) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 738667307924226060) (lf 13355835527)) (node (lf 100616656707719) (lf 981902379597906006) (lf 134148203872304) (lf 100616656707719)) (node (lf 7315431437) (lf 963862685005971496) (lf 7315431437) (lf 7315431437)) (node (lf 17181819112) (lf 860280998322323492) (lf 17181819112) (lf 17181819112))) (node (node (lf 5301723143) (lf 819744752043212816) (lf 81369229557780) (lf 5301723143)) (node (lf 59926672416781) (lf 6715398548333900709904) (lf 108864268271686) (lf 59926672416781)) (node (lf 16443482325) (lf 9150593961442522431532) (lf 16443482325) (lf 16443482325)) (node (lf 16712130805) (lf 891817741525762098) (lf 16712130805) (lf 16712130805))) (node (node (lf 1677910023) (lf 1116999920441557020) (lf 990893084097871908) (lf 1677910023)) (node (lf 1499191) (lf 1134992876326060056) (lf 990907373990936658) (lf 1499191)) (node (lf 139103053766869) (lf 1117015860944044084) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056439) (lf 111057922941002) (lf 2056439) (lf 2056439))) (node (node (lf 778263) (lf 13086818356) (lf 9003056034351061729318) (lf 778263)) (node (lf 680003) (lf 7822194192156302082076) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 860285394489851912) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 8117333079141820743688) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 945857085945036808) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 963877534855512118) (lf 945849385739649066) (lf 6509830169)) (node (lf 44535120453701) (lf 7896134290838605381660) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 860280996711710732) (lf 1908841) (lf 1908841))) (node (node (lf 79174032212100) (lf 3342697) (lf 801717704855011340) (lf 79174032212100)) (node (lf 92919941079177) (lf 837748699420622864) (lf 97863783284786) (lf 92919941079177)) (node (lf 5436465169) (lf 9150593959243499175976) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867109) (lf 103365233860646) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 82209907429036952849072136) (lf 107213658325016) (lf 990873288056537108) (lf 82209907429036952849072136)) (node (lf 11142328842871013457934) (lf 819734301850910736) (lf 1098987168514752580) (lf 11142328842871013457934)) (node (lf 136354475983060) (lf 7822257252446690033710) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980599019) (lf 127555697705055) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590957988797898440714) (lf 1008913530189774888) (lf 90167201890340) (lf 85232590957988797898440714)) (node (lf 136351858475176) (lf 1008900880973791256) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827031) (lf 1117010363385823304) (lf 1827031) (lf 1827031)) (node (lf 2105569) (lf 120953527591004) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1098953083654275080) (lf 1089541)) (node (lf 1466531) (lf 1008913531397734458) (lf 12348686384) (lf 1466531)) (node (lf 5302214667) (lf 9297933724652820332584) (lf 5302214667) (lf 5302214667)) (node (lf 7449976939) (lf 105012756578316) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 3449251) (lf 1098955282677530636) (lf 11476787339)) (node (lf 32438747504683) (lf 7822122127965194256400) (lf 127555697705028) (lf 32438747504683)) (node (lf 102158438020456222074355730) (lf 963864884029063212) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863588) (lf 105014769516586) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10403094675) (lf 117658683621400) (lf 747687701318516772) (lf 10403094675)) (node (lf 3288702993) (lf 1134986279256653840) (lf 1099005860212703300) (lf 3288702993)) (node (lf 138003407855771) (lf 8265096203806836424750) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025498824900700) (lf 111057050353732) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10478164982626875768844) (lf 1008900885470511148) (lf 8560090982201348735014) (lf 10478164982626875768844)) (node (lf 138001394393259) (lf 113254932742168) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 9150566958536455831630) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 8117197971152999383048) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 990866692060708872) (lf 11074183301)) (node (lf 1368103) (lf 963883583041880142) (lf 134148203774000) (lf 1368103)) (node (lf 5033730061) (lf 963862685005807656) (lf 5033730061) (lf 5033730061)) (node (lf 7449927727) (lf 909808494965243924) (lf 7449927727) (lf 7449927727))) (node (node (lf 95118293082253) (lf 13086818339) (lf 1098955282677858316) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 9150341744470226436112) (lf 990907379091210322) (lf 8633859947400709554314)) (node (lf 46734814781461) (lf 1135001672419442732) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 6375899184) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840614172431630340) (lf 819744752848519196) (lf 990882084149395492) (lf 83418980840614172431630340)) (node (lf 1089973376620322978) (lf 9150566924451595370512) (lf 8117513259410799607882) (lf 1089973376620322978)) (node (lf 68725987057749) (lf 1116994970222805044) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056879) (lf 945864786217418822) (lf 1056879) (lf 1056879))) (node (node (lf 6936696433977169445004) (lf 954870335063883822) (lf 909818389563260966) (lf 6936696433977169445004)) (node (lf 1564859) (lf 756690504137375772) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 115461539487826) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 738665111048454152) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3539291) (lf 738667310071709708) (lf 7305658333200028598407)) (node (lf 8486322024707362447522) (lf 1135024766928781398) (lf 1098999263142838320) (lf 8486322024707362447522)) (node (lf 12249124504285802430476) (lf 1134999473396187176) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 2097384) (lf 105015978262564) (lf 2097384) (lf 2097384))) (node (node (lf 11745239183) (lf 927831143100301328) (lf 828760197903564820) (lf 11745239183)) (node (lf 11068532859376786292748) (lf 7822203192758487072784) (lf 990902981313134666) (lf 11068532859376786292748)) (node (lf 1098999269653364884) (lf 837765192095268910) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303956283625) (lf 945860937054306354) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159251) (lf 774711505823563816) (lf 909830489828311076) (lf 12282159251)) (node (lf 1396146124410372118) (lf 92363808899096) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 123709890928797) (lf 963870381587365942) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023615) (lf 120952655151184) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 116561319460916) (lf 93463052156970) (lf 1319055)) (node (lf 5704851525) (lf 9150359765465805717532) (lf 5704851525) (lf 5704851525)) (node (lf 1892455) (lf 103363220594696) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 74771354484744) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 103363220373512) (lf 1335429)) (node (lf 10805813393) (lf 1008913531129298998) (lf 990885382684540970) (lf 10805813393)) (node (lf 44535120453641) (lf 9298140883638609985564) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196222757368004648) (lf 103363489030156) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 92368641532036) (lf 3309933) (lf 891813890684928012) (lf 92368641532036)) (node (lf 128104447402121) (lf 963849490866044944) (lf 12617973828) (lf 128104447402121)) (node (lf 6510223433) (lf 6715398563727063498796) (lf 6510223433) (lf 6510223433)) (node (lf 68727329169461) (lf 945860936248999974) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 79724123619464) (lf 107214061027352) (lf 8117459186528457113620) (lf 79724123619464)) (node (lf 131403384971431) (lf 9150404794865009737744) (lf 111057922768964) (lf 131403384971431)) (node (lf 16644833492) (lf 963865983540854830) (lf 16644833492) (lf 16644833492)) (node (lf 16846315707) (lf 12617244740) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 94568939159596) (lf 765703199339659302) (lf 14698127515)) (node (lf 16644513960) (lf 819750793317302296) (lf 16644513960) (lf 16644513960)) (node (lf 12986944728738600452128) (lf 1117015860944044104) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260675) (lf 1099005865245966440) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 8117459179931387346952) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 116561319460936) (lf 111063291478064) (lf 88253503491431971867082756)) (node (lf 120410416439435) (lf 783718698971414568) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 860278798225293332) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3219847) (lf 7748542315054057996300) (lf 13624500363)) (node (lf 32438747488267) (lf 9297861653864642740240) (lf 108863999836230) (lf 32438747488267)) (node (lf 133605361361107) (lf 1135001672419278892) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982748884) (lf 945860936517435434) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14161207443) (lf 123158389325848) (lf 8560036937906308562980) (lf 14161207443)) (node (lf 32439284441139) (lf 9150512881256066826256) (lf 990900775847329862) (lf 32439284441139)) (node (lf 9224371956933029609626) (lf 8265105211006091182126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719069) (lf 115455096930372) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230797) (lf 1135001675037114412) (lf 101166210482214) (lf 121506572230797)) (node (lf 9224227824150620029082) (lf 136347495497752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 8265123246295321624660) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 6567707497755597504520) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617319431) (lf 3162451) (lf 6051198665889813790732) (lf 2617319431)) (node (lf 56628540153895) (lf 1117005970372755534) (lf 108858899480624) (lf 56628540153895)) (node (lf 6241787973) (lf 1134999473396023336) (lf 6241787973) (lf 6241787973)) (node (lf 1958119) (lf 945837291984273428) (lf 1958119) (lf 1958119))) (node (node (lf 774698310208405636) (lf 878287698908119056) (lf 7305649324896429572116) (lf 774698310208405636)) (node (lf 26941055131685) (lf 774698305577123856) (lf 134152767570028) (lf 26941055131685)) (node (lf 64327672045589) (lf 8043735273822407524396) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 115455096930352) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771907383428) (lf 107212853280796) (lf 828760198977306660) (lf 85771907383428)) (node (lf 29140480991253) (lf 9298275985030361579536) (lf 9003002010946742485066) (lf 29140480991253)) (node (lf 68725987057693) (lf 136347495497780) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 108858899685446) (lf 974959) (lf 974959))) (node (node (lf 8117414155484147122316) (lf 1008913530592428078) (lf 990883183661285414) (lf 8117414155484147122316)) (node (lf 21475885104) (lf 8043537106642709839900) (lf 21475885104) (lf 21475885104)) (node (lf 7047258181) (lf 860268901815189512) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 828753600028393480) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541666164741) (lf 3440993) (lf 747674509326467084) (lf 22541666164741)) (node (lf 1384489) (lf 1135026965952036954) (lf 101167015690290) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 7896161319033439420456) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 909832139095752740) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 963859940119330832) (lf 103366442254356) (lf 11745222791)) (node (lf 103915460010125) (lf 9150368766067990708240) (lf 127555966140496) (lf 103915460010125)) (node (lf 12618104422856248573974) (lf 963865983540690990) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114361) (lf 105015306715186) (lf 16712114361) (lf 16712114361))) (node (node (lf 14429905047) (lf 92369915904040) (lf 90165322743844) (lf 14429905047)) (node (lf 101717107957927) (lf 1008898681950502936) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008927827197329564) (lf 8265105215404137693238) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105473) (lf 7248535632) (lf 2105473) (lf 2105473))) (node (node (lf 1564827) (lf 119859854393396) (lf 93465736511530) (lf 1564827)) (node (lf 56630151028807) (lf 7822203199355556839452) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449927719) (lf 891787499385962504) (lf 7449927719) (lf 7449927719)) (node (lf 3359023) (lf 990866690986606600) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 103363220701192) (lf 1335431)) (node (lf 1335331) (lf 107214866546746) (lf 101167015542832) (lf 1335331)) (node (lf 57729259970569) (lf 6862963506918730334248) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757233557544) (lf 909832137485139980) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 2885804043) (lf 3482023) (lf 101164465881100) (lf 2885804043)) (node (lf 128105521160329) (lf 1134986279256260624) (lf 127555966795880) (lf 128105521160329)) (node (lf 12396644407632502259728) (lf 7822203208151649861676) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 139104933028083) (lf 1044926379995160614) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 107214597963800) (lf 8117477200926966628372) (lf 1204243)) (node (lf 1071961176664227982) (lf 8264979093723850162192) (lf 127550328799300) (lf 1071961176664227982)) (node (lf 104576584825608357357961242) (lf 1135002771931070510) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 120959098388572) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 837764099630121004) (lf 103365233475622) (lf 14698111115)) (node (lf 1414162721943142426) (lf 954858784151683096) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17248821469) (lf 8043735292514105196622) (lf 17248821469) (lf 17248821469)) (node (lf 3178761) (lf 6051162634893771505672) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 909801898767892488) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 123156241842248) (lf 134153036005424) (lf 88255274414894044026257412)) (node (lf 1053962173196812426) (lf 8264925063722461151272) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15772246187) (lf 81370236190740) (lf 15772246187) (lf 15772246187))) (node (node (lf 3020038157) (lf 3441021) (lf 945832893065330700) (lf 3020038157)) (node (lf 90068884532266470469812234) (lf 6715371526736136437776) (lf 1098987173078532166) (lf 90068884532266470469812234)) (node (lf 8043744303020015894674) (lf 8264961094718503436332) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 105014769844266) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 756694358065217564) (lf 765702101975515172) (lf 7748434236364146507923)) (node (lf 92487031301390908245950482) (lf 8265096187314162008080) (lf 8117513257211776352326) (lf 92487031301390908245950482)) (node (lf 68725987057755) (lf 9150566940944269787182) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975708) (lf 127550328922180) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506840682645) (lf 878301994572759086) (lf 1098981674312433702) (lf 121506840682645)) (node (lf 139100906021037) (lf 1117005965339246616) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892547) (lf 9298276029010826690656) (lf 1892547) (lf 1892547)) (node (lf 3473689) (lf 7748299118475156291592) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10134560903) (lf 3342675) (lf 666609716033650700) (lf 10134560903)) (node (lf 88859811120685952419553314) (lf 981901280086278228) (lf 115454224498736) (lf 88859811120685952419553314)) (node (lf 6241787917) (lf 8264979106917989695528) (lf 6241787917) (lf 6241787917)) (node (lf 16040943791) (lf 105013293449236) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 783715955024183312) (lf 7453250299084138692628) (lf 1171471)) (node (lf 59926403964965) (lf 8264916043329066860560) (lf 120958896275524) (lf 59926403964965)) (node (lf 14295916693) (lf 8265105209906579554348) (lf 14295916693) (lf 14295916693)) (node (lf 1693419988264583272) (lf 134153237332016) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 954848892909928580) (lf 981874339434151964) (lf 103366442385444) (lf 954848892909928580)) (node (lf 1387137825643986964) (lf 85766739034136) (lf 1098993765584617552) (lf 1387137825643986964)) (node (lf 8389369885) (lf 1117009263874179124) (lf 8389369885) (lf 8389369885)) (node (lf 2105591) (lf 990902981514461258) (lf 2105591) (lf 2105591))) (node (node (lf 778273) (lf 1135014320159031342) (lf 8560235097389424853030) (lf 778273)) (node (lf 1597507) (lf 6420241642551826022428) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 747672311309844488) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 8560036922513145774088) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 765688909715030028) (lf 40134926016521)) (node (lf 26940786663433) (lf 1135030264486920288) (lf 103366039273522) (lf 26940786663433)) (node (lf 131405532717199) (lf 9298113868637915480104) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 990896932388569124) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 1008895936393117712) (lf 101165002752020) (lf 1187857)) (node (lf 103365704237196) (lf 79169669464080) (lf 1098993770416734290) (lf 103365704237196)) (node (lf 16577650887) (lf 1135002771930906670) (lf 16577650887) (lf 16577650887)) (node (lf 16712016057) (lf 12348809284) (lf 16712016057) (lf 16712016057))) (node (node (lf 1261025489527685140) (lf 878304193193394216) (lf 891802891542118436) (lf 1261025489527685140)) (node (lf 100617327796375) (lf 94561490010136) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232471708) (lf 1008919572671742024) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658034785) (lf 1044950575089516626) (lf 8658034785) (lf 8658034785))) (node (node (lf 8191210140627507527822) (lf 136352529055796) (lf 909828291207708714) (lf 8191210140627507527822)) (node (lf 98531217821732469624815622) (lf 9297942725255005323292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 990896930509520904) (lf 16577798375) (lf 16577798375)) (node (lf 3244337) (lf 828760197098258440) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3326259) (lf 891813890416492552) (lf 286725)) (node (lf 6509830173) (lf 927848737836482614) (lf 103365502402602) (lf 6509830173)) (node (lf 963883583311200390) (lf 963856087936204828) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781959) (lf 860268902083624972) (lf 16577781959) (lf 16577781959))) (node (node (lf 92918464454791) (lf 3342691) (lf 990868890009862156) (lf 92918464454791)) (node (lf 57727112224777) (lf 783705503086870544) (lf 8117459203021131530290) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 8265123222106065813544) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 860285396503117862) (lf 16309182643) (lf 16309182643))) (node (node (lf 44533509398537) (lf 1135014318145765392) (lf 909808493555908628) (lf 44533509398537)) (node (lf 25841409253391) (lf 1116971880478572560) (lf 990900775847247940) (lf 25841409253391)) (node (lf 16711868629) (lf 8264961095818015064110) (lf 16711868629) (lf 16711868629)) (node (lf 8389615675) (lf 115461540216914) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 954870334661230632) (lf 909817291930681380) (lf 3959660571)) (node (lf 9076653868811560468630) (lf 954857684640038936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 1135023662652096584) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 1044956072647655516) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335443) (lf 3522881) (lf 990866690986770440) (lf 1335443)) (node (lf 1351843) (lf 981886984287633466) (lf 12348588080) (lf 1351843)) (node (lf 1663051) (lf 8043555127638289121320) (lf 1663051) (lf 1663051)) (node (lf 16712016041) (lf 990896930777956364) (lf 16712016041) (lf 16712016041))) (node (node (lf 10403029131) (lf 3375481) (lf 76971183210508) (lf 10403029131)) (node (lf 1044936279962468488) (lf 6715317483540607893520) (lf 12348686404) (lf 1044936279962468488)) (node (lf 102157552558725185994768402) (lf 9297942734051098345516) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641205973) (lf 105015709876266) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5570256915) (lf 113262784528408) (lf 1098959680724140052) (lf 5570256915)) (node (lf 26941189333009) (lf 981863889644355600) (lf 1098993765584617540) (lf 26941189333009)) (node (lf 138003542139083) (lf 9298086850338686091310) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227619436) (lf 108864469516356) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10478164982626875818004) (lf 963864889196724268) (lf 91266713255974) (lf 10478164982626875818004)) (node (lf 103916399648923) (lf 136347495333912) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 9150548944137946316878) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 630578719186059272) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 8117513223126915891208) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 138551552344136) (lf 120952453627952) (lf 8412490009117514285188)) (node (lf 5436432397) (lf 92363808997416) (lf 5436432397) (lf 5436432397)) (node (lf 8389500973) (lf 81370236354580) (lf 8389500973) (lf 8389500973))) (node (node (lf 95118293049483) (lf 3408255) (lf 945832894810177548) (lf 95118293049483)) (node (lf 129205167055019) (lf 7895963147455695224848) (lf 120958627840080) (lf 129205167055019)) (node (lf 51132995625029) (lf 963864884029227052) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130791) (lf 12819333168) (lf 16712130791) (lf 16712130791))) (node (node (lf 29138736029701) (lf 878297595318222876) (lf 90164517273636) (lf 29138736029701)) (node (lf 133602945163411) (lf 9150548910053085855760) (lf 990902974870585418) (lf 133602945163411)) (node (lf 6241869853) (lf 954863182198259764) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609204125884) (lf 909835989198389318) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121506572181645) (lf 927837191689322542) (lf 91266713419814) (lf 121506572181645)) (node (lf 138551150198940) (lf 6346436651858344083484) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990851) (lf 105015306608690) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 738665108900970504) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 828752500785184780) (lf 11208417415)) (node (lf 100617059360903) (lf 1008923975214694486) (lf 990907372917112880) (lf 100617059360903)) (node (lf 7315628045) (lf 981877083783888936) (lf 7315628045) (lf 7315628045)) (node (lf 1949928) (lf 105014366699556) (lf 1949928) (lf 1949928))) (node (node (lf 5301985295) (lf 837759150552727568) (lf 945837291111579668) (lf 5301985295)) (node (lf 59926403915789) (lf 6862972500923845558288) (lf 1044943977818423366) (lf 59926403915789)) (node (lf 14832803989) (lf 9298167914032467279916) (lf 14832803989) (lf 14832803989)) (node (lf 16712130793) (lf 909832140035276850) (lf 16712130793) (lf 16712130793))) (node (node (lf 3691192343) (lf 1134996726765027356) (lf 101166076493860) (lf 3691192343)) (node (lf 65424633258023) (lf 774711497837576216) (lf 1098993765584830546) (lf 65424633258023)) (node (lf 121510733455517) (lf 1135030259721961524) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056431) (lf 1098989372571549770) (lf 2056431) (lf 2056431))) (node (node (lf 10551960966120767406094) (lf 113260637044788) (lf 1098969576329019430) (lf 10551960966120767406094)) (node (lf 1630403) (lf 7895981168451274506268) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 105015709597704) (lf 15638241445) (lf 15638241445)) (node (lf 3227943) (lf 801715503818473480) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 1044936277747367944) (lf 1106053)) (node (lf 270353) (lf 981884785264377910) (lf 990885382684442666) (lf 270353)) (node (lf 57729259987013) (lf 8043708243428550230044) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 105012756086796) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 756683911430455428) (lf 3178861) (lf 801717706734059532) (lf 756683911430455428)) (node (lf 128104447402149) (lf 79169669234704) (lf 1098976173398556722) (lf 128104447402149)) (node (lf 53331750412361) (lf 9298167911833444024360) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727597867093) (lf 105014501081126) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79724190736521) (lf 94568939094040) (lf 81371108769812) (lf 79724190736521)) (node (lf 11142328842871013425166) (lf 7822239221555506102288) (lf 111056043720772) (lf 11142328842871013425166)) (node (lf 15034138836) (lf 8264979110216524578862) (lf 15034138836) (lf 15034138836)) (node (lf 16980599003) (lf 12819300460) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 1134999476013858856) (lf 1098968476817162276) (lf 10537361555)) (node (lf 16644513974) (lf 1116987273641295896) (lf 16644513974) (lf 16644513974)) (node (lf 1827023) (lf 1135024762163740744) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 1098999268176199772) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3260741) (lf 7453376393276635529224) (lf 872488965)) (node (lf 1351717) (lf 1135014320964337722) (lf 12348915760) (lf 1351717)) (node (lf 7181393995) (lf 783718697629237288) (lf 7181393995) (lf 7181393995)) (node (lf 7315742795) (lf 76973062479884) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3506553) (lf 891789697402585100) (lf 13624270987)) (node (lf 58827026571307) (lf 7895909104260166680592) (lf 12348915780) (lf 58827026571307)) (node (lf 120410953392339) (lf 981879282806980652) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863572) (lf 93464864260138) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013707411) (lf 117660831105048) (lf 828753601907441700) (lf 12013707411)) (node (lf 3288670225) (lf 7822347307946563190800) (lf 134148204101700) (lf 3288670225)) (node (lf 9224371956933029675210) (lf 9150539919346505515054) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 12818448452) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86322065875085) (lf 1008913530458210348) (lf 103366442401830) (lf 86322065875085)) (node (lf 102816351084699) (lf 116553870278680) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 9150593980134220103758) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 8559919828922833928200) (lf 3490065) (lf 3490065)))) (node (node (node (lf 738671712145571973) (lf 3490127) (lf 9003001974662858768392) (lf 738671712145571973)) (node (lf 30239724216359) (lf 1008919577168183374) (lf 108857020432432) (lf 30239724216359)) (node (lf 7315628107) (lf 981877083783725096) (lf 7315628107) (lf 7315628107)) (node (lf 7449731119) (lf 105013293219860) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293049477) (lf 89619861536784) (lf 738671705970737172) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 9297915697060171284496) (lf 1098993770148298834) (lf 8633913990596238000266)) (node (lf 64327135158293) (lf 7896134299634698403884) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 111063492804656) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840616371454885892) (lf 878301993364799516) (lf 1044925280483147812) (lf 83418980840616371454885892)) (node (lf 1089971177395601554) (lf 9298140877041540218896) (lf 945866979670638666) (lf 1089971177395601554)) (node (lf 53332555767837) (lf 113254932742196) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 1044943978019749958) (lf 1056863) (lf 1056863))) (node (node (lf 8117288054694580748428) (lf 963877534318641198) (lf 8560199068592405823526) (lf 8117288054694580748428)) (node (lf 1564855) (lf 7600815248872875294748) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 127556167467103) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 8560027915313891016712) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3318163) (lf 738667311950757900) (lf 1122313)) (node (lf 8486285992611741450374) (lf 1008926174237950042) (lf 127550597431344) (lf 8486285992611741450374)) (node (lf 1695823) (lf 7822347321140702724136) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 105014366863396) (lf 1990771) (lf 1990771))) (node (node (lf 13892722831) (lf 927848735286345744) (lf 801722102096216084) (lf 13892722831)) (node (lf 103915460059301) (lf 7895990169053459496976) (lf 111063291756618) (lf 103915460059301)) (node (lf 1761367) (lf 95662343880750) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 990896933328093234) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429642899) (lf 774711499381112872) (lf 103365099520036) (lf 14429642899)) (node (lf 1396180759362289702) (lf 954855485616750616) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 139103322218653) (lf 1116992771199664182) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 127556167467088) (lf 1958111) (lf 1958111))) (node (node (lf 1564833) (lf 117658683621428) (lf 891806189405732906) (lf 1564833)) (node (lf 97926681115941660810297348) (lf 783712100559470620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 105012487815176) (lf 7449944167) (lf 7449944167)) (node (lf 3375405) (lf 891787497708060680) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 891816089439748104) (lf 1597573)) (node (lf 15100813469) (lf 1116999922186387510) (lf 93465736773674) (lf 15100813469)) (node (lf 57729259986953) (lf 9150593952646429409308) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282128667113555558440) (lf 105012756250636) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1138699) (lf 3342701) (lf 909828289194442764) (lf 1138699)) (node (lf 101716168319113) (lf 981863889643962384) (lf 108864269123654) (lf 101716168319113)) (node (lf 5436416017) (lf 6862972516317008347180) (lf 5436416017) (lf 5436416017)) (node (lf 112434676557187077582389332) (lf 945847187588923430) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 87970662170764) (lf 10939170840) (lf 9002902902068126203924) (lf 87970662170764)) (node (lf 855780147877691534) (lf 9297978747454954586128) (lf 1098989367538040900) (lf 855780147877691534)) (node (lf 1794139) (lf 981880382318772270) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 12819333200) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 107213926858796) (lf 846770199574429734) (lf 12550627475)) (node (lf 1531963) (lf 837765192095219736) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 1135030259721961544) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3285391) (lf 134153237332076) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 8560181037701221892104) (lf 1409392645)) (node (lf 88255274414894044227608610) (lf 117658683621448) (lf 12617121840) (lf 88255274414894044227608610)) (node (lf 1053962173398212802) (lf 7600842277067709333544) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943787) (lf 747678908379611156) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3375485) (lf 8117477196528920117260) (lf 1155085)) (node (lf 58827831894059) (lf 6346436645261274316816) (lf 945864785747656774) (lf 58827831894059)) (node (lf 133605361377491) (lf 819749695013699628) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 945849386612178986) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 136350381572120) (lf 765702099828031524) (lf 12013756563)) (node (lf 32439284424723) (lf 9298086833846011674640) (lf 1044943972181082182) (lf 32439284424723)) (node (lf 9224371956382669815962) (lf 9150548926545760272430) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719037) (lf 120959097602116) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719730843) (lf 95668450787374) (lf 101166210711590) (lf 121508719730843)) (node (lf 9224227824150619963546) (lf 963883575726948376) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 8265123247394833252438) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 666607516205088776) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3195219) (lf 828743704692031500) (lf 4764803079)) (node (lf 30239724199943) (lf 1135020366734786638) (lf 111056043720752) (lf 30239724199943)) (node (lf 7315529797) (lf 7822239234749645635624) (lf 7315529797) (lf 7315529797)) (node (lf 1958095) (lf 990896931314827284) (lf 1958095) (lf 1958095))) (node (node (lf 774704907479523466) (lf 756694357259911184) (lf 738671708118220820) (lf 774704907479523466)) (node (lf 26941055131661) (lf 7600833256674315042832) (lf 108864268189764) (lf 26941055131661)) (node (lf 64327135043605) (lf 8265096202707324796972) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 127550328922160) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 954848892909928580) (lf 927848736091652124) (lf 801730898189238308) (lf 954848892909928580)) (node (lf 64324987412517) (lf 756690501989793816) (lf 1098989367538319434) (lf 64324987412517)) (node (lf 8389369941) (lf 138546787188788) (lf 8389369941) (lf 8389369941)) (node (lf 974943) (lf 1098987173548294214) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615890572) (lf 1116988376039227438) (lf 1044926379995037734) (lf 8117414157133615890572)) (node (lf 21475885088) (lf 8264898035527627112476) (lf 21475885088) (lf 21475885088)) (node (lf 7047258149) (lf 666607518017028104) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 747672309497905160) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852209157) (lf 3473761) (lf 747674511205515276) (lf 40133852209157)) (node (lf 26940786663461) (lf 1117015863829921888) (lf 101167015788594) (lf 26940786663461)) (node (lf 100949364644900102929432590) (lf 8043735271623384268840) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 105014366961700) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 963877532305375248) (lf 101165002424340) (lf 13892706439)) (node (lf 846771849111306380) (lf 9297942718657935556624) (lf 12617351248) (lf 846771849111306380)) (node (lf 14430134471) (lf 981880382318608430) (lf 14430134471) (lf 14430134471)) (node (lf 17249018089) (lf 1098983324385181746) (lf 17249018089) (lf 17249018089))) (node (node (lf 963870385950048390) (lf 819747502097350696) (lf 990882084149559332) (lf 963870385950048390)) (node (lf 101717107957911) (lf 1116985074618007576) (lf 101717107957911) (lf 101717107957911)) (node (lf 9298167940976811344028) (lf 8043708259921224646714) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067577) (lf 134153237332048) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826971) (lf 123156241842228) (lf 846774597889441834) (lf 1826971)) (node (lf 98531217821735768226848834) (lf 8043564128240474112028) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798631) (lf 909832137216704520) (lf 7986798631) (lf 7986798631)) (node (lf 3408175) (lf 1044909887320358920) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 891787497708224520) (lf 1597575)) (node (lf 303139) (lf 927843788759089210) (lf 103366038798384) (lf 303139)) (node (lf 57729796874249) (lf 774711499716657192) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016103) (lf 909804096918732812) (lf 16712016103) (lf 16712016103))) (node (node (lf 5033287691) (lf 3178869) (lf 1098979473544347660) (lf 5033287691)) (node (lf 828755251310133384) (lf 6198808649475800924176) (lf 12617973868) (lf 828755251310133384)) (node (lf 1728595) (lf 7895990184446622285868) (lf 1728595) (lf 1728595)) (node (lf 136905641320661) (lf 91266713640998) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1812111379) (lf 107214866432024) (lf 9002920916466635718676) (lf 1812111379)) (node (lf 26941189365801) (lf 9150422809263519252496) (lf 7248412740) (lf 26941189365801)) (node (lf 104576584825608357357895706) (lf 7822347324439237607470) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 127556168155240) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698373275) (lf 94568939323436) (lf 91264028901414) (lf 14698373275)) (node (lf 1414197357163462698) (lf 1008901980485435416) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 15101304993) (lf 8265096221399022469198) (lf 15101304993) (lf 15101304993)) (node (lf 3211529) (lf 6124949611188743929864) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 990866690986868744) (lf 4630683653)) (node (lf 95119098552453) (lf 123158389325896) (lf 108856349327408) (lf 95119098552453)) (node (lf 8634058124478159274122) (lf 9150368779262130241576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1126030764498567338) (lf 860285395295158292) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3020136461) (lf 3506557) (lf 990868890010124300) (lf 3020136461)) (node (lf 102816082665643) (lf 6862945479326081286160) (lf 111063023091786) (lf 102816082665643)) (node (lf 8929188018558074372242) (lf 7822257251347178405932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147447) (lf 93465736896554) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 774708756574732316) (lf 765702103854563364) (lf 1220629)) (node (lf 92487031319405306755432466) (lf 9150539902853831098384) (lf 990900776921169990) (lf 92487031319405306755432466)) (node (lf 53332555816989) (lf 9298140893534214635566) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975676) (lf 12818677828) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914654638221) (lf 837765199141748782) (lf 91264834371622) (lf 103914654638221)) (node (lf 139100906021021) (lf 1008926169741606936) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 105012488036360) (lf 1892515) (lf 1892515)) (node (lf 3490073) (lf 8117233999950018412552) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 8117234002149041668108) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 1008922877850550356) (lf 120952453726256) (lf 88859811084653856798556166)) (node (lf 7315529741) (lf 9150422822457658785832) (lf 7315529741) (lf 7315529741)) (node (lf 16040911023) (lf 81371108990996) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 878297594512916496) (lf 101165002260500) (lf 3154255887)) (node (lf 59926403964941) (lf 9150359758868735950864) (lf 127555966140484) (lf 59926403964941)) (node (lf 134705007206611) (lf 9150548925446248644652) (lf 134705007206611) (lf 134705007206611)) (node (lf 1693423836756623464) (lf 105015709941810) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 116558702747780) (lf 981891931620196380) (lf 101166076166180) (lf 116558702747780)) (node (lf 1387172460461703204) (lf 981870486713761816) (lf 120953527566416) (lf 1387172460461703204)) (node (lf 123709890978005) (lf 1008926169741606964) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105583) (lf 990902975072010314) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 100066497314868) (lf 9002956955159259398182) (lf 221207)) (node (lf 565315) (lf 774704901304713244) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 860280996443275272) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 747672312182259720) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926082057) (lf 3162467) (lf 101164465389580) (lf 40134926082057)) (node (lf 57727649128487) (lf 1135043458626453624) (lf 945853783786160178) (lf 57727649128487)) (node (lf 1071978770998051014) (lf 8043744278822639026216) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 1044940127917113380) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854089) (lf 1008913528579162128) (lf 1098979474081218580) (lf 26939175854089)) (node (lf 846771849111306380) (lf 927820693310439440) (lf 120958896406620) (lf 846771849111306380)) (node (lf 14430036119) (lf 819750794525327406) (lf 14430036119) (lf 14430036119)) (node (lf 9445854497302812360888) (lf 108864470450246) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1261021641035644936) (lf 92369916067880) (lf 8117459195324550135844) (lf 1261021641035644936)) (node (lf 135801968418983) (lf 819749693805658136) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 1117005965339246664) (lf 1826911) (lf 1826911)) (node (lf 1056889) (lf 1044950569250971730) (lf 1056889) (lf 1056889))) (node (node (lf 1318945) (lf 138549404860468) (lf 101166478917674) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 85766739230748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 1044909887320743944) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 801715505831755784) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p32995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x101a21dc3e9087510f61f4843c89830fac26045378b1614da299c58b0a6514c62c585308a6b162c29a537d87d24df22d0c5890b4150f6115943ca7ab08b49ea53b1879e4ec29cac2292729527608c806304dd526e0be949990ea1eee45687ba863709ac13886050635525e098815ca92b14940fe5493807e0fba406c8ad1019524603181fca91f1964332548d84d609b400785af0491522e34c83ef114720c445154898242518aa43c4e7012952163d988a28c13182430086fea90706740af548181ea03c401543ef87be0fbaa3fc5bd003e09baa3ec5810f02165a25fc3eb097d51ee2a7945ea8f30f440769398a8ef16bc06d5475844e1804a05800f04e151ce1028187034d51c607481fc8f9b20a43e6545f8426517aa37c7110765166e2c0859aa8db1804314546b8caa194c2e6546990ea22ae45688aaa8cf112c23290baa8cb1d743b2873ca8c70f7c01f814d28360fba25fc687097d51863c2873ea5fb441497e84cd25c549a692690eb099a49a225fc13b097d517e2c087810b2e4f841ec545d87d218f42e643b5879a0ed2a2dc05f0115516600b801f0115515e3af8742a8ab017c13854538c1218143b9433d844a0cf2a28c3eb026212faa27c71107694f5e3c293d6a89b0fac25f47a190de1e82a25c045012151261c281710121511e1f385ff08115116986931708e24c82a21c2290c0209b2a20c0df061d0ede1e683b6a87f0f3438883b6a87b18f405a82cea8771ddc3488728a87308540668116863b0f4418e54358baa186232fc3190cbb197c32e85cc857b088c04c82bca86750cca1a90a908964322a1ad433286a11248555437883a17541f75435889e50ce85c90b708c24292a18c45d08b2111c989542f9a360ca45954fdf9fbe3fe413f9050a33f467c1409248a85b11442269328a8570f3433c867d076550a611180a30579509e11382f5049520c64378830a84b048c01e835b099e4eb4a11d3a902991ece43787b2a843012c121424b8096092aa0fc73b283b1394357541b90661ed640d87b4a83311842318fb0a707182c9c154178296069a241c58901de120aa0ac0ed022d504e3bd83d68e8f0334063874700c600aaa08c0070fad1be638587830ee51ba637486f90ee51ffe05182ba823722cc3ff4115823607b408a540fa81e17842ee932ea81f45e42ec917aa81b1e7c416540b8bce036aa04c3752705501e0159389068e0e0aa02c04b01b5500e0558438a80316349c5802b031e07f29ffc81d0feb23143fa53fd90e61f1e45d87c68e171c3438585cc848f452c8d182791fe1036e113824681af035c00880da84df08a413753fb815610ea9c1c22927054fe6931844b24ad4fbe859931f27de4c3a859d0b3089a112c86150b3a692119485953f78c7210ec21b80230e2617329fac279231940e68119043089640e29f9c70f0ad21d0a9f8c1890a3d4fbe229844b214d3e6e2c780f91f354fb6055843ca7d71c4c25a8532a7d3408c82184651f554f9e9f3931f08c6430a9f3c46108ce429a9f2d0bf26be119498d53e38b02084c9ef859927c3209443cc87b10f14f7e10983daa7bb0124096802aa7b71c240c583a0a7b30f3438c93d78ca61dca9eac68702760d3a0ebc6770b9a1b1c35841d583aa07a40eb53d386b2135c090814ea7a3175c11d53cf8bf201641fe53cd84f24dc49e5c08327931f643cfc8b50f3d4f1e32c8668a78b072c06c53c38f0a1cf29e0c85f118a1eda9dfc28726e14ef63c8882aa7770a1416a9370a7731c8c26a869aa76f068c0a753b581a206bc0dc81fc9123229444853b3837e06cc0fe47978f2e228434d53b18daa05d41c142398076088c16d85e304714ebe2678123029d4eb62f0835b04794eae0a793a98fba1ec644d87b0a74f1b8c3768772a74b05a435e93a383024e8636f939f8f7e21ec457539d89d202529cdc6570cd14e6632c831c848b059c35f83730dbe202c46288a682bf1c3c29941598bce091204ac15f00260562049c095001e024a9cbc6e70dee1dca422c3e910894e56300829306f6019c138466d825a0552333c6670ebe19b2422c63d016a10ea096c12d025607f23f1c8450fc53e6e330848291170f4418d4747835e06e406381fd0256222a3a2c7450eb61d1a445c22901a600ac0d781b91f3520fe22792408fd7163c241479b8f361faa41cc86f107120d6459883e8f231e4441a4845916622223f6c89d1089001e45987ec8007001c0018631057521663cb8858906f17c41fd47938f26222a401c797100520063c988368fcb1f9445a8800862f0f4418b539391661f8a9c8c22704954e3e2f98618a71b21dc3d6c89d0f594e2e0b7817300554e260b8816d00554e1e38781950a654e1606f832902194e0e0358270a703204c46288b6a3eb04bc1a746b5810e022401546af8d6a16cc3575079a0fa41e417391f4a0fb0b8c17082d520f9454e832915105be44da838d19322a60b94838537f88c240fa9bec191032a10f29bdd37b25861194952537b88a61134957537987d24de4977846525b14de6229844d25c14dde114801f0b7a09ca9bac1ed03e6074a9b9c375071d4dc610f8238a6df45141ab921ea6db457493983572541415624a849709122cca7cec0631f37019c0fe403780920572017c0371f3600bc01990549f3700dc7d980391f3500de0188037007a3e729b5c21307ad) (ReplayFast.packedGroup 6 0x53c46b28c032a67081c2aa87792a0154c606580c5005554be29b8535095e15f2a96c16b09e9548e0c38555040e21cc3e380bb035153c61e5878d180635a4a78945f13fa27ec1e3877b040a548c58380bb2a5254ae9e38cfaaa530ca406f9524aa4f0124069552587b20bac08555238f1a0864a91551f8e2a547aa91c6690cce1d9c32986550cae18942e6951d01960314179951f0d6a00aca90c0eb0231547e0cb83490771547608b80e908764fbaa8dc2bf111554663e487bb02f9545e39588c18f9a2302a8ac4971aa9544e08b80ef1ab612246aa55118432543e0778118aa17062c38483a2a97b498c9e3866905ba194c16591f0a8bf542ca2f94bd1aca314ca878c03078232cc3c0821306565362a87d50b297a3594a86c2070aa65322a85d4bd1aca542624a8d54a8bf517ca5e8d652a0f084c6b495058ef2540e2a895018b3253fe43e8827282552b60b081fca8bf52b4a5e8d651ad2517c62954fd85a20beaa7dc32b064a0cbc6598cfb160e532e0769438a8bf12642a8848b160e356c077945f2872532aa56d4bd1aca35a460183cb078e1554a5e8d6518a652b4a2f54f980be09baa45c7790aa2191ca458598a9cb07641d154bda9e253943c694bd18a553de3d6882307a553d61f69242a9e7180413754f18f1a53be6aa84892736356aa76c1950a6953ae03e810ca9d3182c20554e78e0a147aa72c3952459538e3e0886ca9c315bca6fc2170b4153762a88592a9b3536441288790b351fc61038553299d0bae3d7882485d3084c3c083d9103e1fc417482eb08ce117ca6754db9aaa084c3c083d9104a21e424a859aa9b31e041ec54d7808e0922a6ad3fd0351534e0c481a8a9a303b4a5454cf8f020f64a66d3e10b31532e1958cb2a9931e04a63c59910fa209c1eb54c58bca18a2a61c457210553060d493fd0b3152fe3e581a8a97b4f1c1928cfaa977011ca0354b98f8e1ee2a5bc7bf104952d621483f3266152ce9f3808ea96321f4413936aa95f211c3d354ad865e0c945838cfb295703b415f94a98cb2222aa53c66111155296327830ea94717fc31454a185ea508242cc859105d522e3959449910e21ca9c6d38d0219453e140914ea86f21e4a3e542d90621f42a12c04d280f179c12453f7a45e489c9f8c46520fd4f9e02d805d03f94f9600687d0a7af079c44153d38cae12129e8c01901154f362ef948aa77703840864243808e090a9dcc555293d4ed626590e2a75b196418c538582761a1c1a848c9801e006c0ae48c7910e1cb23a3c0490e8d231602493b491870f3ca03431b84520c6a45dc3cf2891197e1e8865e917300cc9e645978efa165a45ac5d9277122ce9f393e4915b114ca1648a5806a50da450c70d27ad227610f94248fff18cc3ff489b8b064fc241bc3e1106d226601e93ac90f7087c9e8486f87d24fda435c03f27a510c62eb93ba846b087c11a42b984460ae215dc22305750f8e1f184309053083c9c245998b0216621fbc3e107ed0ff61f083fc84c30884130425d8442097212fc22104bd096e110825a8477087c11d4237843e08da11ec21f04790d061128340867f089419f44a987ca12a21fcc3e107f10fee1f083fa87ff0f841ff44a587ca1292256c3e50959129e1f284a68a3f160c28f44758b0e11d23e7c8290f9d209e4148826902320a440847c190521f020f3c87b03cd1f2e43d87ca909f21ec427481b90f621aa3d7c87b0f5d1efe43d87be8fc3206c3f047a390361e8a403c81b100d0036437800c90b721bc42d484d913a213241ec89d10791fce44e87f2901322b44044861915a218241dc8ad1075221e45d88b890cf22ec43348439176210a40ac8bb10291fc645d87f0910323144404799918a1e62432c8c510c9217e462885e908f23144234813918a204a405c8c51015063644d818c910b226c45047fd914a1ff2328c8b50ca1214e45a88528fab22cc3ea478f91661e3a42ac8b310a91d664638758910723243ac488191861d62328c8990ca116b644185ac90ff22042d647d590fe16b23e9c8870b591f4644285ac83cf1f4c0f347cf8faa079a3e1c7d103cd1e663e781e6831b1f0c0c6400d8f3200323cac79500191e3e3c7800c8a43160c290451d8b061472279c58509e513c62c284f089eb161427a44738b0e11ca23bc58708ed12ae1f284aaa93f16042cb45938b02164a2cac5810b29520e2c59482a8fb084ca3e5475851e51d2a37c3cd28dd057e2c5815ea8af1d9ca2b545584525152a2ec22b28b9513e1e6944ea813182ca04424b844e092aa10c22728414f7e3c093dea85318cca14540387d2500a9f6c3e927d905661138158a7f70fa49fd53cf87c24f3a9f5c58b27d54e661e89398a70f15a49c3431987a20c62124c2270491090e1138242890f163c24342c984560b22166c22b05990b2e11582ca8a5f162c297443f87d210fa21cc3e9087110de1f48436a3eb08b48fa44818b1e120223fc58f08fd12162c7848487030f3c1c04385879e0e121c3c3cf070d12ee1f584ba87730f341dc43b3879a0eca1d8c3cd076109c6114827084db08a41364273845209ca167c22b059d0d2e116834a869f08b41a744c387d6130a25ec3eb097909ae114826a88170f9c20545038b1a140a1c1c3cf07050d4e1168352869b08b41a64351845a0d42168c22b05a110261f38408880b0f9c202440787ce)) (q (ReplayFast.packedGroup 6 0xf3c1e8805f04d557363838880aa7b54f49b855cb8b76102425c55c9845608a418c44b98972140aae3c7890c4e1992340c6850d011cae383872aab8b43e4965835b22c5359601594811ac908d601e8234ab871e34ae0c2190b41548e0739522ab7f1d743b58664ab7b1af40b484f4ab77067c38d8532a8931de4a2455b981d203ac015543f877a50faadbc2110936166a1b9c6c302d60dcaadac1690d7a13ca929d171203a0a0c91d5249a4a6104492455b38bc60fba408c59b2b62204443e53dd815208ac9ee54d5a9aa527aad8c1670d7e0dcaad7d5af20fe0b8c83355af85ce0b948a155ada13a0b848b34d778e0e1c146bb55ab82ea140a5b2c53d16c956a61068180ab431af436d535382ce568209cd433115a4c4c2329352826b04e409a81fcab4f12bc2894c158aa2154c29d8c14ab4b15442a98b64ab47004400c8090ab431df4a4cc20d2931567e007801901b156763128666ab37082ca095599879a064c0fe55978ac61682acac193076d564e3ad8668aab301ecaac55918cc203e424248a391461a5aac7d14521020b6c8f5556182d65582a85c2ad2a15555eab9936ca7ff205440f430da7fe0c323f9c2cd015a02a408b47ef877e555a176c2ad05da1fbc3f987f510460c343a683d8ab1b2c845a884971b292c862458499092a2c82a27c193289d562e33e86b08a8706242a19416ab1305ac36181e7101e0dc2ac3c0f504ce0c72ac2c05504c155ae330956aab0701ec0c055818c760b3aabfc1df02f155f60a18201034d55ee382872aaa3354640d64ffb86ae3feaabcc5510aba305aabbc84d10ed55d62a6820d289155ce097834aa893527ca248728aae3038406f8d24aadf130c276556d87d60fa4298556b81f20c72ab0c6c306e155267cd943d1aa954ce00d8154a97352e40d25517aa92212a428c7cf10a1542646185cca9f706640fe54ef8f96069aa67c75b0ebe14d40f987eaa94f061c3839517035135a602480d09acb0b044454d5d84c60c740fc83849ab7093c8cd4d5581f2529a659c06f049a1834153446b996635943c694ef08d533eeab6829e996754242354c53842e356a583d449293d27ee0f9811888d711ac58389fb042a5584a7d8c532ad60334659832119f603b49cc811905224a6a601c213299d27f6097815a93f711ac6b48c0313fa27ecab2878519f6199c33483250ece194c32a8c5328c218946aa85cd0d4235741f692daa9eb067c1da53e387da05148844c039ad22c1c6018d6504321e1c2d0856b1aba53d46aa4c038f02300c2a993e2a7f34fe492152eb8b6217043584d6988d635a49758cb30c8e4bda975cb0708d654cc6b2878d2ad6031497592f6aadb046415480eb0c4209cc2e686cf11854bae23586690ca6195c21d92eb08964b6aab5c46b2ad64bdaa99cc032a6635a2ab5d0a108ca4b6aab4c3d92a0306a46a6c7cb10492c1e583846b1a9a32cc19692369ac354f41f74d4d960e083c6a69561065233ecab495651ad21dec6b09500aac70c0414d8666aaa35544931925f08c2490a6a6c2d3160e083c6019561065233ecab28d692ac602dc6a695699aca559e3c693c69a9b2e9c2aa8d4caacb1e149e3556388d602ec850556188d648da9b5c78126d5557e2f38628aabb0324a00555b855614720c8c06f0301063e0c78191005555660b381809093219c4245557832650fa17fc2d105fd555609884dd02b5554e42384749ac311ac2a8853b1ad235843c293f2aaa31e0429c93e2aa9f0ab48f5554d8d9a1dcaaa5c4292a47193c23a46818d021dcaa8dc64f0619544e3c987d8aa0f1f1c40f9412a9e30afca8d81f3287d52f60c381a8a9171eb441183daa8bf1eb443b85949a9b32cc43987c7040611aca9181a91a9a06140c482bf1ac21c6c1db541581be0ca40854ba78aaa1de42cc451d830e1c1c1d1446ba9e2147410a846b2a26072ca0a950908d753c428e8215174e11aca0acd651ab71e342d0446ba9e2147410a945f1ab632cc2358d69077e1e146a6941519f60c8415694bd05d1505632c80ed0cd6552c08c446b9ab632cc1098781174e53c428e82150e3a522c2a88647078a1c04382925f0b32064c6b0832110e614d467d8843084e505405b846a9ab753c41e09506974f53c428e82150a72072ca0a811719f603a40778ba70416356c6b294cf064232cc1e094e11ad1356e6ad8d550ac615b46b084392a863572a8ac3ed261d53863bd820b296352c42cd451d960e545428e54db8ef654aa28ecb0729e2536c3c68217041e1684a7085390ac607242b6941f1ad235846ae877b0e0a1474659832d0c8e54ae1ec872b2a4b221c40f451d8e0a1dec10794f1077635340c5952b21ca0f6493284cf104a206c28e5503841e0cb405e9524907b20f443b54dba9e22c1c6b294db065a32cc1e08d690f020844a81554b852a4e62aa4c86109e9551e3c394e0a933166ca4c8180aa8b0fb498f54c78aa6531aaa0c1a90f8e21cc2ca553d8fc220caa78d4f10f0a54f458395411aca08642d086691aaa15ac2b086530cae53bc6ae8d61086e356caa1c3ed08524c3aaa0d4f10f0a53bca868c02aa7b53c43c294ef29e21e14a9e952b865254aaa9fc7090852147aa9ed4f10f0a54f46018205017653dea7b810aaa7b037ca95553b87ae52dc0c05539a7120e12a9bc0e708ed54d638d8536a9e353c46b295091ad2) (ReplayFast.packedGroup 6 0x137c7938f3b1cde17c46fd8def082e0a1c0198dfc89bf08e4b058dd91e92137c41b8e811bee010420785f10ce608941ef8057050e58a4b0e87910faa0fbc1fd84d1099611bc2158f8b1f023d8c2919606906f137c73b8673079a0f3c1e88f4704ea0a1c135826d2b9e20dc00c85b90c620b446ef4dd98472582c6ec8f4f1cfe3bcc02095e11eae3df413a84cb04761f7c41883ef081a3dba6ecc3df2c1637647398ee51ea6087c02095e11eae3d3413a8671099608ec3eb87df0fba20c444288a50d3658d432087d49bb3103c73495e11eae09d46ec8e811f020104265960f9ac208ea6eccf5704ea578420785f107be0f341e783d11e8e39ec33884cb1bb209cc2dc85bb06a6008409782d11c66399401f82230c6250b41f74dd9881e0f7c1e683cf07a2014400c801b00be0d4c6ec85c1114a0b444158e650446586a7abc3cd079e0f44135826d0036585a7a3c041081e17c46fed61f047508e611c8dfd1eae3d1a734d60b079e0f447718ee51cd23bd40208de504d609d4b18887a9e8f582c1e683cf07a23d1cb1096231cd23bd402096110b72379413582752c624dc416982dd2c1d58c613a962b8be2587a6f2d6110b7201041e683d10032017c1688de51d4a0a1cb1582dd26e1584602083cd079e0f44136827304ea006402f8de52c564dc416982dd2c21588e1e683cf07a20d341a585bb003609ca7a3c3cd079e3d1ab10c3cd079e58827abc3cd079e3d5cb10cf431cc63b8a7abd60b079a0f3c2078f479dca398c7ab4dfd879a0f3c7ca8e631de508e611c84df1e751f6605482d089bf3e4422b8f6e847308e426f87d91bde37eeae782911df51f663ec8df79c02573c1488f0e8fb3112c6fb96270fb218c46ef95cf05223a9a3ecc44b1bee20dc33786750fb137de02096352c1637dc7a396332b9e103c13a96208fb30f3c1e887d904ea09ac13695cf003216e46fd843d0a4611846fe47d9ac4e0104b0583cf07a21f646f98ddf1bf6103c16e93710fbe20c41f7846108ca13146fe96231ba51f6602096352c160f3c1e8805f04e616bc2dc963126e21f6c3ec88910f26185c30a8649081e1b6438e8f571e9a136c35556379dfe103c30b4837889601041ef9635044a0f3443f87d310021f8441b827526e20b4c16e9633287a3a9c1488dde906f582c1e783d104d609b4ae78051003216e46f98df70876103c2378836ac6b582c1e783d10bda17c4139805f1be558ce3b483cd0ee20f3c1e882d32c6216e431f827300320b22b18c3cd07a20b4c17182dd05963a8a26fc2392c160f3c1e88e6f1bb239cc7428e81081e573c02f85f104ea09cc2dd86171112137c2258e7489bf0f7c11296271cca18c426f87d484730894b0583cd079e0f4411c8275050e09ac1368e6f1ce63a147408051003216e42dd85ed07be10741688e650c62112c73a843b08de20dc40084df10fd08e6b0582391e4e3d267a9960b08ae3d2211cc2392c5f39bcb16ce811cef115c73b44df8cea39ec1e783d108c2119473e8e0b09be588e29180ab098210f400d85b904e508e62f88417006608e479f961f079a21ec9b8835505a6391478983c305ce071470b561d8be2105c74d42398be2105c1f08239114a3a6eb0e882c847300cc20b8057079a1314b11823908ca58ac43d937106aa0b4c16e8e391d523a6c706562b8be2105cb0f42398066105c02b8ebd2c521e4441b82390fbe1e84041848d1ee508e61e6887b26e208e41aa82d31c5a397474d8f20ac5317c420b83cf1112186436c838f1e1d588e2f883e1044a0f341e783d12c46589c7b1844d1c5a521405482d305a24dc431585b90b821f5c13987910faa006c1fe867509de51347c05627879a0f44b12c63d016a0b42b11c4650896588c05480b51c39588e1e683d105920b4cb10d3712c3f1f64b0ec7930c2d586e2f883e10f221f5441b86330c6211bc21d8f62ac331e3c3eb823aac2f16ec1a95615824619c425456138bc20d5c11d561185923a92b07c2cb1d4957b609083552bd9583642d87dea0ab2c8482a8d7d091a2ca2b05c3cf07a25826305806b04e5581e1e783d1086e10e4b02c5b9003209cab01c08d2c03006406955ff9a9a069a1fbc5f107ed57f629193ecabf70184205480f901e1efc0be55f98cf61aaaafbc777048957861e683cf2bb304ec3438352abaf22443245485879a0f44af74ea1a90a1a6274dc1c507853a260e5873c9cc719f41a64ddb9bb6398caeb87710ec63a2474cc2990cc93a5627581c701293a1e010815a9bb757647438ddb1d120d5cafa8ea09bb73a246ed8e8f879e3a2e37e838e9c6b17943584ddb9d12576474395d704ea0f3c74d85d71d1e010443d87df0fba20c44428e8b083a376c1c786d90dea3a84339869909ae13142658e351d2a0114af04e8b87de1314afa8ea109ae134471a8e99012a072474555f5879e57ce37a838eabe3071c01b55ef81520b22af6c14d275221eaaf5c4170be2015c1fe55e9807a05349d4823aa8a313dca2855e789ee57962ff840aabc719d409484a8abc304c40ad55d9abae09d41e683cf069a4f54ab9867d1d2a38d475084cf06b600f42f0823b0fba2214aec86d9071e3a22aefc23d0d32577644287dcabb70f341e7834d069616cc0098248abb30f341e7834d0cde19f434c8ea0abaf0f3c1c58e88abab1bd41c655d3808e57462f48248ab9f))) (q (q (ReplayFast.packedGroup 6 0x176c7318f9680170ccc00585e30bc25882005c42f1d4e3ad4218800b1b923ad4753842f0862002c70395e11c4637040208f4d047209dc707400b8016049c36c825b079a0f3c1a58f011baa3c940e58ddf1f2d096e02095e1079a0f3c26b835b04b608ec3ef87dd0f66221434c866f06a604749db8dd484b70d6c26b80410472088413b825b05a6371444c425b81ae3b4c0d186711d424eba093c0412bc23794093825b06b608ec3ef87b31c3a068c9d78f069d1f006406a4e1d879a0f3c6ea834a9bcf010cb014dd580260084069425b879a0f3c7a941279c3a08e207fc2790475002e1e683cf1cb20d34af08e531c823c04730867109960ccc37e8e3b0b8237cc71c85b30b7639046e180410472088413b830505aa4dc43eb87db000e4e4c42a87fd0ffe392c9f686290a2e0a7425584a5066237540058127041e03fcac4825a88633ad4753842f1de610c26e4cf011c6110c607e80412bc20f3c7478f4f0862372426b8de71d163df26f3c35b04761f5c42a81231e9a19c42c284a89b933c041e78e8b1f2910c6020822f047209347858dc91e0e379c2668f4d00aa0a3478884110bca3bfc37885ff08613d3e74780412bc20f341e78f4f1b923c1c7a68f539cc63c427a7c0412bc23c047a48dcf1efa3e547a6c35b013e08ea747ce591d1e39027a4c29d079e3d1e37e83929e07106c1464f01879a0f3c7314dc59da6371404f4ef3847209dc13a83cf07163b1275acea7085e578419982391b963ccc722803d1d6a3acc04f823b1dcb09dc765409f8ce2133c09183e5047208843eb87df0fba21543d98885095212ac9d7814d0d321a6c35e81690e0a15240c482010eee1b7c9d288af00aa206c0f3878f013e147a75ac35b2c413ace19996209d4f0f341e795729cff096415b87d49c9f08ec70ec2771d8937ce1e683d10fb1377e2308f8e88630a7c314442f879a0f3cab98ddf2bc20f341e7842f1ca610c42658e631cc110c602083cd079e0f441a5834d004217041688e391be60fbc41987e1086238ea43dc041047209ec43d87df10620fbc6f9c4191c9d10be6ef804107be08e42f9827b2bc2088470e887b0fae1f7c3ee87b3106222146f984d7114a0fbc20c8f6910aa048c33893af029a1f5425484ab0d3608040b4842f0e0a151c44d94e3030137ce1e683cf1be6398c7184df3808208e413d887b0fbe20c46f98e7f079a0f3c1e880a905a217041a64e7fabc23ad42668e6b87de10647594df3808208e413d887b047217cc1e683cf069a19bc33e8df29c3b377c02082390be60f341e783d106b60d2c1a680210cde170433e82d11d8237cc2188edc9be70f7c11c82210fae1f543188f969bbf0ccc1e683cf1bbe55ccb10835b1c89377eaf08f3307ca08e42f9827b04420f341e783d1069655cc1a680211c8a19bc2e0803d05a221ec75687d70faa18c479f4ddb9d5a20de1828eca8f430b8c16e8ea286773834b138e1c84d7048c0a642399bb609ac11c42c981fa034a146c03507de5034041426b879e0f44300827300320144007944304ea0a4c14a828f2c1639ac7628efb1bce3bfc2f1804108220a349b887df0f42020c6ef80fd01a60f3c1e8944305263b1414a8de7051e39ac02082752c163bfc20885e3051a4dc43ef87a11bbe09ac0e38f0908c23c3a146c2d305aa0b24753426b879e0f44a218293052a379cb058eff08220a3c73580410bc63b14300827300a209d4720826b0fbe08ec1aa96231dbd09ae3d08083020e3c0a11ccddb2c160f3c1e88239051a39fc772826b05a63bcc13a828b1df6379c77f962307be37cc2f880571dbe08947a3879107fa13bc19d862b0b7217043ea82730ce619d400d8f111e0e136ca26433bac163bfc6f380570f220ff427782251df600d41ef83cf07a23d34788833b012e00643c78273025216ec78388370242390219dceff0f220fec2378007044a0f341e882d11e9210ec75387d51e02028ca14833b0f1d3d36b058eff1bce015c3c883fd044a3bec01a83df0ce63d3472087d51e9213bc1128de72c163bfc02b8efb006a0f7c1e783d1012e006401082730b761e3c0948f0709ba51327a3c8891e8d3d36339822507be048426b83ef10561e443ea878f012e3d261e683d105a23bfc75383fb0c6611bc21d8f009de708a41e783d1291909ae7728e7f04d60a2c77d826b051609d4146960b079e0f446f98ef31e9a00d47a48eff1bbe015c04180fd01aa006413985af27213d2601a960b051a37cc135828b04ea012c6efceff1d8a384c02b8dde84d70f3c1e8826b001e3d227a6c28d1bcd2b4e569832919253d261e783d128ee09b26f9c40f083a37ca779c7a3111a582c7a68f491de53d36b0583cf07a216bc1368f4984ea0a2c7a3ceff0be258da779c3cf07a209ac00780da9dcb3b9478542c9879a0f3c1e882cb2c0a0b2273fce7f1e76176c7c84ee584520f3c1e8828b291939fe2e885d51e7d0a3614695ce847308e473f85d70baa39ba73fcf3b0bc639fa11cc2391bb539de1948c189ce705a4ad08e69a73e05f26fec4ef0a2137ee29184ba9bef135ca444de5879e0e3a6efc101010537662e086ac906f04c4271944c89bf003c00d815a847308e426f9623106e376473f83571de53766b1696232c160f3c1e8835700823b9477a840f1bca09ac13a963126e20b8c76148379cde0d5c77144dfac16) (ReplayFast.packedGroup 6 0x385c1598ead05ba08f43ef87b3029e053410087dd110a1f5c08d86730d3622d415840a38bba3cfa004d62f001608e46f580a31dc6385c72282b3007a0d540908ead0012095c41b81268573008406a425d8bc219cc11d833d04b3046c3eb42579dca08e2093c1270fae08ec2d285a3067a1f9412e4127a726046c0934009ac5e095c70b82b31d5a002c7718355007a372c11c8221079a0f3c1e883671df609640048f430dea26e4676838d08d60e6c19c82750efe3cfc36d85dd0c62229c11d88810fae17d43ea400984720acc7568221099e13547998f3703960ae416988991e7e3b2c3eb863104ee001c9c987ff05763cac00495fd0a46097c2e084bb0bf213dc79342b9879a0f0a12cc2391c2e0acc6ed42579c2e095c0058ee306aa0f44679425785663ab441b8238814737acb17800b0146381c709825709a6135c7138e310e76225212bc00b1c22095c706812106aa178c02083df04720f341e783d11a8e35246798339049e08ec3eb87e104b1095e09083550572095a1f1c7991039095e11c83cd079e0f446a38d4904ae33ca15cc4d309ae389c7188e1304a71bd4a0f40a384a6028c71f84d309ae3bbc7058ef68147094c3e482b90146134c26884c71cb239842378e528147094c3e482b907c6133426b80a31f1e3e1c7bd846f8bca19ec37886b08147135c266812106aa1f242f1804107be08e4110877103f611bc11d87d71c163e547c28f111e92381402a878f01463d9c29195fd2806170425d84f7090911be11c82771c163b721f1c2391cae382c7118e6107c609dc71d43e38996394c2f18041047208ec31987d70b4e17b42fc88351c9213dc202840b08de006c25e85170a46392c05183e2857308e413d85f3057232fc72b86331c163982319c5e300820f7c11c82210ce60d5c265823b1ca61f5c3ea862b0c6657f47254cbf89a23984afa8e4085730f3c1aa84d309ae0ae40e58f8f2be63c2215cc23904f6178c020823b0fb622443eb9393000e1f841ef83cd05720f0a3e9c2052ad10ae611c85f304420b4c65f8f971dba18c418287d305720ce412e4cbf879a382c1e38f8b0e3a18c432447c9856638e426984d71d72382c76042538566178c020823904a63a9471c83550f9209ec11d87df106239aa3e4c2b31d4a0d543e483d119e632ac1908ea28f930acc752812106aa178c020823905a608f475e87d70fbe1f7408d88550f6622140a7844b08c2115c7588eb9056a380476042b58ce60cf419f869b0d320d9c28e87210dbe22ac40b42b385e65212129c2530472379471f8ef706b60f44761830519e5095671f8ef706b6178c020823904f608ec3ef883107de106477442539bca178c02083df0472088471182b50242094c13d85f32bda08ec3eb87df0fba046c3d98831110a053c1f7820108323ddc339869b0d321f5419f855d0eee18c4a5342539bca0ad471182531bca388c2f1804107be095470e42b1867e0e64a8381a884ab0b5476e42538242178c02083df047208841e683d10ce60cdc44c823b05a635ac1298255049e343415882b327c90cde33981210fae1f7c3ee811b0f66221419e833f10d6053434d869906ce0e64100855d0eee06a436f88ab0f910ad671185e300820f7c71482b505aa38ea15acd6b04720f341e88cbf193a0cdc12bc2b504ad21ee2f1887a9c470d5c1aa8e609bcb37947118e0b0892395a711c0a304720f442258ef506aa04847198d6b19e6095e2f1804107be088412782572c3135ae1e683cf07a235ac68182ad197537966f285e300820f7c7738e4b06aa3d8c16e8e1c9bcb388c72e8ef50bc601041aa8de5047a398e16a8ed89bcb0f7c6f24e338bc601041ef8e2985a63872711c2dd1c4638fc71487d710aa118472b81cb0e7615ec28b85231ca637ce0948df29c53178c0208239079e4dc413a827b1c820e343798e589c470b742f1804107be382c70783551c3b08f46f2cde50fad383e2308eee9c170f340e5873b078d38060e5873b0af6145c2918f6902463ba46f9c675095537ae7898f2108ae3c5a6f2c23904420f341e783d11a8e352467983391cfd377e11c823b04ee3b1a12cc23904420f341e8825904ae1f4c3c7862b012e0b426e9c71d0c91372620c8f729b8b1bd435848958dea1aba449c8271161201e442889288630cfc217c8070fa5096e3cd8832824f09742d4833c8017002c093825b1c16578473d8e6f079a0f3c1e8834b2ae60d3408e80211c6619bc2e0867d05a23a147328e6d08620f1c1e281cb085e39f43918e80886339ec7378e330ed20f343b1871d085e3a241e1442f85a63a04318842f112a1922217c4cd10b612ac28b844b27da39d212dc1272bc208e411083cd079e0f447538f0104b60d2c1a695db004219bc2e082d108623acc7308f851d820f7c26686311e220a5c14c8e05085e3e52218d5db1d4e1dc43b184311d323902218c3cd079e0d2c1a685b30b820f4401082d10cde576c12d81270862385ca138f128863135c6e29427086137161ef82390442384c7068297053218c46e9842f1c5110c626b83df0472088477c8ea9052e0a643188deb1e3e10be45285f32859096e7808f971d4e3cfc72e8e2d09ae3c3c1ef8239079a0f3c1a695db0b8209d414b82991be638047c88ed91d7a015445285f3060a20ac9c9825e824f049c2ef85d91e7d049e1e683cf1d66)) (q (ReplayFast.packedGroup 6 0x3ed610794149ee70b7c7b94f57852a3d5a783c1711e0d39060198e4088df0a0423742578082095a25cc6cd09713ece26e94509f2f085cacb4ba7840e2e9a452c3df11491ffe11187fe9133087c44c4f37808e3cda7cac0ef27a5162e2c593869f2307a40f9811685d71234070820f28260bac0844f8f891e267a7c3c327064625b27c2c921091224927c0c321064a25b218fc8d7063e236a7bec19307713dee00a801728d53dde22b900a9ee7026415dc63105753dbe291843c9ed304b40ae4f67808a056a7abc5e50de251b27a9c5fb0bfa1dca7a4c5671e910dc635f8370854f0a7c2f382a69e9f02a4052888a9e9b1664abb84769e9312bc7934f378536502a793c1950a653c963b587670d1251aa78fc069080d3c7600d816f2b953c6e30184089e2f01940fe4f0784ca0e1277fc21501d607f277bcf171dee3c1c20b8efe9def3c5c77b9023082640a278bcf1b1e0e3c5c77f4f1b9dee407a78bcf07083e4c1277fceff26393c1e20d8f069e233c44207840d26c13c469a1841926753c3e787835506b64a3a787d12706ae43ca785cf0b06ae0d5488b4f0ba1e20d6c9444f09a6164c3439193069e0f107420893369dff107c20a93089def3bdc820840f20613bde20c840d206d3bd614d94ba9de71a041a8458f8b1e03bc0fe4eef841605f2776c92d125e1732774c205041e082c5404ee79dce118422592ec9dcf4b7422792d89dcb18f405a856908793b862d081e903da14d43b387ea9dbf19f43554edd816614a421e4ed381520b3a763c75f0ece1cf2761c58b29f53b0610c81168353062410381a89d730814a5e4eb58efa5682759c67306793aa620794929d4f04841aa94629d4b19f43564ea1807a4eac11d4e9990be229a744c5e905160922742c21f113250443ff4dc58bd23712740c12f02b935a60e28d689cff133c34c4e5d8bae0a1472e9513047539f6143823a9cf700fc1f7882b0236048419e95b128c539d6aee823a9cdb0a44a2a4e6b8082583a732c1c502a9398e05482cc9cc3071401b4e5d8bae0a1430b4e598392025272bc17d1ca752dc1eb4dbb8a7636ea218c1290cea10c2727c30504a9392e010815c9c9319c434c48b980aa22e2721c12f02a90fee23883fa84bf17cc02a828104bd39062eb93be9c7f175c9b84e3b87ca132c452485190a211d271cc84f08e938ce02f80909c6304bc1a842b18bc60ac21fdc0590bf20fea716d4690dbd38a617a8e228f2f1e5c41740e587720f1a071c0e301ca1e3a713c8ab0dbd388e2f4824a978b0e941e24bc1870e0e3a5afcb5f178a2efc2aa8bc0978b14fc2a48bc49c3b039ca8d430d81ce193c1864e1387821d0a708c2130f021c1429e94131c1f54943944e0d860a097a705c35b0475381e03084069c0b1de43964e018d7a05a43bf83db10421eec43088ab030237ae27a84170dbd37963bd87052a55377e1ac93da9bb7154436d9469293d3726114822705412d9603594e88b2f16042a6868f0b2e51a436d4b5f96be2d945b04dc78512185a6e1c05904bd35ae6b5835706b23eca6b5cfb506b63f226a4c397078d351e387852e997f1b442e649b98b7209ba43dc63d087920dea899370906b14543e487e78f121dca3f2c1950a6d1f2628a86c90a1d1e8636c85148c67202c40e83d68beb1a6436c85f4857b18c416f82bc8beb19c40918dfd0951169e1ba827088df17ccac2436786ea0d3a19dc21f10ba21543f0889f1132191c34d409b813618bc9f243398daa56aa158c0410479095e01c80331f4d095612f83310ffa1f9a051c02101b1027e13b9370801358bc00580090146027c12a8ee104ae0d5472142579dc2178c02084c51c86377c09087d70fbe21543d9814f098a136c2728f1b024e3c7212ac46f1dc2131479286730bc601041e78ddf0fba221434c86d9071e3be204fc0a3001258bc005809f04ae11bc2f18041098a0ce476f8f0f0472390412a8f1084af384c12b8e0b06cd095e12b8e0b0561095e19c82571dea11842728eee8673178c0208e4f0471095e0908041098a1f5c3ef88550f66053c26284db09ca3c1c78481278a8e37ca04fd62f0146178c0208009098a002c04f8e111c0e04841aa83391c62049c9d4825686730d542f18041047238b412a823d05ba112c19d409fac5e028c004800b013d0cde3bf83d70567224c36d409f8566178c02083df098a08e4110833908de027c71f8dc31c72397473082dd0c6219cc11e887b0fae1f743ea88850bee17d434d86990e3e1c8444082b5914e1b7a04fc33908de0acc262809f056a3e5c22b8f76856b0acc2f1804104720ad475e85a7047a1f7c19b88311b920fba2d3c2b31cc63af215ac2b30bc6010411c82550f4208f212ac67302420f7c11087d70fbe1f7408d87b3110a21ac34d86410faa17cc19b82b4813f11bc2f18041098a08e41108dc71d4a3bd477b825505ba226404f8eed08c21364777446f9c4638fc1ad8ef68673382c19c836786ce39741aa8ef486cf0ac41aa8e0e8673178c02082570fbe1ecc15881270242383c77a42b19cae118472e4257879a0f3c11e823b05a609d41e286a50719049e26283cd079e053c0d1825681470024262962f00160f341e78ee31c2e391401e835502423bec78982b31d5a028c79f82dd047a1f7c3d9814f0346049c7a18257878e1a941c74127807a002c771812106aa) (q (ReplayFast.packedGroup 6 0x2e7ab16c0bf2c595a1e20b8476ac8f1a44b23568586560c845b4547787e61b0ca3b568389b214dab40c32b064230fab3fc32b064230d2b35c5132cd61452986d59d261a59fa66fd669170521462c385050abe15b466f8ce317da05a4214818904022142b3fc6592cfe188c333567f98560c946525679acf2307ab3ec8ad28653f7614282771fb952663bc9498acf715142a88ce0acef01bca4c5675970a2e1c282855f171210dca5a8b8aacd312245c2532dacea12542448cd0a61b5674b344f119e224cb4209930caceb33242458cc2acd31ddcb3086570cb216c42d786670c1a1794b3495c32cea59e4b368325041601fc64d93a50912327c2829677193959e61928c98aceb307cb389675184659de34783ed264159d6b388c210abe141421b8c27080a52c42149330ace70c9464d8489193159a632b86592cd159c66108489183d32ae348868f195559a6b369669291259be6148325194559a6b34961f864a587ab36cb67064a2dea6edc7770aa20834a2487511bb559ae2578338960f1ddc5835669985253e62458c20a93b53e4a4e4b078aa20834583561f9936122c6515135851209f41419134a0fb435483e8aef0a0a2bb283ec7770d1e587a396c0bf028a1cb2831d07d20c5599e354940ca06308342cb868f0ea240c2b32c32115e5598e1908a86acc3567473b565f8ad253b2b1ec07b2c7959761948ca6acb70ca45bd56598652328ab2bcb3509122caab2acaff09162c12b29cab109162aaab28cad709162b72b27c84f089e548a734ce690db50b2e1d282caac9b1234678564b89321234691472d8c8e15740d588c10e594ff60a193fca937050c0a48bf4873f1df42cd436d9016204c1b68305073d1656a4d8594ac9308240a180bb27f939de32c8ad19cee5924195832515a1592673b8ab706422ae273bc32f065a39daa5cc175070d381629b84d90af92c1e5838e04a76f05ac279518fa31e4edc5ef518f82860514655515b80de0a8a7e8c18729713c3e787918f21ae0d648ad41d983b23f42b23c7270ea21b6ab22cfab218210748535643828605f2656ccad0a0a32aab20ccb10d22339a41cc8391b85545e3bc854d293d51dea8b8476832f065ca3b83b4ac7f059cb0e563d82d24354b1dd3c1030158e62aa93e0ac6f3c4499050d582d24352820d04105120a147e6518b83e20e1a820d18b05064102b1ac167028652e286ac3f30d7a13d2408c20d10213c2e78590d4a9730804a5c817cac67158429a56318546098c1c782a8ac5b050c0d55629891e507ab11c41b25c14ce699c9042ac430ebc0fe561f8aae1cb266dc55119b558763c094989ca7082c0a18e530305586e09b81fc918f231c40f56198d7e059c9d15617a73e0602b08c845212f4dec84e90930896425aad3d5a70a29583e802901108ca112c7d193fb2011582e7d3902b08a64082b03c41125755816953960388964afa1ffc5f907fd1ffe18287feabeb06049cf86daabdb05d41c255e189ce3962aeec01b0119575e34786e0911f575c3ed4003911e225c00387e100064dc299cd31f08224ce26e1c5f91b85400620892b49ad7219c40f41d9845e35ac7e18355200106ae0d581d90359576e01e9370ab9f14e43a141db8dc222bc3df81838306076c0bf55cb83be069a9fec555174e4ff40d655ab8d22050c8825597881203d418b55939f9e01ac3308f1aab1313bc28955858a2a144c26c8502a2730b6489c553b832e1ad28c0c1cb079544fe3bf9158a0c7418c89f5159841654ea86ad18121aa0d648ac55778156035298ed31d22f211648375575a31a0b948365569852e090a7e7c06b04dd3f167e2827f1f9d4e8635f93a1204544fe89f82d720dd1f8e2f9825f0fc6185a831c2e505b2418a7e8cd6b1fa118ce3bf820b0c6544f68c682d9227945f67e6917d22e950363b3875f2819556603484ff0815552e10686bf02ce1df42cd88752a7f1eec40688ab06e205f41ac86daaa5705243498362aa531ddc34886daa7af1afc0b393d6aa37082c2479414aa33017c02e8386aa271df4a83c20d0b3552ee2459488a79f457ca5d8fca90731fa441c93cea9f720341b954e9843607f2a71c50508094c1e0089306a2fb10448be46338c6656c2a5dc41122c152c661094b1183d20f641e859a9e07041c78154b187e63092a46c77f041e389e1eb8e27104152261059414a8ef04cc0fe4e2d842638b2a31d49b0b3551461f984f4a85b1afc36d542982fa077c0d2541f842650529f0d47d27c24daaa0ac781296150362b5873ca81732ac66d869119b14f960a182012a313f7e1448fde9c5b38b42cd53bf84c60e129dbc14917c94eae2728514a7531bd428a53878d7e1b7a8c2d18522ee113c8b95185889611848c2536180c2511a97ad2df08ae4bd29abd4690b354d0e0768316a6771a44950516da2da11148b7533781da085408c531d88ae117c835530981520352983c01901194c160f481f302254a269979357089a43328b5d16b08ae45ba902c06108110cfe3398121067d445e0908eb2a1e702c416650f1a5ee0b64902474784521d1a218c3e508613596ae48d6485db0c8417650378ece564a461c5c7118509761ab825c8b2f1ddc2cb4dc78ba2371a818c7792ae9408e10495589f0f083ca94431f9f0e0c7a0d4c53f035139f62eb8e7c9d531754754501f81ce552a7e4c18b2a7d) (ReplayFast.packedGroup 6 0x2f845f394ef8efe0ad2656c4c50efe32bc65a8cad1bd632a2657c14319c12b6e32c8caf0cb21dfc56985052d86394cb51816900f62b6a982c6a1281937ae0b486bd04161dfca099159104221844558dea90cf161c7e4870910cd33861008ce107ad32beb738aa097d359842c586570ca6196404a918f195e5b9c5f18aa12b8615845f4843708522f842449118995f59842c58caf2df933560f585a0995f08048c795c30a72158466a877f260a0f5c6578825031253ba66accd50efe0624aff83d6adfb08048c7865915b21dfc1eb8821104a1eec3e5817d03be15640d356f18a6e21141dc56b982ea1442611d6b918452b6664e832915b15976b2e8ae0acc30f2c04a918f0d5e32ac88255cb84161dfc0b38e56a60b082cb6183d703be20943e59416a1e70514105855b2826338641088250f761f2cae548c1834e2304a1d4cc182ce1afc734458b8b162e3432b8b85135f122ca0f458b8b16339432b8cd32a36332a2c5d6610cb2231c3b3875f21e65bc465189ad135e195c3bf820b28d633449828beb0a2a15c43508741077e0f5c6608825103a206c409852119c212d42c545218852062c38493db2dfa1482982c9ad135e51ac3bf930519615bf624f83331e494c1632b8cd10416050c1eb88250f96213c9828451030a062467096fb8aca4faa228c1a7034a11742289522a60b082c1eb88250f96050c66b96c31ca6150c0ef816900de3384a0b81a519ba12dc29c80b7260a057ab7cc48b203d036ea0280db008e0452b3dc6a10e7d59062a993e0a1e71964b78865321e6339c658959b103e221c41088ab2c821dfc3b38515102256843a88cdd28763d24b3d50f38ece1dfc1058ce717d60f5c41287cb1042202465883cb2c82050c1b083332dee43cc66056f78aba51cab7ac6ad26d95bc632b96f0ade70e0c1c0817104dd43ce1d990f307695bc69969488addf07e408c56ed8cae4cb2b75c1f9022d5b763b3876b068a5b741c356618cb25964b30965a9023566c34882b2873f08341cf94691021596eb2d8a84acc3195cb309488add3124ca0f56e58ca61d9c0c99595076a08ac16683452dc95b9e1948bdc82f301bc0bc48118efa2042b72c02528d55a463bb9690adc709cc14f5691840e5a42b70c089022921f643e88272b3510c61128430adbf061ca0b56dd83e20ee2a05c6a10e7932ae655940b19695b6e0248154adb308a41168380adaf18dc73156d58ece1d7c39f56d38402527c43a88730f761f1cae5d5cb02f95a462aa86912d22527a433c8670eb15b46adc81fc9c8300cc9e58e40ac7b0824b1e56cf8eee1a3c36d56cd89224c324d4c17513520ce2b65c017004a0362b64c4b51e4d4e7e9cf8eeead8f3c7435a416b82d6514215ac2b521a95b0e10596c2ad8b22ac279868b2b4126a6343838693370fac1f389a90672266ab61c1431cad5b0611683eb0d0e1732659c34b0d112046408935319664e1a4d9c90f122217324d8c9b113661732ab0c043012113ce361816b0ece1dac430880d09e50ad635e885f05694d0e258851483b705240ed46e1845608a49a141db8d26076a279c4f32ac2127c19986888dbb1b843a586dcad7f1cec35756bd8d7a1b7ab5dc3212d555ae61928c9cad6f2b7c1948ca4ad4732641948ad4acb3596456e513dad4644f2a82c2132a0953763bc94dcad6b0c9464956b38e0e1a3c394561f8b22587ab57c0fb03f959862c89660ad570cb457454c78426531ab4ac6930d2231f2a05c69328152b5e56b848f15a95a4643a88731156221c36d96818ea250eab30c4992ca1231eb3088c72d29598646386592b3a59b2650c4292231231eace8ca10642328446396610cae19642d896792d02570cb338561086e5a441929670ad230c946118c272a863082b40cca1118e1d9c3af96910d525a02b48c8c719421d9c3af85150d465a0639e8539064a4f846144ca1918e598432b86590b623284b3f96912cce199cb5585e707da5a041958c36ad231964b3088c7194259fcb4884952911328632b86590b62326464d96af2b86599c2b08c9d086e3284b58c4892a855abe64d951b1945231e46386592b3a329a905c3ed237e0c149054ca7994e0c841958c40994f329c1928c2c9b0f36646c386931aad21267e48849203d5ab629b81f10a055a960a48bd0ad470b8cb51554b9a86351467e954b1a15165610681670b295a6e0b596a4a8ef039c986c16b28ed231e463930d2d2b1964b4d5681a2ea0b5417096ad2415231eb3096952b864c3432b86590b6216bc33385e50c4618942f383212d0214e446396ab20e3191c69948c78d1e231c1719070ad5b398c8534d338a7214142af8405086e34cc6928d1b2d3e34dca5a8d3c9a67082c3bd94131042207c43088872af6348469990d51a2d231e3bb820b118e504ab55c32b18715aa60b49158ad3b5a7469796a78d2a11aab52c48928ed5a8e90b82d523195a862448da0ad3f34942448d1a986f30dc2448c34ad3b1a443478cf299eb141467a5695a61a1964b4a969bab3a5a12b4cc32109162e6a5d6c48b092a2eb2b4bc00f0032085406c5695a61a1964b47959d2d215a4e2139522ad230c841958c3c9e9b122c7a64b07960e3494a8d8d1aad1f08343bc855129ff53fca4f568d89161254630568b9b2a12246d751419156221cb234b078d222c1a838d07105b2398c8a056898642))))) (q (q (q (ReplayFast.packedGroup 6 0x34ce1908ba093f707a44fd4d07849a0c42609cc130912302a611c8c70fe6226e44d913c97ef195432b8115240a1daca358f1d226656e40f5811697eb0e3c148833902ea5b041c349af8432195432b876b1d823e4408a81f901d248143a0489ba722092cb7047418a060fac3a041ab82d60c840d547418cae1dc43b7876b28d64e2c78e96d08a43139426c8f24896b0d141c742b58ada570a0d5c65715e219640b582b5096a34942908d412b8634ac67085390ac234bc5fd8d3d028a02fc21481ab0f8a219444d87492781148632b89af1a4912d615a865715e2196446387670ebe12d43bf820b1a660f5c5fa8825103a34ac40d881313a6348c4ea8bf928d615c464f86a11a761d0429083bf1a1d2fd6105877f07ae208440e880910262fd46708d2d19f222ac40487bb02d6231c0a48c230d2654ac0be8d070db60b540ef87510746343c1df96e497eb194c32b816b17e62fe45fa82192b861fcc2b0843717ee10a45f781492a56025416a90dc9a6712d44638d330cae1d9c9f094bb0a76271c5f989c91a42327ca354d338cae4f84a5d854b1a3d33862b795c2896b05ac46382010efe0f5c41287cb2c82338469589d313aa12d4a354d2b8ad6570a25ac6530cae1d9ca7f85390a8e34ec25a948328e533863bf820107ae20943e58d332b8614e42b08ce1028a34ac05f94d29a671dfc9e08d2c960f1a2c36e42b58ca6195c578865902d60ad46a28d3317f60854b4f8647160e3504ae1951d03964bda583c6470cae2c1c2354d339a8a082c32986550cae191c05f8d391a82570c6998d1b2d3e55146974d398cae349424590308e5b07acb7542b58ca6195c578865902d60ad43968d2717fa085468e84891a72350cae187f32a3a072c8784d398cae4ff2396c653118e0ad432a865715e219640b587772d1e082ca098821103e22ac443872d1a7241c4ae14d398ece2fe44e989d50c8e51ac64f8d3b0a8a55ea396c6590cce1834b4e86dc856b194c32a865715e219640b593eb2b5a199c306872d1a4e1dfc9e08d1d056a34c42828d388e5b570c838872d0eee14e46578cf28e5b1ddc39655ad840205ac6a19413104a1f2c2ae94ffac5a33e29f5c6590cae4fac9fed4bb1a4d4fae3be82010aaa53fa578c65902d62bc49c0c32d2cc52bc632c93eb15e141f69c0872aa0634ff42354af182d60c840b586572b5a231c3b3961f11be237457b946b15e22bcc1058af72826207c443882110c22bac323907d2d552bc6b1c903127c22a8c576853d193e2bc2b0fc32d02d54fae0b5832d2c3e05ac32c95ad0cae231c57593eb297659929f5c20b0efe237446f946b15c60f5c41287cb27d6551c55153eb828602fcb1681a50a72151c2ac818515e24fac576561f864205aaad6c321065a2bd2428cab3167e2cd44288b2aaa7f2a945808aff10a22bf2a8ac4b71e493416693963d1a7134065728d012c7a3412a7cc5051a2932ce25b8cb2a98305841c348c18e0a15240c488c0a963154ca605473887614baa0bd49d070d4f060a2855919c11cb6347872ca687157c25a95baa3f705146255133a686140a7edc169227d3c4635085149cef0b6489d4cd9ab5e56b264fc5672d91326e106877d184620849b54c2382ce1afca9f4b7d8a7213b22c5c229045a0e1a0b5c58b02d625c6313866690a312249f1417f8ed63c1c9d881751e3605eeb60850282d7162c32c8cd902d6142cb37416b8cb259b466c8e770caa195c329858b0cb21dac0bd96792cde0864284949d0fe6327c202817f10a201fc0b54851983252c48d9830523f505fe10c838503f205c47609561023105ee66c86550cae162c32c8c232cf259bc28486fd0dea327c2028ef700de2df40bd817f02d70c940b48c9b02d632520bfc1691842306c0b5c20b0d8606049e0816a82f7231c73b858b0cb23364b3786fd2cf2195432b8509080a3bdc0378c9f02d2086432987f3293a570c29c89710c965b740bd96b502921a540bf8ca70f72551c3e38851064a51cc64b417bacf23064610820b2ce205ea4d0c9a1133e173266cc6592cda195c32c8cd92911338eacd884ba03e13c6427882488433f6c141913282f70fcc0b4953710961eec41d886102f6108426684f095af126c56b4cd9ac3e53e264fcc25064a327a655c0e7091e4c325c5cf0f03b210547854b81840a0f5a5becf112c6d264e1148227053d25c64b885cd1f0226424b8c993064a25c256dc2110926166a428c32517b9162e32c858b10a2194c32b865515b61314b2d95c30a0a2e0c20296692ce92b6e4288657170a194c2c58659170e596cae18adb16b2158c5c58437170610a4b34951495b7086432987f32b8614e45c78b870ece08143bf8b7d02961a4c1eb8821104a20243e583612dbe505c1998b81030a0ee2428c58b0cb2192c56d8ca50cae334c0738cab2d6e570c665848910a132ae32c8adb0cae334c329858b19b25adcae18cab17da158c67184372d62332aa6fc4892a2932ae66c846b0a72082c65790f30e9233a42b08ce30a8610a43e2886511352b6e2c58adb19561d7c2b694deacbb122480f4cab8b162b6cb2e95c30ade199c3068cab0dba22c441396a3841659863bf83d6acbb19642c58adb2a8e2b4c56c95ffacba32b6105877f2826155c408881f0ea22fa6443943a95b7162c5f4865715b6570c29c856b0a0a199c3068cad17c6) (ReplayFast.packedGroup 6 0x1dc43b7810f27f6292c27d949494971d9c3b596ac8f73195c3b596c728d513ce21281ff035a06ac27995c304321444ace8657010e199c306829b2a3a065c3dc852114161cb417d83a528e1282e08781332a611ee61058a0a89e7195c32984252b8607fc288855f086e2d8a12aca4b1bd6295a0d6c1ab084a567432b81ff0112021c3b584f3035a290c52089af28d63c74a9841ad884a13cc28281ab0cae07fc037825518265a84100814503061ee43e395c30a72567404481ad016e1f0e9fe89ae84ab07fc043889b03fe06ac04386571e3603f413a82d30cce0a7496492b5254e46d402c85f904aa0c148ff88452c0513ce212959d2b86195c288855f09ca2eb45218a411ade346c6058d7f19f636346c9946b0402161c07384f303121f0a5d6c4252b8607fc288855f1a56195c329843700de2d8c2448d731b66059c5d4c77b22b12d8e333829d20e1285e5d68bb309122eea212c1ff084a021c32b8f1b0ca6195450b4a53875602c250bd59d0a2628163b58bf502fd065e18080c50222043c0cb45cb840a389a212c5cb140a195c2128bb316ba1df45d694c6884b06ac0ff85cb084a24cc49a8667010e195c044876b0c4a51ac2898f1d2a622fda212c1ff0b96281432b877d04262eb42cd887510e220ec45588470cce195c037860d053a4e1c21292c9172a2ea42259522940b195c5e18b63177a2ed4247950c8b97285c0ff81ab0b964ff450285b5010e195c78d8a52940b06ac0ff8a170b96199c105877f27fa195c044806f0c1a18946ca93a517ee059c67d8d752a3635c22e5c0870cae3c6c03786670c4a281428985cb06ba52ee0b0913e940b199c3128657018a021c78d808900de2814289963f146252ec51e4a058cae144cb1f913f02ce284ca8d8a04942f07fc50b81aa9b2b01bc8ac4a17942e199c9fe80870cae3c6c3128a538e5a2eaa50bc0870cae3c6c044806f018a199c3128a1714a635bc6ca8d7f02ce122c3c0967694a7195c289963f14a6546c53b563fa7160d7250bca792b5a58fc50b561b80b20952099c7710ede04ccb0d553b8ece1d7c1e087430e7e15c43584e138ece1d7c2b78e12a87303bca1c54718ee21dbcb0280b128e1066e0cd953aaceb1d9c3af873f0e8615ac358566f843255e60778116816302c4b0253aba7561d0a6dec1750a2520f641e84229b7736ec6de52f98f963ae20cbc2f9032e08ac35a527b8f8e207cb3041978ee21d9c3b782f9032e58126ded5791b7936eeabc8dbaa2df45bc93d835725f159b624a941eacc71ac439e563781de1202713c77f1c4d342e1eb882111564e1c36e8d030d1e342ab16c76705e60ed4b02561f80ce226a5e0c2931781581631b82d0a9fb004411f94fcaa13180c20254ff81d605c40365483803a00640078265271201b29f5d2a121ea0d64939513380d63c6a6b6c7670ebe59ea67dc16902ce35b2461cf0711851d06783950883ff06ac08a86570ca64fec06280cb019a02dc3b386670c1a18940ff835f22664facae182190a7204640f994ff053e08a467d874107d6144429b8d2b290553fe0d581150cce18940ff835f22664fac10c811901d607cc306829329fd5476a95951d2b5b29542448a42aa3b082ca8e5545891229346f58a58aa57248c244892694171dfc1eb882111564e1c36f86bd141554763bf83d7104222ac9c386df0d7a2832986c91d125e248c9868926aa03122452954ffab8614e410c86570ca64fec06280cb019a02dc32a87670ed60e3c1c3822d2d821d0429b85111a56534ca41d4ff1262242449c8189290553fea7f895512b62594a778956a9ff53fc2358a7f0ef632baa7fc77f195e27944f88deb1401534e11685cd068e54c29f5c76b175608a41168bc1053d44ce0d581150cce0d7c0ff86250cae194c9fd80c5019609d41138299284e41c45d595c3043204640f987410a2213142728d4ba0064a7c94a92972542015c2ec8f0297570d74289435f83d65bba1aec76b0a0644cc1f5946a83ff06ac08a86670c4a183432b865327f6032c06680b70caa0f9c1f88f1b2ab210140358065003a006c27b81190b9a07fc0f482190a2a53fc14f87670a6e192c3b5838f02aa0e1c199867d068a13b429c835d27d64f843bf83d7104a1f2c1af8bab194330242448c10975732bc75c8d4a86bf2eac5b0818729a50d76a0a835d08d636bc60b8bc31b72050c650435d8efe0d741eb8821104a22ac42786dd06be0d6c88c910908964492a7fc6570ca64fec3128299284e4a6694c929f08964a52a69cbc316c2520e3bf9030a8e705a4b614ddf871e0a2c1c3435da82a0f5c4108825103a2024427881306be0d74608953717f10d7e6ac953719f10d76657835f06ba2eac6ef8bbea7fb08ac11382fa9a9b2e046a681aca7d7304cb20968aa78329442448a3ea1e34f849b5853910423b1c4558b06a1bb1aa47635071ac0a4b220d2c205170235340d25031840a54045c0489b8ee21d9c3b7875f113534e631a843a9a671d9c3af946109ca1d0a3a0c76b0e81029e05380a503f9308e24c848b15850196032840895e318dc166489ba8a609ca3f9c2e3240d06ae0d5865902d65a140b581ab0cb21fccb448d3315e2226c10a86572d32194c611489b82d6195cb4c877d0642531c5ad47f3918e05ac32c8af10356195c32982190fe634e444d832109122e6a69cc3211731)) (q (ReplayFast.packedGroup 6 0x1dac2c581911e0e18943df8275032e17ec497817f1a16195c2048b111782194c32b93fb0ed65b64a358511098a2c84587867d068a50341e38d4b20e12c4632b865327f6125c838492f8f7e162c0c8860d032e18940bf86570ca61dacb6c8c1328d64fec83885112cae2c84587867d281a0d141e3892f17552c3e3b596d90ebe0e0c2908cd4925f19f41a2940d078e24ba585c13b0981294e2b0873c9237404c20892b08f7f162c0c8817f0a25091635f891a832306ac0c88b111c2609142c585fb0c1a065c3b3875f041e0ca43df8b0f05ea1cfc34586dd1162209cb3047bf8cae192c4d7846b177a2fec6928d1b02861414248809521f109160c886250c1a065c12281ab1c26162c2fd860d016e065c3b3875f1dd21efc58782f505e21cfc3a19675285614e458547bf8ece1d7c54d846b162a294c5598167077a573c9f24245835609141e0953b1ada1452122c657162506462c58b11048a1efc0d5819105360bd494d8107200506462c581909517019428141918c1a064454547bf8cae192c5de850506521abc6928d1b1a8a5a7424892ca848b1d7c0d581970cae2c445ca86530b1618343df82f5048a314c9fd941d20e224bc5d5cafd26762cb2497c8af2676122457f48af89122cda122cee9115e091449747bf8ebe06ac0cb865716222e54329858b0bf618343b7876b1a821efc06780c7042e314c2b681cb036a144417c822b0fb258b49c593d50a060194acc47bf9dd21efc4574b9596562a6c2358af5166a2c545aa81670ef6566cb6188251566213c7cb965d16992c5e194964a9623195c2c58197035641545d582f525352c3e7098d3695171834194820f12522e520c8c197065208240c8892919fd06461948657032234042828d08915f24a454547bf84161efc4948b0c8f7f064458b8deb162209162828b0e8323082c3bf8167048a4e1c12688af053e1efc0c84d41803e4ddc685829e9a6f13cc6f396e287ff01641ff4d0b808602320bfc5fb0c4a194c32b817e9757144c2fd86250cae2eac14f930700864814046801f003a58fa5d5c657045244ccb0f8baa97eb1a443498b4094a7294c54d491b8efe38b22c5c58b1236144c2888b218ada314a48dc38f0b16195c3298625053217ec0d587710ede1dac5da891b02ea01949d982f896272c845fa90f11626295c5584bf597ea342c5548ab12c522aaa685c2052c72389c35f8b1297eb2cdc5a9962916592c865a88b21283d162e0cb8bf50b153426107877f0652342a587c77f0416598471388210d7e22ac58795d7162d2fde54d8ab316aa43cc59f4b1f841e59824ecc32913b1246e2fd876b12360f9c5da458b97ee189414c8293032e06ac2888b1f05f2162c7bd892528d600940694bbd865255c46848d1b1a4a5b3469b458ba60a162a497c77f2cc2224c4974b1f81522c7c5de4c1391ee23bc48188eb29de2342605c1e90b412fde0cb851317eb195c32986250bf61dac5da84f308112f0e194891497830ca44e24bbd8c4a246a5dac38f02ea0ce4b608bc097671af47134bad8402050ca144ba98efe14e46574ba1a9f2344a5b1c3051d092c7e00b80d29617389cb3086bf104a2c2c97c8aa694af08144944a53962a11ac5598b1f02ce050c7e84a0b86522e7a502c3291a8126be1948ba0925f1b7c9c386bd162124a635f8e26924b005401180d292370e3c3af87710ede1d9c7a9876b045618dc05496050b9a0d14b1681f117811f0e1c7876b2c0a4e241a28dde8f7334641948b288b170f1cb6e838e89e7003cb0044259baa0d421bdc7670ebe502a1a4c7710ede0bec15482a3071e0dec52981fc868f0064b0241ff96a22d542aa8ab2832f06ac0cb81ff019a02249fe8347069256744d74349819a4ff404386571e365674396835c868f144c12ac2b50a2106b69e0848b092a28ca0cbc1ff010e195c78d86530caa06ac21295c32b3a065c12a8a050a22157c27284e7086e0d240d68227045a3e147878916835b567410c95c3010e0d1c0d687c28693249ca958923125e52d44984255832e10940d581ff010e226c12a86570a0a0d241158913124224a47c2920a86931414ae180892b3a086404386571e36194c4d780c527f6295c3dc89272a56248c4989543125509560cb86570c960954492891312423e1448d94771259095632581ff0cae06ac212819704aa570c2888d2b0112567410c80870a4251ac0d68ec12b720d241e3956284ab249c48a952b01ce4c320d6ca0b0a41065e0d5842503fe065c32b86550ca6021c78d959d140a1444ae1806f035a0954279858b0a420d1ca6987c381d23b022c5cfdb146d13ce7ed8a3884ab06b432b86532b8619540438f1b2b3a2814288855f086e34ac3b582551d821cb40748b632a8a13ca12ac6570caa194c0438f1b2b3a281428880c516c655141a3848904a906b632b86550ca6021c78d959d140a1444695806f035a36346cc8169175106b632b86532b8619540438f1b2b3a2814288855f086e1dac0d68ec10e5a03a45b195ad09e7162c1a3c52128d60d1c35a41ad8cae194cae18655010e3c6cace8a050a22157c21b84e509b22d8cad694d32a023c920cbc42509e606b40ff81ab0a0a567410c95c3010e195c78d8653011201bc3b8876f0cce0a6c3e180c5021e295c2bd8bad032e1ee41de8027227e0684a564bad8ed60faca5d850294af) (q (ReplayFast.packedGroup 6 0x19543298767077a07fc4a0946082cb06ac0bf809b27fa195c0cb848f06ba059454088d1150e2a6c5488a89151a34dc7749661030e2a4c412814b08a105961ae848f032e06ac0bf809b27fa195c325820b112621440b28aa311aa2aac55496611a6e039c4108825155a1eec455884f0d2605240c186dd083e5a1a0b2c20b0cae050c16982750ece1d7c325877f2cc25b0c7298caf1042209440e81e302ca01bc29c88091156213c3fa873d0d160d8c36e822f1c82183420f841705f60a8c23b82ab049a0c44575485186ba06ac04d817f27fa195c0cb89d91a6e025442848938416195c2358aa515c62bfc4718afb1a6e061c3bf83d7160220940a284518f96213c228435d832e195c1ae8a99152258a4547435d832e195c1ae8ab11556546c554435d832e195c04d848f128a224c10d8a4b04820d260d5817f01364ff43b3875f0efe5b0c65781610a72144c39e8f1106ba0f9ca35424182fe065c0d582410c4a0becb0280ad260e0d22525c7670ebe2ea43a14945960a2bf4a8d8afe891f065c0d5817f01364ff432b87670ebe0ef40ff94610e860bf429c848f2cea15ac42285c70cfa02540a382c5076a06144a28a8115361dfc9bd9030928b1d7c3b387430ad6195c428953f128a2ab455381492b9525160a1937b20ad123e0d5809b0ebe1d9c1de87430a72065c24793e11531123e0d5809b0ebe1d9c1de87430a7251840bf81ff032e4ff432b86550ca6224c4a2877f195e2ac446a8aab1552051c162848f073e2a9a4a2c8e312833c442e648939ada282ca8d8b2a83ff0904180409b813607fc4d786670c1a0ca45d18b93163e1a443e1c8930db91d0644995288c1f0ca45ad455b86522e6a175c329172d07fe0cb809b15022a747748a9b0eee07fc54494130d22208440f88ab110e54a4ad08751152a50ec282855b15250b1632a865302fe06ac3b5830105fa051c11f8241058a1d020a3c6550ca605fc0d5830105fa08fc12082c50f86173204dc2eb032e292c58786570c960824194877f17fa25044a28bf317de2fc407086912b3601ec2488821104a207c408913f0f7622ac3d7884f110e1ae435d816302ca060c36e810908ea591c0a3860f0135292e5598ab5154a566c41088ab0d22281636e88c18c1a199a2a1c44f08e90bae17588c10a8607fc19490f30eee28143bb94731bd633ba502cba100f6394c67a8cf291830bac2a183290efe33f45c0889b904220943dd87cb1ca604045d6454385d607fc0bf81970a8656743bb82010cae1d9c8799413104a1f2c427889b078e2814460822b045a23b446e88e10772050c0c28450940b238c47994730a0a23da460c2012826208440490f30eee19543298a4b0b9a1a440a1947306c223041998a050a0a1abca8a8b3a940b2ce49a18b42913706ac502889b160708ac11382f6940b005c01485c711c6055435695aa9137195c3bb90f31136161c1009413103a20943e58b2f16061a440a19473140a1414b7b8b1a96071ddc3258b0115f61414ae686bd16052cbe10094131042202487987770ece292c348814328e628141b088c10a0a0ccca7a8b429497195432985cd11562184580850516065b146b8834515f1226e57f8b2f28e614145984543832e0bac10081ff0cae19543298905120e2bdc59b8b090efe5984073814328e62084412881d169220243e587f51136173428286af17ea2d041b08543066654545a7489b82fe06ac325876b0482189444d830105f605d41e382ab074a341c1c342eb9496065c32b892f01760baa525c197125e1dec0ff846b28e62d1c2828bf694172cd41948d24925f24bc5aa4a05812a1abc8824261a70a0ce20ffc657032e1d9c0ff8b3d1416065c32b876703fe2cf4502877f1ae63c3c1048d6f065234d4acd8bf91a46208441290f302861eec4278d2d118234ec2578261020a041cabf81a484c3192c23b847507e2109c525405980b2098259ec1970cae1d9c0ff8b1d89322ef20ffc1ff16a22a643bf8b53160a2ac477496610d2251cc0a190f3104220945a288c1167a20243e58b4b06c212bc19996f7163a067cb7841ff842607fc5408a9d1522504c412887909162e9a0ffc78107ae209443c81ff2912304c6ca96529e1f0ca46a14f0780f6060a716c1692c2e56826d9c4e70a2936563bb93b89a37204caad451da0fa14725d1c3291745343654e8a8715222a5c5468545109134166828d1c99c714e42b687290e0e3432175c3291a360bac69244f195ee2cdc5a7901f09e259825a6cb3515ea2d546718b4c9b27158ca764d7f9dce4bfa69ac3291a86342469a4bfb95e62ccc5a98b052b3632b44128b3d109e407c5fd8b4a9aeb23fc19489d49ae70ca467c4d71ab6a568424f868b1e4935be07080df1a4535b65028b509a9b010c0694d4ba7c633ca6a2c1431a990bae03d82ea9a831f1c40f959a9a6f15acb33837b28d534263488777041e504c44995a09a035a04a94489b871e226a67fc0a905f1335645395289827122c59b4bfb832a159c29a4bbd842250525d5d0f524e60d548ae489b85520a8402f889a972b221c3924b15826600aa589c59116aa5634a8245998aa253320ffc59116aa07fc10987812826209443c958d0b3127664ec890296231dc43b7961f292209ca0bfc17f0ccd2c3e1948bfa925f0ca46a247bf825e5b6a2c5cdd52db506460df821a82ff) (ReplayFast.packedGroup 6 0x132c87d4aa7a072110422b903c953b110422b9186953711048e84a978c0a09ba548d18d0896460a546c0352799292e52584d7099a4b3a525d2b1099e4aa2505ca0b1f6e3ef42658fc29417282c26b84cd2095282e81684cf2049237e13c88de940b19cc34d44e180921384a4b427b940a3fdc13d8fc6940b28148a7912c940b0a1c13c91a493bb49a426784d72489028e00980a284f70a1c13d8fd293b319c434d49bb9ff23f1c16e8fe08fcb1f9492189bb1fd91f963f289bb081a3fba3f2c7e51fe126ee20a841b247d26be8cd8fe904f2450a4a2d26305ba47c24a0c2072a8124be19c8512920f0d7c4fd81190b1e019247dc8fb1fee3fbc2078fec91f7492420b841d247d196e32d93ed2c6d237e02a8033279608ea457c22d162922b601f84d72799226e3438b0a912700f47db48518bba08ea425c5db281d1f96208924e8f87489c91484111fd11d06aba82e321860b84aba4727a2960b9c842460fa0c605aa2ccc44508ae49022add1ed05ba451a2a6d14905ba47ba2a1d1eb24760b748a244f184162eca247c01500460362228c20b12650e869da90e6873f1e04a6c436d86da115422192d886db4bb422092dc86bb084c105820516c10d2628a84b30a250bde05b82f6868f04cc1a943118bf2586a17ec32919dd0bae1e093f285671d04a094183903a204c0c1836c84830acc5c041ff8efa4d5c75a40b18ee21dbc31b82d1016202b40fe419786e2060e0ef83a082ff159439e41658422060a0a3c68f0a9a512204dc17f0356026c0ff831102ca195c2ad80e1135e384c5d187771786192c107814728260bac4108825103e123438388ab109e221cb238475089e50ea09cd433027222b42338463262905fe0ff83290cae05fc0cb8241002e007c4e48bc1011a123403d93e884830d1c0b281ab013605fc9fe81ff0652384c10b86570caa194c325814729fa09042e682fd086e0d243bf820906ba0384246839f0d22566c6568825103e213c443847519c659f21cfccf719da15141eb8d6b1f910d766788d771a42566c2a28be9103d0d2617e876b1a0a33f46938d3f0a0a3c742148d310d5e056c3498149223d0d1e0b281ab013605fc9fe81ff0652384c10b86570caa194c0cb864b13b224bc5059571091a566c0a388250482213c2e6847505fa10a469e41ff832e07fc4678657152223440d5809b02ca384c10b86550ca62a3c0a384891a1a090417e85cc83ff07fc105809b0cae065c3b38349068e0fac1f488ef11be23ac3f294130912212c47d434782ca06ac04d817f27fa085c32b86550ca6051c12085cd05fa10dc59086670a22425c0d5809b02ca085c120817f0cae1954329876b05322ed417d83471e350bf63b382fc869305940d5809b02fe4ff470982170cae195432981970ece241c59688af028e090427885cd05fb158c64f8f27096e14420a3c1ab013605fc9fe86570ece0eecaca81472c2107fe04d81650356384c32b81970ece24bc5058af50416595ca098b4d104a364c427969282cb1d7c0d5809b02fe1d9c3b58165078207fca30874306020bf4a9d85711dca08fc33e944f01625814010815b039a07ac6ef9096858b1a443e1959a82cb195c0cb8165058a2e8c4d78a170eee0ca410796610b322e7a162ca9d15322a6c82a87770aa2084ca66966082cb195c1628b17058a0d241ae8d731e1e1dfc0b286570c961a446b783292b36343c6918825103e1c1c42788872876150c393435d858a12645de82c48693065c1ae42c58136195c0cb82c520aa1d9c325941f16a62bcc5998bfb2b36039c2138e3910490b165898d6c82cb06ac04d817f27fa195c32a8653032e1d9c0c983bb2b2a0ed40ff88452d823a943f28165058a2e8c4d78bc306221a440a3909f258a114c96a42c5953a2a5c54c8a9b15121a4470841658cae0d2458b819706920d740b281ab02fe026c1dd81ff03261d9c1da8ea527fa065c19482c52676051ca448d74858b026c0d583bb02fe4ff4aa589dd058905960d5817f01360eec9fe816486bb35b424c94e1125d0d2632b819720aa065c32b81ab013605fc3b383bb2b2a2114329865503fe064c1da96c10fca0d24a448bfa869356345a64183817652c20b2cd7308a2051c162839f065233aa04dc1ab02fe026c9fe816503060d244d7860f178634dc24782eb030e0ca41ae85591739123e0b28349178606ac0bf809b27fa1954329860f2b3a17344d787670ebe0ef4a3087430cfa14e41da818506bb1dfc05d90308693060c0b281ab02fe026c9fe835d0692123c4288d3704120ca43bf8bf129360f5ca5b8f0690a30ca44a3448f82fe026c0b2818306ba0d24104877f113659821a4c1ab27fa195c2288d370691114619489ba86bb06ac04d865302fe060c0b293fd0cae065c4ec8b0f08d634dc0a180950176418482c84610896417c82d8561086d0d262288095065233bcb268d4a8307059432b81830ab60ca45cf962917310c461948b928307059432b818306522fe45f9962917e1060e0b28311032e086c0c1824106920d72228c32917dd0d766b98657065233c4a8d8cee848305fc0d5824103fd060e0b2832906ba251c0c1435d813605941048311035605fc1de81ff06920d720c1c18303550d760d5875f0ece0ef43a1853928c21a2c6b9877d293e21d44558a04862305940cb8b1d1ad9060e0bf809b27fa)))) (q (q (ReplayFast.packedGroup 6 0x380a69dc6350c7a23042c185811c3e3e4c75f8f411c9a141c2828e131b22125c20d8b4b1c06534414a8d3b1db60c1474f4e4d9e823d1442985830b0236d42ba845909ae38bc0e38e5e9c3f161c2c1857f0b02387c6d5845708be372c70c8d91092e2d2c7ca904b09fa22842bc4e1f8c6a214e2ce86688f6b125c5a544bb89ee13642918f6f0b8212ea209c4131e5117ae26b8e1f1ebe3d6c2708e4c893b195c241444380923992164c47b00c909ae2d88f450b0e16042218e831f1a3d0422f84451c323cb4afe8f351fee217442b87b50fc2214c1648f3d0bce39c4135849c85933d147418f8d1e82117c70c85b1088a3cb4afe8f3501563fdc825885710a6110c2c385810c1a17ac24e804b059109ae07e85b10b9e02acafe8f352096034c06b802d008609ac169937100f237c27c6ce831e723d8622d8f408f7f07143df4e839d063d827b2c4571f193d8622b84551f193a0e22c8e831e8a110c2db85b50b62173c2bf907d1ec2132c42c8ec3005a00d401f885710020fdc22b84411cbe3d546e88e031eca071c83880ab27f600ac0958fdc9ec314e42d8845708823d8283ec4571c5d3a0e7a284431d0541e62658ec2a0e3161c2c2805100c20fe47aa485989962162741ce8309a2132c22b8459088241c2741c5cf08b2115422b84411d0641c442cc3ef10b23b0a838c5b11ec33e347178f652bfa3e0a761c5830b0a19c42524e8380823b0c2f38e829d87115c7c944438b6216bc7618443083610642068dff1ea24814aac806120e2373c22c8455088238ac7c48f6120ae14a49f650719a16116471544439d863cf42098f29083e37c422190639c32117c7a044438b5e57ec90280611b9616dc2da84431a1603bc06182152ab9110e02185af240a0184aac8dcb0b6e16d42d8857f20c63ce46f3811120ae029c015819908864fb479650638b5e4814aac8dcb0b6215fc7ee8de720bf03bc82dc6570fd5415e088858e9fbb010c9f6847b015614a40fe811101a53b0e7618f4108be116c2228e191e723cb47ee904b83963c527eec5b12bfa3cd47fb885d0fc23d042f38e711fba412a428c35b10a1412e44c94871c8d09ae01680491c8e133c1ad826a9fef19c42c18585095a129408e8123098a57c47234fef815600aa7eec2e31d993e66054802a9d87106c20685b70b6a16c42d7845908ae11047178dd11eaa380c7b293fb08f6010c030955927da02ac0158ec3022202327a2cf991e89029605280ab0fd50fde2c3858507ed3f4642c8fce808f0a6c02380909f9f160c2c28123094d3e6622b8f989f8b19d419e409f8bc6027a7e1c21329913e761e786cb0ee521ee1968cba8c1702d443d406b80d6182a7c2c6230c3e17327bdc78d0cae16840f68484918f231c33442b980260ae278ec01500460352788cf9d04e538e671c835b06ae43ba787cabb00f62daa75acba500f22bf2305c60b081139f6a08823c9c8301fc03e8a88875b0eb4ac04e39a1a60d648ab4e138b7216c43144d879b0e36646a886911b0938062f095de9bbf377c5318a7f0d2628026efcd9914c21a444f64d998d1e5a9a078c84501e210ea6cac2f301ad19fe341867f0ee5364e36687730d06140a078c0f1111535dea2385ff00ca01ac9cc4d75853205626b9c60104e119e637e94a28cef19e433b87729ae31ab428586b29adf0a4ca364d6d8de65afa6b5c71107713586197820f092253aa6a5c789278d34fe07394a48d8f193c12794408d8b1b1c36285cc83c70f6c0f188210f76349227ac3f109e934de1078d369a7b07e42424d37a916043269ac6570f1a19aa693c079065e56a4a5b93de9a4b0824ac14d218f061cf2687c0230879343632b8d078f0a19a20e7c1cf1a0b02dc0044cfd99fa11ac34a8d9899fb1a4c3478d5699ef1014a848cf58c0e1dca677c5b10b8233ba675d69519d5246e48d92bc99e32d9418e86612a1133be386966299db5724015948100be0c72675c46b18f61a546484ce3802a00740474cbb841e0f62656d24324be134c8724c9f8b760192559cab3248e49b426b90e89827134c9224bfb811e016c030848497ef491c93384cd21d12fd63bd8e0f2b352fce2b8874497df1d9c3ad866497d3188c30f870a97870e541c047fb9c3a548c42787fa97831884312870a861b0c349ef4bbd8bc6133409195e8976b048c090927e8563135c15842dba0c60b6a270c1c709c12ea6387963293531b544d44ba78c9e54da5d1c6cd1e392e860198e7c97371c4c64f4b998e1e597a5cbc6d52bd912e63058fce82df05bc25c4b93877e513a5b0c6052b252d6e021872c96ab4fbc59acb3508ae117c22290a4969b2d345aa845708be424a5aad09908ca4a9a5a6d2c9255e116484e4b41888a4a9259ec01300360242589c4550886490216dd153162641e416d9088967732ec1278c9c966f18d421b4b35966a111c22c9314966b42ac22090b896172c2c83482dd20f52c2e1738b0a965f005400e8090963f018478d4b1ba2960ac49214b17996e093c64c4b15830252dc1e949dd80be2a5a1d0c9dd074249a2559cab321d613448714ab389aa134c926426d8c0a09b213dcab304f518be317863123f92c4e8a982dd20f12c3e60d8c2916ce4d4c6154b0b85be44ea582d1d927ea410a57fc20b1c012bee115822705f12ace89a8fdd1f890ac615885e300823582555d0f721fe) (ReplayFast.packedGroup 6 0x42c385850d9210d4285848308f21b7c0de447988f2161c2c28d8f1b52125c24e8b488dbf10d43c584831f2e1b2400085870b0a1b7c0f481ed0b3e14d43b387eb176e43cc60646df8d9200042c385850dbe2ec45db8497093a2a5236fc4350f16168400086c909063e5c36f85870b0a301c6068497093a2aba36fc43509063d143c58f9700020514a4385eb1c8d120e36480010dbd11e63c387a0886b1b2400085870b0a11e436f85610abe10d40decd9b093a06f221ac4831e8a1a3c21a44838b0e16146d38d8d0cae125c2418b46886b3d142c385851b1e36a424b8657090610d236fc5830b0a36242c285830b0e368c24b849d168511e636485830b0a11e46c484972b862d0a23cc00108f2533c770447988f21b2636f86c88f4315846058ba88dbf00047a286df0bd711542658459088217aa36fc0010dbd100623f87eb09ee10040f987170a6d1b7e79684451e811b26284850511821b7c36447178e261c5c2e646df8b0e0004282850911821b7c3ab81dd1c4d1b7e6d08497093a2cfa364cd850eae161c0ee874f1af22ebc36f86cd116201bc41383db020e54445914001800215de22a8f6080030004280cf651e7111e62c385851af616142c085871b4a125cae18b3082833d442068f3c815f03bc24240018002161c2c18585015e11e40a08da31b12125c7ca8b4288f3161c2c285811b4a362c24b8f95168905062948523015e00047a285870afe16142af859f0ac2050423c8d9b1af636a41f6868f1b963ca479a8da7082a133c3138df11c8e4f9ca254479800202bc291855f02823d14293859d0ac2195c2bf8585090a07ec07787730dce06f421a84971b1e1a3c6c6443596921a3c5a341bd9b02125c59c414191823d142c28f7f1ea23cf4265840d1b0102be00083e90b0e16142c080af0a46149c0a081bd1b4a11e421a85850b02299c135857f0a261b143f3443591823d143b184352bf614020dec5290a4e148c00088c11e8a15fc2cf859d037a11ec23c84352ab257ec0fe85019b961b2401a8dbe886b15fc2ff86071b9e1dca0dec57f080a33dc2ff8dce828316e42198404815f00042c385830b0a16046d18db708f2214a000c001028202bc9f69062815f050400081bd015e02ce059843c837b05041f4826b1e8a161c2c1857f0b0207ac0f681ef0b3e29bc6d584350a02121427e84010f4236d426b84cb1caa06f42bb47a18b0205042cf85831b22106c4608507177e36e4366c75703ba07943a793a28aef15dc37c85148a031dac23c8502886b05042c385830b02167c6d581ed09ee4f4a057c141000210dc21a84f7015e07ec3b88484815f10d427d80010afe07f40578f6e886b05040008f450b0615fc21a84e727da10dc71284cb08b2360c6e0840d1c3613fc23d81fc886b3d140a08001086911f62c385830b0236ac2828d9c886b4fb421e80af1c4a11642ef857f1c12370401f81fd10b213fc2068e1a828300044608f450afe148c29385290282177c70f84350f4214142cf859d0ac614046e78f7f1c5623047bf8dcf07d209ac2bf88510d9a4e2c0fe847b08fa140c6c98cbe8d9b3d142ef88c1005a011442c858f883637fa280c3e904d63d142bf850110a21b342c7802d008a34ec364c5df1b9a36fc20d88588b1f2144366938b02ae140c09785ff0d9114067a285df07d209ac2bf84571a7a379c26b803f07de125c6e886570ee61404366858f11e134f641588551a7a41e472a4d3d9056215426b8ec31f051e860a087a109ce34f46f3c4571cbd34f672681411e8a09ac70f87a109ce141c72585670bbe14a401f885908ae1164206841b1a7a3e5470d8de71be934f62ff86291a7a002414d8dbe9a7b13fc27e857f1a7a380c82b8e2e9c9b3d143d08e4b0ace139c70f88c1000205042ef857f1b9e38ae72d803f10b21164206841b1c563d446ff84ff1fb9392e0a085231c9534f632b8e4d1a791e867a281410a461e842658e4b88ae3e0a712c4591c491e860a084570a463e0c0a08f4508b2115c71787a10afa072c79147a19d86215444f86710bbe1c743d086969c3f00040a093fb08ae116471746c98d1217320a0c5270a4600041f488c104d63d142bf8141098a3cf46e58f35099e391c364859d0ac620d421d86570ee61b34428c015004e055a41ac0111c951b260a084c50a4e00043648dcb0afe195c41a414180020504364d3fb20c5050613583e900022304293852902821b2479e85811c3e28f43668dcb0ace141c2bf865710a234f407e8e4d89fe11eca7446cd8bfa1b342e64e1f892e21467a285230a4e05043648f351d8621743f084e71c8e372c4608f3d0ace141c00083e904d615fc32b8e1f0eba3d0422f8e191e2a34f42ff84ff1fba18a46f8827500622144a138e709a7b34f4ac24e1f8cae15fc2c08f530ee61b3427e85cd1f2a23f2364c8c10b0e15fc2c08d9f0a2a1b2479e8dcb0dee34ee32b8772828300042ce8f4108be38649cd93fa800316e431c86351a76148c21980011c3e214c7a2845f08ae176446085870b02367c27385070ace159479e8e191e6a391c50b8c111b62384c76181410286191c13a885d1e2a33443f082f5047639c270fc5b90002115c2bf84c510a6372c41a400191823d142c385851f263e0c7a085df09963b0c42b88011c3e2164000803507f2380c9028f549c3f103420d8f5526c2)) (q (ReplayFast.packedGroup 6 0x369e1e383008a571dcc2958da4960f4dac9f088210a7222ac58384ec981f303c8af4da58cfe13026d1c3291869363e6c780611b3f55846cf4da197ba58e46514d9f872a2d326ced5a30875366e2a8854b18f9363e3c48b1f0cd1363619596b4963f195c58f44a39c72128a6c5c0e70c9e3d324b9c8d7065225ca6c4c0a72d5d361655d8329185d343e2f18d0e9b072b341958ade9b030df4b104d7d8eb61a226bdcc29178e58e46164d5b88ae11148b94d3d8b62376269dc6c302d258eca964d238cf6130268dc69d0d461732687c0412a7a0fba67fd16305c64b2267bd56b10893356115806107ce010c7cc4cbf852e574a64bc6cb070d324e192832f15d930462468c7081df03bc074843a981f419c22c9162981b1e143354c0b9e9e0362603c65901352efe67f83009773178c735431d81da0c725dbc16b0cc92a165db8bb9156e01fc5424bb980fa01ec5b34bb7983e2b5403c8b828ed31b54a5c44a38ed245ea1f2c05707ca1e443c784a32bd526e621e860b1371149e31c85270879182e3058d5508712ec60228e329753148c2604b4984c60c723e2c55d297a1f1468d82f88807195c201848484c309849d84b47860a3dca12fc30504bd16362c6954c968b16ec2d98628968721145aa4b3f817e1f4a1cec18707392ce61d383528f9f059c3e74b338ef606242a487d296630c8c06f810a82cb12640b24aaf9dea0bea555c26d288619aa54cc2791fd1292e5258aaa8fcf1f9c86690ad08ae431254ac89b067121661ca838488bb117422d90aa90a704a47e247e78fce1164428c46526c51f9e997845f26411ed63b589dd07091e861928d5a8aff115c2bf4769845e38e4942835522211d5e22c846523191d3e1e8878d0cb21dca353c69106c1002e365838280131dfc0b4939f2d79000e3a787a11c2e000c17a8f1280073b2c11c8769001637bc13e87a11c2e3cfc3ab8ead0c621a9c3a782d3079a39bc00482f90bba000c0e28dd3078d1da63b887630cc9002e3b48ecb0eae1a9c1e683d11df60a7461987570f42002c7718ecb0d4e0f3c1e88c31066a30ba3b4cecb047209dc13f87688f433cfc22f8f2e8ed339bc77a8f3a8eaf3cfc1e883cd2c4a3cac2228f2e8e9f3cfc1e68757287a52143a78f2a8eaf3cfc76583cd079e0f4475686a705b2325c64a8757192655cc19a8ee28eaf3c4c1e783d1192a0f3464b8e450eae3b8c19a8c928eaf1da41e68763079e0f44aec8f011e663d0c1e283c3099e1cf42b88c9c8e9f114c70b46a784720c14756459d8f1219a22bfc8b308b21154864452f8de25312280c20b041e2a62111c64f28ed026611180990f1d12de2f08e7513b111f63bd94131042450440f441f8246133c33884aa832f0cd435f870719aa202c409819683cb01244fe41dd8d4e1a7c2e641d3842a03340e9419da8d619aa0a0c20729a900062c2874f03ca07742c185870eae0004345859d083e05046d1847d0a122ee46d6819d0afe303a0cec587028216742c1841f0b0a368c2848505033a000220cc5ff08090676aa386ae8283140420f859d0002161c2c2819d0a121bc46bd81411c0e10620cec41f0ac2157c25b4199833a066221ac0431fdd107e20f87a10b0a16042c3859d1b4a0004345875703ba07943a78d7d09ee10d42728507177636bc297841900de57d2297c5870b0616046d595bb00d635f45288a4f26c217fc38b85330a5e27ec6bb8b331a46589403d8de11bba0c146f14435800210d424ec6f10a2910d62ce841f0b02161c6be8419240a16ec6cf85851b4a13f43d085831b56000424e86ab0e1e10d224ec59d0b02161c6be80010dea127220fc5810b3a161c6be80010d161d5c0ee81e50e9e2eec3da8daf083e57d23dac5810b3a161c6be80010de205023d0c0010bca16bc2ce85870b0235f40a0920508311e2e3c487850d551d9e39495252cc116762ce85008dbf1e2c3c386ae8b3b0004272859c8d9b11fc13587ea8b3b4e6c00086ef0b3a145223cc47909091b2611a803d0242508a2f5c4c50a21163e7c184cd1e8115de2ff95fa883f106c20a8f28883310642c78f3c8833106420f8df08a0315dc280457f828a39a225bc6af0001104e2f286aa8283050420c8412893b3c3420c8efc83330664015426b83e611ec29b41bd9a1e1732000c001037a161c2c1858104d636ac6c8849d0fd603bc3da449d8b0209ac0de85830b0e195c6d5448388fe12043b5847983f2140a135c47904d5100632b847e84d73d142c08587037a10041358db10d2a161c2c08d58888f067ca9a426b837a10040008f4517321c3c1358537033216042c38c11098a2eec2f581451e5a391c223815700923862135c5870b0206f413584010e1e16146d284f9096e10d62c3858114a2293c2bf8d7d07da1e14a358dcb0ee510060de80010b0e16142c08483093a10046d28d9f1b6212bc2b28d46880310d424e81bd000209ac200449d837a000446085870b0616142c08db71b5636d42838d91177e36e424e905a890706f47a285830b0210d42418db50a0e36e43488d5e893b16042c185871b5603bc5a5807b0d99120e0de84351e8a161c2c084791b3e141c6d786911ab111e61358001037a10d4200c5810cae1fac23f80ef07ce100451e849711f910d62c28581037a00042c38da51b1610d43f580ef092e2d1221ac5850b02161c32b8da4837b) (q (ReplayFast.packedGroup 6 0x1dfc44146b982fa058c1f383eb0d71074e85381d321791d9e28c817d02c60fa452e954712be15645aa80b70d77081493d8eb8894312849db46b98d7a1afc49545ad891621222c9c3e707d61af435f8df48adb1ac4a30417d82fa14660b185148483449c265910882fb058c530817d04810d8626b90b5038e446a120c40114aa058c53085c7005216d400b83e707d20fac1208a731b9e158c35594452b5a4c642678157221109062008a5507d210a4ad6930e83a7132c862417d87da290a0b1c17d02c6100452a416382fa074c48181632dd229e20b1c17d03a6240c49c81630ada29cc00f801707ce0fa42b5850514d6290c046807b07e6146481741d382fa090453c81d3283d0906695816283a705f41f383e92c6e122c52a417d82c60f9c1b083e907d6120c3c2833903a605f43be82410ada06b4333860d0b26544c43a88711156211c9c38a11140e407c9e389bc8b271df4498891d0a76164c43a88ab270d0dc6106946286c3144c0e9c24102c615b42e3801f0b6a170c2de801707d215ac2828a6514723bb4695840111ee0234526807b085240ec8108461207905f6120816307ce0fac5348339142a24d41b8820b07d2417c52881670ada29c42c1817d101656c4126947913aa039c3cc81890316258c516857103a505f66e087b702fa0d840a189f886e324d41f383eb067228540b3856d14e223fc10483710f6e408c51f437191fe378c2c1880b0f3216b41b8818b06662e4c5164643893223aa1b1cc070cc907fe10981fe848309041b189188b5b258c47f81891bc61e622b6c5651a8d0d8e120958902c61e1c2b589e506c657044714363ac7a10044f44241ab120904aa3816284830d8c2b68029002e0fac0aa890909da1a2c35e877f048115b627781630ad6144a1b1c1690d7a058c3bf947306c3082c3bf83eb07ae395c4108825027e22ac43c86db0d1613b429c85710ad651f44b1416382c6280453f893b12a6171c2da86ad07d61dfc1b1820b12d20f5c72b8825027e21e427685390ada51f453e4341a3d2450c16e922e82c7058c32185c70b6a170c2de836112720d043bb9529114e1ae449a85051dda161435d88812b9a16b235dc64f0802249a35cc3412a52229c3bb83e707d21604b4889091c3224c438288810c96193c6f843618d72190c2e385b50d5a566c41087bb0ece0d844b246b98c86171c2da86ad0ef60d8a2d6c705123d058e32185c70b6a1ab40b189390ef616b21b0ce1906c229cc53c853d27c1058e32181630b8e16d435683e90eee1a4435d86610d721af468495a1102223444588827170224240668b548d73171c2da85c30b7a1d9c77685050d7224d23b3c6910eee0fac408836304161d446db87671c3214e4276813f0a8a330235dc777122a204435e86bf13791ae60d6941e82c7058c321c46b1232082ca09882510f2190c4fc850513ca37ac4f84643a8fa14f4b1c89f51c32252a0b1c9110ef616d400b93910b8e1ab40b189390b5b566c41088250f7621e41b1896506c2386453c8a730a7a51f21b1c029002e0fac0d18caf02aa2df21b0c4c507d637842768505027e29ac0b48eee82c71dec0b183412a5222c44138b8126d621ec70489348683171c2da85c30b7a0f9c1f586bd0d7e3bb419c891c82c71a443bd83dd07d6566c10588111042207423e87510d721aec35f87bb1012204c321884b17ea14e4276813f1dde0d8c1b081df02c6087c16e85ad0746200c1a049118ef6171c2da85c30b7a265c48889b11336204270cc567032937061f383eb0d7a1afc6e04e178f4e042228cc3e707d640d428c90329c13242415a88d09bc7038406f8de2923f0fa41f5891e9c0f1e343344e03ad962d524e7c3e707d6281c19c8a4c93371af435f899a92a70f9c1f5816902ce254a4dec3e707d626f419c89ce9b6f0f9c1f586bd0d7e36da660c3e707d639cc6608df594ca0ce45084b95972a21ca6f8c47f124d37be220922a9bcf0fcc5d34de394a219844ea4de194c215b44b24d419a8255f23e9c32d01721f4a6ecc1f70ee50e0636583809ba7064c1d84dd18b0a160c2564a6d93120fcc4c24a1b8bc64dc202cc5f900b1254e50d833914d9212629d884883a700942e187ef077e064c0e982cc88030f9c1f48400929f254c4b48197129d373e2b08d469b9b034416d491f9262111c48f4dcb87d20fac50e84471475370650a833914d136fe50a819713f136e622593469b6f253c19c895a9a8f0fa41f58d468ac7158c0ca46618cc20f9c1f480f9090d07460f881eb03a1296e52d8029003e005cae18c5311aa2554046890902ae01ec6db8db9204e13347df4db98992131c7db4db787d63ef482384d3204906560ca956c9aff0fa45aa4d278aae150453a4a5b92b2002c0ca8a5d07d2314c52f853b1afd27b61f383e90901002e00589ec9257282419c8a5a801700a400b800b14be085c0ad81d08017002c531956d14ba0fa429e8d7e8017171c2da800b0d621d12005d56d14ba171c0148017001628241a78b9314460cd40ad81d1042e297c9b593ff27b5002e2e3802900160d443888db680170f9c1f5833914b600a400b892b02b607440f58d2700160e244c34db78f061d0a693c169042a085c4798d2714bd36d62d785bb0c3e0672304c6cb07021824b794daf865e2b526d6c32f154136ae03095609b53440c8b8835b2605) (ReplayFast.packedGroup 6 0x1b642f886130512222469f87910ff253ec1fe43dd80161b641ee83e907d6474c8ef91e5239210ac21685f10baa184c44483e50fa91436037800b0dfa0f9c77b448380fe2454127891c88e7002c4868a6d131a25e428389870a96133c2ca436186c22434241892283db002c0f68389002e007c0488473001607b41c485b5002e092437e86fb130209eca47947e88e7002c0f683e70712005c00f80910dfa3bda1b0c36111d601e44c0436180fe01ec46c41ed835a002c1f383eb067211cc1b080bf28fe19840f6448380fa23421b0c1f913da0f9c1f5833903db51641f3848303da243446c898114da0d820f6c3e7065e23dc46888ef03da23aa241d45907ce1f0c7f488eb130201e44914473835a11cc00580bf1a9651fa239c017003e02441af447185e60eb20f6c07f03d9114e1f383e9200e4024238900a86c301ec803431da5464acc22592ba83db0fcc80341ad92e2002a0d3d007081e403a0c5c411083a4ae20bec40d2015058e1f383eb256e4aa4208900c804b23ac10780250f02166c0b1887714661eb433088291389058e0708493271a2b6a0a0ca99233502fe3658384804b126c321400b83160fa41f580bf0802002c28b8447144212246e5400b801602fc2e385b502c606b435581410a320094200817d07d20fac2bd81a703da116418e9351090642ea18ec3e907d6132c1b041ed87d24c5c3478a590912291a0d3c1ad02c6002c05f85c70b6a1aac200817d08821114239868f265d0096012801707d250c40d395c318a6110406990a8835b02fc20081ad017e0fa459a831d00160fb40f6818b08a6287218ec31d017e07b43c2818b07d22cd42299567138249043348325180e25f218ec0bf1b9e07b4200818b07d20c742298b3483db07b405f8025002e0fa4a1885192a8e570c06990b7088242a20f6c00b0a72152c2a081ed1a8e29c2241c4cd038e447a0d3c3e907d64c4c9a684cb26a902fe05f800b02c6171c2da84830d62069a241c3e907d64c3c2659344834f0fa49a540bf8016062c0be81630b8e16d41f483eb0a3202fc28b84471b9e1aac517868f034e4c8205fc401001605f40b185c70b6a02fc35584730d1e4d8c225932088e729d42148a58817f062c28c8401017e0c72229c56f02c6171c2da8025002e03643588194863b28a42148a2083db002c0c581630a7215042ac814114b6351c51483bf12bd069e1f68dca832b1c441de946082831c242ab819512d102fe38880bf0f0e058c2e385b50d621cfa05fc3e9077a0efc701400b82c6062c51181a714c61c442e385b500160ef42b6400b82fa1dfc0b183eb07d2062c511844714ba269400589590312151c05f81ed02820c8452f95671399002e0b189a5034e298c1f583e90316288c2238a5d0d7200942e18193077e1fbc5c9800b059a0ccc29c856f0cc2196452f8a4928fa10a443a880d08a60cac196898711e60c74126826306de2822229c3e9246907b60c48547167d069e0be81630316288c0d386b90eee100452483eb07d2111c52e87050b06559c4e6864f1106213c80f84891469069e0b1818b14461c741f583e9088e15cc2e385b502c61c7435583eb07d2062c511844714ba15146ef81ec8317058c1f486bb0ece062c4ac84530ac629742a281a70c8e26942008b55149202dc0668fc9085223cc434848d01c21eb43f6884d08e611a41078109082228d20d3c7670316058c35d895908a6158c52e85450d7205f43bb8707034e377c39288bd11561b6a229c18b02c61aec0be87670eee171c2da81a70d56377c52f855112b207b424183e908a6072c97144838aa21c1c1f484830a1a519c0e592f08a1b1c94a1b88be89071544220844b172a53720f6c3e91035062e0c581ed0ece05f43e68dbe88a74a24a33931708a642b20c5c17d034e1aec3b381ed0a1a158c2e385b502c61aac40185570d1e1ddc38383e707d20fac35e86bf0b2628340c58827288a120c4e748038aae1ddcb5988bd11565b3a286c397129e252a0f6c84910160f9c1f583390ece155c0be868f0eee1c1c35d85c70b6a058c0d386ab0a1a158c4ad85851006220432583e707d211fc4ab81ed288914361f383eb0672058c286484990161d9c0be86bb1b6e158c3e68dc0904f0fa441394e710ca22dc9a584570e49209e225844126c5202e3b3855702fa1a3c2e385b502c6069c35583e91016206e9aa932b08964da2405c3eb0ece05f434785c70b6a058c0d386ab0af635fc0e581c725f9200e3bb88b72d651f363838213028d065629c81951a4d1d9e0d386bb12d21d9c53e856314ea058c531840114b210a41f494df148d1d9e2c885188e1315742ac8a628d7705f438485390ece4de435d4767834e068c6a4470983461c240d38d488e130fa4240cee725de4b8422492fe834f069c6e7851883db0fb44aa41a78ece14643c38163004a005c1f383e92a8e1c242d095c103da034c24081a712b2255c46a8541085212349a341a782c6151c0d388f3149202ec24690be834f151c0d347098e12559c28c47098a721464aa3876707d21c244a3840113923f2443687cd1d7202dc5aa47098a721464aa3876702fa1c246db840112ae193c3bf88668e131c2429c87670802069e102817d0efe062c1eb88250f96206c0d38fc9028a249a384c5390ece1c242c1817d02c61ae42008a491f92206cab289cd0c9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbdc44043e3891e0b5a1eac3b307c60b541ea43e3927e59044d643b3844e08ac17c83e3045a08ac11391f7076644ea28cc7690a250ece0138015132a0d540aa83b288a30d5486d43e38456057419091ea87b30c840ae41798a3205e21d8c3d90aaa0ec21ecc95d0a7a25821d8c54914dd0dae1f183d2832720743fa882501be083ca20836b03cd05e60c98afb136a11440bc85c90b6e265435683d9076105e61138229071226644ca890f02ce0f64acd820b06e60f541d8882106aa1bcc3dd8179054511460c98dc90c4e2bec4ca85c9045a089c2db96f487ab0574113822904560f548a243b182ba08a411583b087b30dcc0ae822d044e08a4115936f06ae0f5689d830522610ece0ae82290456438486d830521b10e06116822907120e021d8d23d237a0c14904437382ba08b4114822b23ee487c18291aa86d3000478c4193844e08ac17c815d06d20c940c985c90b6e17142df89b5133a1dec76483d5104a20741b9820b13650da60c9815d060608b4114822b131e25b44bd877b076225cc46b919d1d9247ac90f80df041e32ec1848399104a20740f395cd02c20da435b838712ed0ec658180b7044e033449e82050f890dce0ae822d045208ac8ce91eb243e093c184830707322664ae681e705ef1adca6042bd87b24f7c22841938326263c3308a1902ba093c19282292339064e0ae8193057a093c57d896c832708b411583b1032619840be815d044e26645078977129a0c9417b8b32857b08a4113839702fa08b411583b30e020ec40c99197235644c417c815d1f0226ac49f8549040a2ccc1b98de500720d5c2f08e7d05791986116822904560ecc1d887652315190e03e89a08c2723a403c89208b8f034416b45c385a6089c011822b002a37322ded50312d905760ae85b5845208ac9d64595830e05922c9c22d04563df22b6c3f31a75150e03e807f119d06f62e485b71ae105760ae89910ada06f42a1815d091e3c740e595c313a63f0c2a1815d091e072c78e95c313a6008c2e285510a76276c4e88d0d08762e620dec00b0a8605744c885c9044e16dc2e285bf045616542478f1d0396314c4e982130916271c82f8d0d037a276c0be86470aa2486c8c889bf05aa164a2cac15d132215b6113822b05b5150e0ae89910a33089c11585430a320b543f94519844e08ac73b917085af089c11585190ada41a416b913a8adb0b54170907a8a33089c115958e82bb2bec28c856d001616d42ca89d32b861e3428c89430b9208b401382270b6e17142df80150ad61cec2b0939b139605744db89d1037a13044e3814b094610a488f84cb223516562ca851912861e042de89db0ae626fc9fe8187016e40c22dec5190e3a15b22dac5190ac515b64ed8943136e0f1c2b6817d13a1165628c89430a72154c4e995c30ac724949fe45198a3214e42b18c5313a5158e28c85390ac6154429d89db13a21e1438787428ac714641e0855113b5146628689bf15f60f044ed89b70ac61c1c3bd8519103e221ca1d872913ae1a544e5850b13a63f0c24d89c28b271c1ca6d4573845a08ac1de946e8adb06242a48d411225158e46e80cd27f91466acd89128a1b08b411583bb1ba5128605b93fc89070334581417d833e05f223bc3f3108e217c23b875528a111ce00a801d0119114e300829528a910b627b8b6488035af474c95bc87fb1b94377877287d7071c1f4c0ab2a4d0f9e16c8e4e87cb365c60485491b210f7632c87b486e71dec70783d486c31e2437e866a863b23a451e8a4509325412187c30f162649642209246861f495c92f8449248507b600587150e323e120d6c98f120a01f4522418186ae38020bec22d04561c6c1dc4075924a2c0a038c1750daa5612014c029202a105c96f40298822103c80d40258bbe0fba00fc4172545002e0d6800a802f1e24a47400b83da01c418e8025001600a44758017003e023c0be4029803e16f41389479064a00a44e2400b804a0c74038801f03da16f4138800b0053007c00b809102f9002e00583e7140623ac7ca947914662714073864f049e0c3c3fc87f5101a20741b993df1472142451f402581fa0c74038801f03da002c00b83e7011e0094501832f1fd21bf447d4025802e007c07e808f063a01c40f68075065e3fa4197800b0dea005c00f80fd011e002c01483eb004a083c51f85090a16248c51c8a3519f606043618a0b0f6e055c42f8563094228ea03ac017003e03f4047831d03da16f4138836100ea002a1b0c017003e03f4047831d07ce0cbc3e1417d80160f9c77b86fd200a05f4803431d80e207b44bc831d11b226041b08491080226121b0c981001624340b382092c3a26342848401131229b469d431d87ce3e544c2800b003e005c4c080911dee1bf422941638c9e32aa03ac5b5002e1bf4124827a80e307b41f383e906c201c403a831d003e16f4138947907ba120c037816307ce3e540058411082a105c53692ad0a121bc4239891a87bb0f9c8d98411236101d600f85bd04e251e44c08a030f422712038c361003e07b42de827100160f9c37a86fd0a1a26044918a0328f201d403889c5049e0f748e5828923410f76a3c89c507ce3e5451981ed1406093c46683dd07fa47142e983e487fb07b4501824f00161b642e3802907d20fac2ef83e523ba473c33884cb08524f346e58335069e46b21f2c24f0016) (ReplayFast.packedGroup 6 0x195c06841938b9216dc68386ac81a3262c38c88fd017a00545fd8a3d0dde01f43798fe8817b02f40c980d0837b3f1c7fd8fe68327123424b8a308307128459940d191da02f424488e8817b05740688183032607fc05e82ed12c2080c19481bc85db0bb40ae83290fe10bb60ae89510ae605f44b383b1070102f60ae81ff01be064c0c180d1017a0bb449f87812a050bb6108815d072e0bb419180b916621eb441193de872f057429f83818652300a05eca4f135a28ac0be80bd14dd0bb64ce817d135507fe0c9818301a2234c47e88e702fa23e429f8fc28327064c0c18562837b057406f88668327060c03a83970785060e0c180d10326554447e419380ea05740c9955114f6293c1df83c1145626b415687fb1c3a109c3fb8b99102a542c5374193832608c40ae822d0452293c509877b0ed232ec5338825109e2e9c1f98a3c832701d40ae9551149e1dec2c3864f1f0e32ec412881d103e1ebc42787f5110e20a4a918e1d0d7201bc4c581bd14560eec2c9817d135a1c0453782df110255ec28d8192837b089c11495cd0d7e29dc31382a2830703440ae832907b201d40ae822d045223f446d832507760f0446b88e7120a2384383818311ca1da41c088f512021a440ff418382ba0cd40c1936a81a306f401185c5002a158c06882ec89470c944b9447381a64ff20fac15d06060c9c4b941c988e60a8a0dec075003a008c2e285bf03ea0f040de843b10d223b4470840911d2128c0e481c50271128e116822709463c2c1f683f311e2141447a486982ba037c107832910cf4ff405b94f683eb1714011843b1e3a2d520e7c1f503de073a359c5e50d6521360348f168e9b02d431e82cc817b0384196820f017a540c214810b0e9a554c3d341478422051a336d67f065a03b456044e389723e6c03544ab8bca138c33d86f30d6107de09184aa83e701240d781e903ee07d40f9866c909309840358b968dff1dac3af86fe8c3b22842e6447781c205a403d84771c2d07561e081d48c37180411485e50dda4e9c33b863b0b99168e30e85a30c35180e3018cf48017002c68d4827801636d20eec00b03b910d600584348e2f002c38b419d801606720ccc00b0331206e0058cec831f002c0c7481180162f02405c00b17d11b1600586c49007002ca9c47f9801622ba0cdc00b03351fce00594828a43002c29047ef80163c923f6c00b1ac91f3600595b88f8b002c9ee465d801619723dac00b2a611d9e005946a8cbf002c32f474780161d1a37cc00b0df11d3e005940083af002c0eb470b80161c2a3a4c00b27111c96005938a8d6b002c35a402b801600aa2e6c00b0b991c66113822904f609d4597457380ea15cc1e08950830319cc0c0470984162c52382c1f51bb11bbe2db85bf0c511b961168229192d1b1e1de94f08d8709dc54c417f8e1e05fa04fc041013d1aee0708d608d730c9c36346ab8efe51ca190c0a906410c362e4830c8d2b010450d440381ee100a347c6591691198609b8b388a03084c28045898b121d3a18fc31f02b9196e7c0815c88e302a4238400180023942321c0011da118160008f308b8f00046fc459b80023dc229ec0011ed9123e0008e9289070004775445180023c121f1c0011cf10f560008e2087a700047ba43b380023d621cfc0011ed50e6e0008f7886e700047a540af8cb602ba1b5c20b1a890c86b1696d6861b1b3c46143078ef6204217bc4992c910ba63028b10854b25148a542318aa2300a0bcc07502ba0f040bc823119c2343415282ad135a268c10993df0f02209443c8f8f0b350a961188ce1045a2e4c5158213073e08b45c98d0d19c20a92118c075078205742e485b70b8a16fc11888db041e0f4c41287af05d2190c41442e980ea0f04aa38499135908c603a83c102ba08b45c9817905ae0ab411888e71e3a089c05e906485af05744f082ad132905e613a801d044e08a4115801502f244dc8ca82bd84f2023c7f04179845a2e4c03a83c102ba338468682bd02f20c344d14179845a2e4c6708d0d02f20af411882e8857b05745158a4f1c3a1fdc3fa8815103a0af41e9874929c905e60ae89f7061a279a03ac15d04560b5c17b81791a1a089c11582f902f201d42e2802308762e640ae82290456268c4d58429240646e4182923485ef0f64aa742d7845a08ac0bc946f05ee2bec4ce8f1d05ad0bde116822b02f251bc03a815d004617146708d0d090628ac21d82a5133a2e641908a270a76300a152ca2b0916287a0aac08d054901d603a822d129208ac0bc946f12a2055417b815d055a2bec49f42f7845a089c11591f708a244ea0aac027002a055203acafb00ea008c00a82f70b8e236a17bc2f700461714247966f05db10ec5aa407581fa008c00a8075060e03441cd82ed06d626640b3890e86d7061c0ae83290406037c07e8023002a034405d8e1506d501d610180fd045a08ac0bc946f02ba008c11480150ed201d406883b307aa0dcc2c28eab144a0ab44d343d587360bb44d38169121d0bb6101815d01be089c11580b916160bb21cdc179045a08aca37839a876705e4116822b28de061c1cdc2d713390dce0ae832901be0daa183c0fd00e90bde57d83b3045a08ac0bc946f02ba08a41ea83e3133a24fc4d68187040e0dcc8ce839b06120c1c29e82f7133114f619a899485ef160411682290f024f7c412881d03ce)) (q (ReplayFast.packedGroup 6 0x369a3e2c32515e51d1e3e2874719851f1656b849119a11e8637983948a9b153492a4773a29a47cc16e926a8edf45848d9827724511c2666c87088ec3140c3a9c75d0ed619a23a3c49319911c662f0803d1c151c26ad7922e8e0b0ca45924701859a384c578859c8df3458c916827723691ba61948c3a854b44f4152447395d20c94560434f88e60d3a21fc639087d14b629687048dcb1c5c29a41ed879a07b419346b9996a2f7cb1c8cb08d1b0c246a5946c8d03100420a93a488ef11dcacf4599a7f2166492d8441249519fe48387e48cef17fcaac40ff86ae03fa335c06700c607f211dc4d7007a178411d8bbd096e1f5c3bb88550802186a309c13b0d0e0d9a19ec4d7007a009441788851056046c09086730c260874afb833c8c9b10741438bb88c3b0bc4711461b8ce202322e9c5d3271d17b68b8861b06aa49f41ba85ec8c3700fc1f7882b023617b41b2837510a649f2309c5e31d4d180e9818da909ae2ee22f6c13f08a64c04148938325d239b42f692e1081e00fc30186132baa36a2309d1711cba48ea301c2911cda16bca6b45c98bbe524a2e1c359222d16fe26b886b28360092250c4a10a6706bc0fe44eb89d657c2158c35b05610ede21d84390c7214ca0cfc19f076e0ed442296c1088d0bb6176884c82c30bb40b045bd85da186a2dbc2ed0c05164e176861c87fb0bb41fe457385da3622295c2ed0a55158e1768da48a870bb46c0453f85da4e5a28fc2ed1b25146e1768ef2814f0bb4053450d85da19fa278c2ed0ced130e1768f1089470bb47ce44a185da3da223bc2ed1dfd11d61768f5288e70bb4340446985da1f1209ac2ed026910c617693e6885f0bb4462442985da22821f9c2ed28a50efe176874687630bb4374439985da1be21cbc2ed274d0dae17693d8825b0bb4096432785da1dca0fec2ed03f90c7e6308c3518d2316c2d68c66863b0bb442684088613017c14a94f285db1dbc3b0866885af17e43ea42338bbe08ca15ec5bb0d610ade13f841d1d362292157c00f2a650ab6378958a84a3139c7b3423386b237da118c27d1e0508762f08357140907d610986bd0565076637e8394803b00746b341c9801e3a3a0dec189085211a4420884710ca11d43a9851e835b082423b41a9841618cc4948167049a18348ad913e832756740c1c7670cd105f62b095c082f300449e84161808652ca092d49d2d2e09ba068c77b0aba02ec1b540bd84161dfcb0c408f86520cbc61e408d82461334254408b8bca1bcc75240238aa215146af401d980215246af4015845608a4113815d011a023c0c983270046265400a89df049e465489682dd234d005611682290ed202340118995011e05740c9832704ea17241168027003a089c114822b002a022c48b80791fce3f1c7f08fd304660b5c15682af04a210c40be84c31fe5008e046802313fe023c0ae8193064e09d4114820f0ef632ec412881d017a2784068836507161e82068c08d004627fc047815d03260c9c06f8275045a0074114801513be1da44f7858501a2049418495cd0d6e0e1c0b081e70116245c1cc80791fcd0496047815d03260c9c13a801d044e08ac00a82bd226d0346114822d13be1da44f785850fea27fc465815d01be17242db821d045646548cc9441056e0e64326879902c20494372846b0d5a46a43398eb30d1a10ba05ec17d0a1a27cc0c1894880470234470808f02ba0c9c011808d02f22522011c1a300460054239808d0346170c4ca408f811a2384047808d017a03440d689ff00ea007401185c50b7e06a43bf878108d627dc32b954707860bb40be843c8353265403a822d045632ec41287cb037a25241e180b902fa35ac4f9818503d206a43e989f70a721e1c2d041bd932a057406f954713ee1264a8141ad811a023c4ff80750782158a047c08f02ba0ca40c9408f811a2384047808d035a125c4f141ad817a023432b95c72486278c23583ed13d61ddc0ae82311f0e27dc05d8b211291064e04688e0811f25d4046c0bd0cae02340d6808f0dde19aa047c1ad011a023c11682290eba06f45e18192837b057418184a2835b0234671808f045a009c1138015035a07240ec81bd02b607d428588fc839307242a186128393235c4bf807b121506b62c8808d19c6023c03a822d044e008c00a81c91e3a034c0e283c103b206b418f854306390c7e0ae830311ae25cc11841c9811a338c047822704560b6c9fe8a85063e06f2046c2270452023431381c88407119c925408d811a0e3c00e801504050236114822d0ed200741138015011a0a8c3068397124229042788a36872f023c1cb8901119e13c447a4397872e01ec49b892d041e2eca1cbc15d065206f2118c49904610e061ad90ec86471da41c74193871a064a0ffc1670e1106f611682270379064e116822702ab48c48a183572439023e05e8657032607fc047815d02aa0c9446b41ff811e0346194815c811f02f432b808f02aa064a047c01d002a0344047871903fe1bcc37740d1817a034446b8323131e1dec0ae8f87016e037c9fe85bc864701d439b939a840702344c94155803a089c11480150dea1bc40aa40d1817a080c06842ed88fe142420542038cae1e340c986f10cd5034605e80d10cae571c0c940d1817a089c11480150cae064c3c4866b0de62fec06889af11ae126c4bf41ff844e08a44d740d1817a) (ReplayFast.packedGroup 6 0xb8c9d88e070a250b8e0c7832b01b2199c30682d305c601ec03f8d83157a082c494432b865a03641958a8288e30b4c0c780d915a10f6607c8cf12b210b963698386831f128cab384a30cce063c14a82d32ad63cdc1ec82d3275a0364420418f831e559c25142e39f960b8c808418f8946199c0c782e505320a4cab583d981b241543a042e589460b4c33386270356144c17286d51ab90b960c78cd90cce189c28984ef031e128c181862104ea036414793992ad6019437f88bd10724aec1729094832313c4453418f87b2199c31384a307a218840c78293273255ac9d68065010611c416981ab01b2121c19387850322415419688b6890f144c36a838e8323036482a88dc831f063c333862709460f6414f88d7010606cc28a851301b2064416981ab1e9e0f4423883131e9207f427f860b090e415467f44a385a6199c31381ab1c0e0364b5d88d1092a128a307c69116a5128e06c88d4875b130c14f418f85a6035c06cc65b0f12199c30794790c021964a6880d901060b4c0c794552b460eb4251418f831e0452307c65b0f12199c311818f01b20b4c08a866901b6568c578860e8cb70b4c0c78667022a3cdc32d8cd891c71734a8f87cc831f063c06c8395031e212e37e86668cb703641ca418f909603b41e880d905a6196c333808311c6085406181b3019251e4300866b031d238e42582d30106238646693c68793187c0f683990791212e06c884b05a6199c46b88db8bce5012425c0d905a6199c0548700825b043c09686b48fd7177c2f1884b23251d3e2f284f10d591b465cf95231775130e30084c287b3199c31283d886d70dac1e243d9a84e020a1e6c4710a7d073e3f5901081b3199c313808311b623840e595c30a2603640e281cf0186032410a83cd010e043c1ec874e879b199c313808311b623840e595c301b207140e781b30186032410a86212a1e0c7428982d306be11dc3b0834907b200aa1b5c3cd064e0dac36848e185a6199c31381ab03de020a46ed33905c645f20f7cd070795036604186670c4a509c46d40a59e6e07bc4fd835f08ee012c4838215288e029406c48db91b6045237fc6ff05ca4abcb03901091b7199c1698f37053a336246cc043260e035246ac8d511a1066e0cd872503f9235e46b920105aa459a46bc2e322712356a44938091a71434a2648d1865a5992467c7250a2523363c283ca919711ec0fe4739982a2fe42ae8d428e671ccc39c48c5a2d245541ac90d0888f15f42bc84d9088d230eac88b428f931e0c251471597b6590464746fb8df64da20dec54703791b4638a85cc8b1b163436885cc8b2f4a0c1aa910e84231f2427684f90a25051e10881470ea2165a45ec32d16522a3c45e8b2b19362c3245ec46b15f218cc54448b79652541459648af8f1a1452453c50d09d922861da84ec9107012c984487b89b6371243bc04b022921d6286813528991ce639c832690db16dc2044869a22a44342088fbe8da71b4c36785cc90cf17041a946398c720c9a09ec34902791bee26b84d526511bae09a84ec885f1bac37d8326859b568c166408381060b4c217885382b2199a1fdc3fb10a6405c206901490a7105420d92d6885f214c0418667053210ba432d3b10a25214e16980832b3a092a40dc8110e851fae957841b25911e76801929508224a5a37fcfa32126104484a466da536400c20d929483df07bc0fd81188c073f8c8ff841b23f102b605680fa8bdb2e5c28940298052214c96b45eba3fa47e422091fe8a4f1bfcae3442fa1220b9494f43b58af215f438b968285c30cac3ce418f84e2063c3a481fc8107020c8b59170858f07040da81fc8107020c21794790cce0b8c16392e10a4e0a5497b8d8f081a4ba2163c083085e199c17182d5240e0b8485182d325c217ac9298601062a03b405492f713f6046410a85ed2a921fac16380d927da012438d8603076a179433e945c8bdb110442292ee8bd7178c18a80ed01520f44021805f0222206c2348135220617b497d442f85c60b5490382e121460b4c21792e11082149e80e841b25ed10be33382e305aa481c17090a301060c0c169842f2ad646ec13b92e1008219649cc8d7725d2370c41c866d0fd213bcae388310bd656ca217c313062a219492983d125ee4b84054844108aa035c97792ff085e18f49f6943d26fa149c77286030ace0ed42de85e51dbd2196021829528b517b626685ed253d180e3019102885f02a421781b900ce11a20bbc17703f919b6195866c90a74b9c20e9016909b135c1ad8bb890474a841ad90f48f3b0cb456046c580be55821fdd2e52032104496d42d98d8a0e62041c08305a645c416c913b0e9a45b2041c82305a60b5417182e10cce21349038f2121465b5c73185b90b6218ec1d88d6f0c5246ec13a829d05c6407416982d5240e1d3482f92f72c460b8c97b901d00aa00cc16a920705c2428c1698e630b721d349778f2101fa020c3ce879107f64ba44839697288d213633382e105c60b5441182d3240e3c8485196d71cc616e42d8863b076218a414e901d2d76588c97b484180864c22417c0a701a920a6097802a90474574171929e8ff71fec4118a8902962a02411c14502922a923fdca931602050c55647f78f061c2c39e443f8e2e10fa3facb7f16f62e0c5c2822317111d1e3a396508fe31d4c1c247278e821c9c93147d39dea))) (q (q (ReplayFast.packedGroup 6 0x55e0ab854b0e01055e9f08700817f1e2413a86670c3e4f1c0ab8115024a199c06d815706be1bf405f415784ea036c33387890cd24f1c36595a3165e277437e838516b6200a08bd32d048d036e13a80db022e1e1404486670c1a055c19288c728da51e46528c9516f6326403f80bc82af045c13a80db0726199c3c28089245a384c9cd932d02fa10dc6f7922681b7045c0448275056a51e4333862301b61bf437c86f103fe570c10c856f1a56090cb39827528f202248cd83c92462489c59d815709ae437a0ffc275056a199c31180db01121bf437c947903fe0c946518495193107fe33381170112343437e932d2459045e1288117011218ccab386670c1a07fc1928ca517ba295c64a41ff84ea18cc10c808904a20e4cab3878d1556090c333922d079201bc1c581fe879309d408a88db135d0e2e9b09227081a48a21a7d59f0229094608b808904ea0ad4a3c82510432142c28482430e82199c311861f0dfa036c20286f90ede10349138325194e2f745bd90f31939094613a82b528f2045c044825104ea0ad442586670dce188c06d86f9022e26bc5978ec50c461e2404492252dda0f2215ac7891a962aaa128c3251b42329a127c45307c9090eabc8f951b56543a08bc215011209d41c58243049e570cab3878d056a3e5ca0e8aab022e09d491291af2542329c6cc8b3a849f090c45e824e848709d4044838b0f1218ccae195671f2e2aac45b92251df2214c0b58d8d04862cf4128834f175522de10a8117839655e408b80e90872425a319c08911ad093e0448b8d19ca32f4319824d049e51e465148a7914e22dc7e148d791ae22f6044941f117a4f8246bcb8d197a339c0b3877b22b201fc66448d59706229c24a8fc291a313c471a48cd8e22518245ec4950aa2333245bc48b1709229e2a88b9090db1dfc3bd8ce890a719b458b91ae9083334cb148ce49073332c2e586bd198d203ead28b8c83ff32dc0ff8b8282af011459e8156886710cc82f45cb9996172c5f0437ba1ba0dea3f7cccb125232da1f9c23907e50dee1bd87668ee7507c6644741999a2e0c5f090f319891c066738b8d19ae43cc5f5454b8a96336a298c1990a611bfe29d855317a91beead385308d27154434946d7879e1d2401581fd026e0e1a059c199016505de21881768447316461e8c8118e2122411146d38aa6152c5e846c5990e151c5eb46938aba2f5a2d6cc451892314461785ad189d130eae284c28cb719644ee460b8ff200ac09a87ee87574214921846324bd0226044866681db134c37d407180e2144a044c0890f120eac07645fd9536471a243caa720550f36041894485bf4cdc09242cda37e112c8e6408981120b4c07688db01060b3416f915085b710c4ab042cd859a0b6ca6880890c020b4c09280ec859b0f3416f82db059a022416980ed11b603f45a280830192469c2f188df00aa09e4635828d098a1a4c71a9270879b0b6ca68808905a603b446d83cd0612121a1e6c0ed05b60b4c04488db090e03b43a9808900861bbc1e695a30a9b1d2442c43cd85b60b4c04480ed11b60f3216fc0ed05a6022446d82db05be115c06442df85b6022416980ed11b60a9216dc0891c260b4c0768e6305b64f1c3c2808901da51e4362933705a6020c1e5923a85b702240768e1305a6398ca3c82db278e1e1436293370106115c1e5923285b74f1c3c2808901da51e4362933705a6020c1e59236859b022416980ed11b60b3416d82a5090e106c06442db859a0b4c04480ed11b60a940648083081a36ac2a640c981060322166c0891c260b4c0768e6328f21b1499b88e101060b3416d841b24650b6e0418fea859b020c91b40ed81120b4c08a8f3705b603b46a595a30e0103b616981151e6e0b7c16d8089059a4f1c0768785022e08541e542cd822a384c16645edaaa231a22adc3950bd9130e628948916d5128e91c8feb05024672064c0c92495121e04189ba85bb020c7518ed905ba399a238c5fd0dad0f361c983408113022404183cc87cb27ec1268239042a4cdc26143cda46e48ec22b9232878b48dc919844124690b7e041914521020b9c91d408992e2199c16f808900960b4c312939086d730541f2408986d60b7c0449037054a020c16983ab0f1a1e142898515079608540e58f492a1e1dcca018b128757020c9cd817b8cd2194c9fd85988193020c2ad40c38c42189436a93b102f60f2c9d880c3019200ac1a183c482f71e14214939b10da05ea1b5c2d306d63cdc333436b8cce0a74044834181060d02196cdb12a46350a16fc11501120b6c1699569010647a491782df20fd0c8e01f90ce85c31d4c1c14089811251e4169819b278e4cdc466419b852a199a044c66701120b4c149819b2dae57bc70383a50646144a0cdc089031f0a7408a40898cce063c384818f05a60224af783a50756521414f82e10eba1e141e5835f042a0e0c2614089811208aca4296d7015257bc088810f1c0e066c28942e1adae19a20c7c62505a61d34125909681b3059c40795b0810711c41e880d9002a199c04182d30cb2063c311861f0f121b9c1cc836a831f0b840c7839485c30b8466c82d3031e214a170c66705c21bf423883d105c20b4c333818f11b6020c32c83cd11ad0cae54f807b17990b8e566807b18d50b860c7839501060364333818f01260b4c46d81ab11ae384c1708ed3074a) (ReplayFast.packedGroup 6 0x9541688431088e0ebc9b6831106da1be2188c31107922f2a05fc3e5001a0bcc0628789273619a469c866726c2510c06680c107f60f741888c37017d0f761ee86f9024a122c68843fb8bd6166418291b5236e115c8d843f5801a0b0ca6843e79b3a2d52058c72d016219a21f2c0c116990f7637c8117081a1dba08bc117244d0f26b1c8c548727568c168438b80aa17cc1f340bf817e3f0a1b8cd39069f301c2cc434d98925a6c62641a99266284c0d48a7686970d2c5d1834c86230c442838223844631a2188cc8f16ea31e48798bd6860f2fe41928bd6824b34640928c68856b1484146c50f0aea2e8c65942558ee2182a127c5910a721bec60a42458b8218ec23883268333066401585790dd5083614e866683bf01d440586f328c106360c68fa908963ec20c6c465089a40f2092c3250b31047e4bf89832a36242a061ce050af101b639284f700d902fe2a8855317fa077c5ed40a390220c9a03bc26328f101ce3c2811e801b00343c28073011219a49cd816b245a4cb4ae18d2b0ade521c66f918f21bd003600694792ace02fc044807704c630b4614855127c101de04480a3001a559c333860d28f2114c03b9475017e4cdc6bd838b2cda0e4a051c00d0f12559c06186270145030e00b800c814b01ac2ff8b97080900360068073011204940398667001a029410c878d273607bc06183cf0f1a08645cb86d52762141419c82290c02527444d86870c4a1c5c3b3832681870224006878d2736337c105818d10da030c333860d04aa20e43408489199d0296006807301120294092d22d02d6381a052c089031a00343c6939b0186199c10c81ef00e60294306820b0fde083409280bc841b122465c41efa88e4d84a9041258836105495140c39996122466940a5970659a43fa92a70a0a0fb45c3400d801a0f3c0c6866700e602fc04480a5245a4a9c28a851302d613145cb8601061204548058125051e458c6878411256a241c10a81ef2535029600683cf0cce01cc044932d1f2a02941af811513f60c1ca878477045212e45b2821507164e6c3ad80c30cd902961848b970aed0036333800d0c020912006c089031a01cc33380bf01fa083499692a7001a48b496491b50a2a176c310816b098a093c08a900b053e015405290010519093e9b092b50356112c8ff874d257d08360448073031a199c306807720be1d34183806f041a48b48da91ff060a0ad2106c20d017a093a183c6671f2a17fc32b8073017e022408a950f014a085414f8d7a849f32f424a8cb6848b0c24127834f04e506ae182831080ef2e340d58076841b332c24a8ce483572e0c24a8b8c831b1e240398089031a19a40b5922c831b1e2405f8089273625c4b3840e78b1a0c9a039c07301ce058e149866681cf01cc05f8089031a30a40b18c2d1a0e195c073418d8432559ca4e86010ccd058e04480bf183e2d9cb1c8bc7042a090ca8d8c2081cf308460f96291851028e04480bf185230b49cd932d2a0901ce03987850cce02843108627053a0e3c1e780e72b860864695817d0ade0454483851101460ce44d484c0823f4eaca3040e78cce028414e80730c4e0e3c312835f01ce01d44088d070ed61d9c1c3867d28c1039e1e786270c4a1884044811f0786058c08a87850c42189cacf8d0d0812039c3f24163879e18344cf85cb10721adc3b483450b25047e3c28089042a343499687730cfe039e0d5866880e7199c05086270c420a74306808901820f3c03995c304320454483918107f62e0c6658ccd058a32a2039c0a10cce189c14e860d28f2022403983e50d720e2cb368ce7058a3392039c089042a543c99683c907ba507c03940c19d16199a050c1d90ccd01de5bf8245171d01ce6518ce719a232c4348820b08fa0c1cacd8751104a593c5fa400d983225ac4b78b67183630b46148c21183e059c3bc8581041a541c073864f02c61544a4c837110e221cc6128d8b00e601dc4238799108610441fa96f92a46061408f8c27084e0284215800d0f1e1e543d280c10346061ca97871b183903060c680c12b9a11b436086450fa10f9646a8b8c87bb210466543c9914e2e32099c13306950e4e67281a9197905060a091431f9609f489742df8f0a1d0a15acca3194a091464a41ff91c608b41dc41df864a55420abc65904d905060a086c305063f5208bd15f04ee46c206dc66b04dd02fe0ff81570f0a02fc06d83cf04ea0d7c0ef876b0caa196408b821902fa34aca4e89070a222a541c3411784ea07fc08a815703be5084044816b0cb219543c2939b024a045a0efcd0702af02fc06d827502ae1dac32a865903be0ad410c835f293a216215ac1df022a02240ab816b0caa09d415a8b6105be1f941c5cccd199258e45f042b583be055c044816b0cce045413a88db0cae045a0efc0bf02ae196413a80db0ed627740ef8043072a22ea0efc15704ea036c05f872d072a0f720abc66704ea02fc70986690eea381c0ff8115056a51e499b8f4f28da302c2f28049011202fc08a80b702ae077c29c880f09da569c216843d06d63e5403f932d2071077e1ae93e1171a33245f583d700fe456441281df297d0ad605f866704ea381c0ff811506be036c1e789fb08ee53cc2ad4251888a40820ffc1ff00be09d405f8d9e83ff1d4c13a8b2f2b4602fc06d81ff008615320ffc75304ea02fc06d872d10b1)) (q (ReplayFast.packedGroup 6 0x1ce006822d003a01cc3c486690cce188c3b3867d068a19bc41386532d82352c81b939b0db201b4044812d019a4fec3ec82f9078e1c74690853902c627ec29b8575098a141c20c86fd27c20494301891b039e4f3c31885e10d2e201c324416380e61e24334822d0cce188c3b3800d00da352c329801d068a04b437e805e825b04541c982fa823f0ebc17c407780ee058c2fe827d090d01de81c8b0504fa0b32039c06d003a003403b8f950cce1d4c039811f097252ac096413382664224a619084826704cc0cdd243031f1194931413388be1164925412d801a01dc0368f95003a199c3a98073023e12e46aa812d001a01dca1c86571a0e199c3e98114823f17fc1c28b9702e2102a061c19f245902ce805828322c502960d5845508b64aba03bc07706da007408f807700be27ec81b866700da08b40528133001a384c9fd8b45019a0bcca6894f300360d44a1f80c300e259ac12a836b16be30546dd87c300fe1dfc05940c38e2a1a4c061825480bf0034062822d01961d241e7805f0fe1058e6ad8445050609dc7ec413785f60e94180411f80ee01b400e800d0e5a04543a98667070a196c1848d072956532c3e940b1801a045433380b1155d017e1168111021e017c09b81fc81670c1c1928cf91ca62e7a03bc06d072901ce1ba837710b101b600e800d0166047c06580c500da01d43a4807300ee199c3a98293070d01de006959d20be01dc333862105320be4a2e83452c4901ce00e80b3071201cc0b182930a31058e00e80b3071201cc08f800d0196031403680750e9256fc1c3826500d6063c3da4073803a02cc006811f01960334721838926e608340368075079e144c28a86670c42189414c82f9108a058c19c819b206e01cc04588a0833707a4483416389ee04eca7f87b480db02cc00e83890a2601b40b1876880db0074006811f01660e2428986d5041a0bd403b83cf045a4dcc151862500da1e1421488112736039c9fd809b81361662036c11f001a0bd4059820d003a0e249b982a30c4a1884306822d0a260bcc06280cb019a02dc03b83c7074e0d141a183a90ece17340c987b50f9a18fc3ba87f3080601b421383f1076e14e49f0835d07ae208441287bb0f96213c0cd832d0da206a46ac8ba719f106a65d682c5182d066e50b8ca1195e354c2448d58823f047c333418f8a260d2419c411f831e02ce00e800d0166032c062811f03361d4c0ccd6d91005047e3338627023d04de09b87b48267003406580c50e921fc208fc6211326007400680b30196031418686250b9a03341e785130a2a4ec45cb86d51c8609942c987b50d5a12cc1a184ed109210cc2bc40b3803a01dc00693fd022a047c31387892b8e209c293865303ba02cc287411f822a007403b851301672e5c1848666803b007400680b30f0a4e6c08f83e5018a0dc468340b3801a02cc09982f507b902ce00e80c101660a7c08f86670a26003409980c50196264c3928515019a18943108753206e066403585032b0a569c258825528061d9c2e6836b0c7e0bcc3ce419981660074060829f001a04cc7ca960929a204b6179836c816700743338133023e1454289800d019a03041ae8295053602cc0d4819927361d8c096419984560f22096c10f022201bc3068f9527360fc427f84f70eea07f40f9812d092a20f2096cb07148102ce00e86670266043c0888087023e1454289800d019a032c06287250d6a0d243b08b1f26c219a482f876303fa04b40598d3d033106ae96492a708c24b1a0cfd22f08ae489a09ed32b268210448274133822a0074333811f0182003414d82fb2c22144c28a800d05360bec18093fd052a51e4312862120be3e54a2e9625016a13fc27e84f7206e3e441d286b50d1213a409e411f92e2007205fd1b724024aec0d5922e803b00341f280cd01820d7400e8667023e559428a80bf168a1bbca21860d0f0a4e6c68386550ece14bc2f390dd028236cc261968d062102fe08f86670dde00341f2801d019603143c2939b26c21d4c81b88cf017d047e333801d0c3e188c08f83d10dc219641fa82d8823f199ca2180c1001a00741f280cb0c46092409981410de2065437380cd0f0a4e6c08f880b0e7a521c68283270ece27ec14685072df6088c18f85ad092a5712099c00d003a199c37881950dce0f9431180cd0f0a4e6c088810f1a0e40dc7638133165e0ad43b3411f823e262a078c3bd05a102fe28985152b0a140c26d93c2803b00341f2819f0cb20fd4a3c93831f2a03c43338d730036180422994d105e60bc4a5580bf019a030481b89fb168a18a41a985e526da144c061952f04aa093c00e442ba2ba48941419002882b112c960419f833e0f76060836da53e4a6c22b9294833f00341f282f5033e199c05f80cd0c1a0db21e4c5c502ba4fec1fd436d86ba1c54188869327c10c4662c89291919095696892ab08ae4b1a0cfc6672886030408bc6f9022e115c8db916704ee48ba05fc789278e00341f280cb0cce188c12480bf0cce510c1f2800d0c46187c060814104aa0be400687892736211406280cd206e19a43299605033e15e4240425587ca003417980bf0f124e6c3339443018a033406090370cd227ec69c80c30a6a0fec39c93e1187902fe3338ef5001a0f940628789273619a469c86530ee2199c08781112886188c06580cd01821bc405f807505f2) (q (ReplayFast.packedGroup 6 0x199a153c1c52a4d092e18280b0847f071ca9340d3a83e2b2a061cb4d0496003400a90370ea60a9c14f823f0a2a144c0618077010e301c055866901a61c943b18f49038206d4ac288cb063d0a9e3a99037001a14542898e1300ee021c26c8edd27da4fec2b386572736086c23c876309fe09ac0fe424b969a0d1c14f82a704950d1e0068e1311b6144c0a08b97068e020c1a08e632ad635dc16d87c30bd90d1e1a38c1f1852126c55b401fa55a007c8024349892e12545654347950a2c3a186c30d068e118c23292d0868f4274230909a8663139c2be432186620c842308414868705440d782ed00550cc695792d108924b0a05ac63d016a10fc073432d8d421aa42e64321a556113c952430da55e4aac2339092860f0c1c5414047808e0c3218fcb4d2806021a0b5c65902d50c4693a915f06ae4ac2186cda315810c1e1948b6885e30ca461f42e78096501a16dcc2318222b2a16cc88f26e1021e04392af16824a9a166c06b059909a6134927681ef121407b94f285ab11d42e642cd972e101478f860707090b0e560849918d10ad6b799442851b0ccc9d84269a5960d5c8b142598dda1b8c1cc84f10d6509560068afc849f208c8ae4243810648920f6c8b30afe1174994845f2151070e98e81ec836f070c0db81fc846306fc0d981fc84472d0c17d418585f60614180421981060a146874215835a10da101d0e3098e439a0ffd14321be0d6c91841f3835a10f20f7c1ef2106080c92341ef83de1184231908883df49ac232908683db45d43ab906c83d3507c5ba41dd975e35440a18c04839f450c86f8355243906b631a863882f334e40bc41a18a4612f20cfd2432296499415890e4830b0afc1e3417da1ca0d6c932415fab4e057a0bcc86f064d04de161813682ef09642e1416bab0e1fb209bc2690b990496006809281ff00cc07f411f8f1207b208cc0550461045e24881ac81fb0a740ec40ef807e16fa075c77f285903a60418bb681cb16d432f40cd81060cc2065c2f1110503163c3817c813f020c04f40c1849a0fca05fc3cf0a8502f616a8b6281630a043f140a589b657e204dd0df244e450c15892308123020c0b54089a28e492c1739082810f021c22b9602810f4b0c22092c880ef029412a4073a1c6451c1aa922080bf324c02f406da49a451c1ad90e280bf2b141948c38808f0cbc239401d808605e4069400d803a011c68395c30f1a4e6c2b08b372ace01cc00e821900be0464074800d008e341cab386670bf614bc0ca9605022a032ca03949d0f1a4e6c075944701ba0d7c329864b2b86158459b87530ad615bca43808701820224284862300ee0244b608b8b022e01b2048c11714960fec61c4077812201dc2cc4089803a003402386670ea6017c1af95670432341c2fd949d0a5e021c06095c30ade521c08c80e9032a581408a80cb280e1e349cd80eb288e158459b856b0e3a022407e85110c520d2c2e78117017e18bc32488970fc202445c58237279d02461fd8c34810f0e1437e885880bf00740238d072b861e349cd8561166e559c02f807392e2026a02fc00d003a011c68387710cce3bd402f82192b8615bc06285fb0ac214bc0ca9561167a0684218405f803a0034023956704321e3405883bd0601011e333801d008e189c10c82430c46187c28595672b86003470390370ca6017c08a811913f6033406593fb0af614dcb60832103fe501c039405f803a381c3b88219008e189c12186fd2ace187ca4e86f10dce142c28495c3001a01bc59e95a31a72017c06680cb021e00dc2bd88bb02ee149404382f52531021e08b8a4b18ea31bc5b78c5717a2318c102856c80bf007402386270432090c703865307cd011e00e95670432381c3298047023203bc04d801d008e27ec81b805f1c0e0454ab383210772003406685fb0c52179c039c3c705f1017e00e8219008e0464703865301de559c04d801d2b8600347038047022a033410c81190ca603bc81b89fb01d608b43da813b0a6e15ec272835f0f1a4e6c0f787530a0604bc06e85fb0c96559ca4e86290bce017c060814100da571461b83fb05e64a62036cc43069a311a02fc35f10b1011e00e8e070ca61e349cd95670612011c02f93fb0136183400e82192ace0c240068e070bf63bd4023805f021e031406587530a5e1bbc036801d0182003402f8e070ca61e349cd93fb0196033403787712ace08640488431022e0614039936d08d6310c05e8b6a80e702dc17983fb18622da46179635179101b6a8c86d680bf1d4c396838707c9011e006801d1c0e3bd43b88219008e032c062810f0ff2021c2188b4500be0d1c330811e80bf00747038219001a011c062810f01961fe4043839500bd011e00e8e070ca6559c0068ec101d2049200ec667026e003400e86cb00e6011c0cf8114808f04dc311861f003a1b2c1e780e508520034039806d2a32558459795a3008e0b6400582fb0cb20654b0240e581ca199a0cfc0cb018a1bf40b140e5803a01b41e780e503e207ac1af82db0e59039609b801d0d9601cc036861f1a961e2433490370c4600341c3819f29e61a340f48215001e0454190940701ca0be20d5c46124bd06a692f903f050646220cfc07300da00743a9941682c70e0cb6c8748826f01cc036801d072a2192096c78f10560fba092c2fb026e0b42039c06d0cce01cca038ef510ed) (ReplayFast.packedGroup 6 0x16c10b853287e7179433d8766878314ec2a28c8e86ef404c1ab8ffc86db0db4b528bca86db050c8fd434f814e02a41bb8398863b19c473f42ff829a186a175c62105510ba626b85c8829b19c409187b1110a27640a686990eee100216ad46d01850af614a812484c30a3c1f994f283d34a149498457251d077e2f382990cf1075e14b8124817f179437884e5017e104a0eac32707fa4bac0eb41c180ea199a07dc4e91ecd036e5cb84b904c102fe39a872f09e20b5203ac78505d6343403a86271a0e2cdc1a74075838201d42b881d505ce03ea03ac07503be3bd405f4075801a3434ab28785078201d4300944329e605c4007801901b61d144669461063a0db438681e881b70f0403a85e50c521c2ca0380db0f91077e1e080c303be2d1471a83c1054340dca3041e98bce0bfa0e0c1c101f6071c1e08301038350940dac2990a4d05862f282bd0c5103ee1e080750f0a1d0c40581e90e8a1794a3680bf0f42030a05fc3c1017e077c14e839481b702fc1e080752daa194c32a800b072902fe1e08d070ee21964a2b8655017e0c0400681c1036a036c0b080c2817f0f0403a96d50ca6195400594570ae2195c32c800d05f20c045df82d1038206d45c9867d1c6a0aa415080fb017e0ba227ac00d28da0fd604980c287b71a740ce439390162fba16cc5dd05b1039e0738510859b0b3419c43678dea562a123c5b30b5e0e4c1b341db87ea091a074cb5903b603a4a448bea83b71534074c0e917ca076c5f083ed231e0254871420b82d234920edc1db17ba0ca42a140e997c2082c0068aa103b62f7419480e915fe2f9a105c50b17d9076e0748be717c2076c0068aa102d2152c69287b710be03d4ae3959117da43545f141db801a2a8410580e917ce05a45e3852117c234943db87bd0f76217c3d688210d760f6c5f1874b09ea5642074c0e90a122fb2074cbe10a0a156c3c680e90efe0034550807b17ca18340ed8bde8ab7156c00684971541156e0068aa103c7082403d877f03c634da2a5c09117c2152c5f6856d001a195c5508be316b2156c03d820927761eac3dd886121aa2f9c282918f1e0d15b62b68be08a972f842a5856d8ada195c5f1456d8922150a2a5c54b17d62f84048800d0cae19645508be317ba2d6403d820927761e9c4238de70a122f9a2adcbeb0a97152c04895508a9b2fac2a5c4990a87003455045378efa1de46744535a63e4c3c227931a8a5711846dc4527851e0a6c061433f86b20cfa07dc05b01f514963828d148a43020c6d68bc689673f7c259451ba3862d1c9074023a5e645bc01145198eba35f2287c30524211086422813887eb0fd421044c9952245d20c6c18d2c15130e54a93b0875b0eb415444c18fd6503a15ec5af0579039e0738502896749bc828827d23c508de2089112810308dc9e480808963177c3cb44a180521dca165c3a510ce0b2a24ad28722fe0d5c9a04441838a162a21fc441087d122e0258248890f11549254481976a3a82128c251205511f604196b688ef098cab54473a0da43141ad905c88df020c569446d81062b621b8c0d700920dc21c2d2b106ae49d2011c02307091176059922c88770e9c21d44539562154455a415b8092056a226d15d253a0a1491242b78baa0ada011c0230a76358a1dfc693077e2f6a223c32515dd0c4e1898b4b0a8a2d4a1dfc553191d05460a883be88830cbc6c2443f95760c9457143138aa214ec5a740ad862602b2044c08301110e2e13e838a886f555c127440389e6100a1aec6f106b903fe2f080fe845b08b4414423b86b608ea19ec3590679091631b8244886b012425042b78be60ada219ccf70e9910b62dd86cf2de5099e26589d88333561c133876b03310efe1268239077d039e3ae80e688331fb4139401380260d9c2dd85a6882b1374497440d80265772205c4cd2485101e35f81672be9100e00a8dd508690206019808081cb355407240f599e203d407c840681cb039403585af2b2d0fee282956e868706e41a143f584fa09dc7e643f3801e501a1f3c4d724850f968d1926105023fc21eec77d0db50f5e5ec80bb15990f465fb84c91825031e06380cf00550c5e6ab8d532c722ffa072cd5500d6039464f83168793098c15141d58ae2075212dc25b08dd0b9669e82e5071d0f1e820914b24c20a1c7f843b9874e056c3a4812f070d0ede37f86c4875f00942ef88a2875314241ca43a780223a1a1ccd57323ea1a14aca43938036169a1c4c5590aae2f6a03ccbaf18c601e459143858046359a01dc03b20d9039e3b2876b0eda039a1b6c24d047207040da866b06d90dc60dc882e86db07040da857286d7506481584671f4d0d7e1948bc886bb13a471a4353a48e3fd42089250863b1c2c39f42ed85da07f418e80f30055041608281071f49069e3c281e88317125424b8adc803f007c0c581a68187030c5a641e9801a005440d40c381861e34334865303d10d360488668869720449e142db89f214aa0f4d39b02834fec043411f881a3ee2061c0c30ccd034e3c4800d002a047c28d40c3869a030c313834b001a0d4c32b8659008e050416d81e9201601ec06943538b3a030a1a6c0c30c4e0d2c3c4834c82830504a508b4c869b489c917800d273648b416d814129424fc21a5c0c3244a189c0068d4b0cda011a1a3c4f72a110c7e7f8914b24c2193492140c38186))))) (q (q (q (ReplayFast.packedGroup 6 0x1812057c6050a9a0e6c1e9854b07aa04d41f1833b073e02bc088844b076657f42e08dd5049102be22583b30a46500c01080ae867701042c18ec3067608f4000835709061efc1b441358a9a152c1ea855507a504460e58368821f112c1d980ab0806043c0888125026a1ad22aac04b08960ecc055836905ea4f122a6c3d30a7a1184302454b87a6119430243ff8b0e16141ff43f7a77a0fda24dc4e10001124620783f687f3161c2c2805708220fe222cc08305064dc21b1c4590d5d028e4b880a284ff301c33440a3973a344c0068aed0936347c2488d2f02ba1dfc0f1963d00be301c694836304fe028c30686d52742340a1b1c5151a5e344c0068aed0936347c2488b9d03c6017c6988cf3058a18341b1449b85b634b4689800d15da126ca0f44598f0a152a1c0c3550d9107a646283810a420d540f4438186ae0e0211bc23708b211948ec4237a0ee115c83a41e7846e079a0eac23703a90bae11b82ea806f08dc01b40bf846e02fa1d6c2370759084e11b821283f708dc0fd40d3846e034a2a5c23711a10b1e11b82c685db08dc17640b5846e02d212cc23704b1150e11b88d283e708dc0f941b7846e06da118c237046105e611b8178835b08dc0d64215846e0852122c237048914fe11b8732832308dc0c8453b846e1d3a298c2370cd514ae11b85b68a4b08dc2c9451f846e158a28ec2370a3d029e11b80a689e308dc2784135846e04d2218c237086110a611b8428876308dc1d84397846e0e5a193c237064d07f611b81fc8a1b08dc43a44eb9af212345914475846e1e143878474897708dc0068015278610a4196431ba80e003c18d44b3846e0c542de4413968a104a258c1f91515128e41b8614885f08dc29f43e58a723402140c237085d09feadf80a3846e1e14051866484f709d4092828104fe09ec23284b284f709ec13fc28104fe0a2413e91c484ff0a04814827f1fad09ee13d83e509460b747d744a3850209ec13f82dd1f3d0f96140828904fa478c22b91d685030fd48cf828124de115c1f2428187ea09d413d8281096241cca5084a289630fd48cf828108ca469a242c67b10f50fd67f68ff908ae3fc2124c4d91751091e145824704910e8e09784ea85fb0bf49a4844926bd03de32b959101ed0c2e881845722010aee36f85a0856b19c426785f4846f1dc43b18668846700341fa42278cf63eca112c6010569055e11487670cb210b40ab4103a112040c93141e7809a089c37a84e903aa0aea0d0c101020e430a096c29903b103be1ef8057082204b2010c4f70041038e14085d280a717643398031046e0ba445687210e3e20ac029882c813b015c2fc827d1c19008626c81a1004212ea029c0ef0466080408d833f030e170c3398121044a135c01f83df01c60e8c31887d500a612142f793d680a7014c04e878e81c71afc0b38121044a00fc1ef88171032205440688ab03ce1d6473d938701c617bc316830b0ca1124e0c3872b294e147445f809900a6079a0a6c14d095112163e788b1270d11fe631832f16450d7e197835e846f12c4012411f823e106c11b411f823e3eea1f0c2992abd0b5e1f082d688d314c486b80311f9910d61b58401204e11947d64343810636bc60f423d8bba217442a87e1113e08f432389d886770d6c2ec8671099e0cec20f4003800610d217ec4570a550b960018468828f1e1c0a342db8f1a4e6a056c063015908ae75282e4816b08ac05a42598bca0962109c049068507ee16d88d2826f08ac09b40f38cae1e3423f84851ef607ec079850d03e6136427c8dfa83eb1a946904047801a011a0a3c70f14a5011e023897103ea051c3dc41f5808e064e6038e06828f0bf402382130926301ca1781471a0e2cb4348936b03ea38444108825103e149459388ab10f2221ca8b8b231a0212bca17859105fa14e42aa95bb15522c647a481970eb6064c58641478652051c6838d1c828f0ca434881f5028e38442928d131a2e5a445f883cfa06e3d2217ec2fd15f9064e1e7942f008e301c00a87b90a762bf434881f51c22149459386d5064e1c4c0c9453b808e005419482fd0d2238440a38d171a262e6c0c9449392e2011a12acd531a9e124c12a419d97de003400a87850e7a1a840ce4533801a41521e4c38f07920e5207ac4fd01e914c6019803d1f7503c618080f105f5149e3c685128a43449c895845722210e6613a812486e3010cabb43638f1a0d8a11cc24d047213cc0318067058d0d3eb2a8491093635620e4c6270a29035627493a9012a551c44a402381ae012406a93070156139c00a84dd039214c4001837103f24c240dc81c509d20b745f98c5320b641540118399069e0df4061431ba9e6030a175d4a906360bac1394401a6524134208933e87fb484c7f28411241d0fa637886ae8773139c41a42dd8cce179c0da848a85770e3c1ca828b077107563ae87650ed6075211fc4e71baa57c2015c0ab0055000e3b887630cca000c11c824d079e04947a380c2800706d415d948504ea003402482dd000658bc34a87d701aa001c055823e857709d40da82d3001a000cb1786950fae001c1f4823f87fa003411c82bb08963e2c76c823f01521ffc75e42bb84723d8c7ae8ecf047e025c0548eb1060a0aea1f4c3e92c4e071417c43fd8006003423084491e423d8c0e283e880b7003421f4037881a342c28a803700ba) (ReplayFast.packedGroup 6 0x1ae0da86250c4e188400682951ade01ac3a9827f0f1a144c82a80ad0ec20b34258806705d6211404340ad8a2a1364ad3940301530bf429a40038c4e0a540068003015202b4011851505b601ac0c987e4815b189c05685150f1a09fc31380ad0a2a0b6c0358003052a1f9205ac23d2bc502a631386251ade188406c8db30a2a144c186800d0092054410d80a9001a13cc05a40d98006189c3128d6f052a1e3416d806b04fe1f0a05ac2730cb2375420c40a9809209940ba93b1014e08b2001c0a9027e189c3128d6f049a003400193f7016a2e0c56a8ccb0412036465b8263008d02d63138c07051e18946b7862105f602b428a85110f1a0b6c05a9096815b189c3128d6f09ce0c32001c0a9051e189c3128d6f001a07140798bbf05f2000c0a895268007012400680150a2a144416d8725015a549c10b800281e7012409f824d001a2e0c56a8ccb0046082406c85150a2232dc16d826502ea4ec4166822d01e6029a0e2c1c50c4e18946b781d501560ee419041d5801a0a9a054c28f0c4e18946b7800d05a61c241218341015235a20e8c38f0a2a084c20a4163869e0952073c16301fa039c272800d11b20c320b1c1d502c6039c272829b09d2136c00686f106020be45df8d4d03a2103466a8c530ec2144a0b1c00d04424c1c0b18d4c8443039c27280fd0619075607e85e50de213d2073c6f102c20884113849d05b64d8400680150bca0754310800d002a1bc42f28525085219ec15d81eb01cd089e24e82db0f1a1bc413f875304421cec2b082150789088631386ae84330cbc178420386f20dfc14f41e7840600340f342038e7607b20f3c1b303ce0ef406b41e78cfa06cc21240c1818209ba0aec00d002a1d9a029c30302ba1972000c00100a5071e00084928383000444041bf8e6e1cc419341b39a0e06cc0e08091025106ce32b81c101221d7c3b58569035708542cc4163836606fc2188d0a826b04d41919146826b010401e90e2825304a4931848724d504a6094924308b6491a094c457035504761168162822314c4138410f872610ba07dc07907e902c61e8820317ed02be969916506ae49e2051c659085a09b4061409f8f121a8c006801507b5021616384f280eb179c16a404ba6aa4d34b0a911c806f179427885cc80631c8c002cccd15c201ec5c840018c0a0014000809f015e17fc378852f0c8614f413f87852839001623083d2800300141b98605009600c405783e30b360a1c20e8075000202141cf84db09ee12fc24183551772134c29e8021006d01d6025859b083a00c41f18249015e089c03a8e95073e131c29e404b8062181422885c7015e012c04f839f0dea136c27b8510813f00141b9404b800a0dcc12480af00c20f8cab080d505220004321848f0676583404f40378766112c1e9403188a202bc1248e29197e37b4018810f049202bc30e804b2ba23a2424280371d3a021474b4037800a02bc01b8f511dae3aec7c98f7f060a133407280a309ca11847c44037810a3b5401b8eb6810b13347e888a4806f10742ea824a806300c412480af0c3a012c7448f3d1d223b347578f41060a0e2c2e8807b016100c60878249015e012c7448e290b06161407d84c500623cf42428dc50cde3cd409184ad10ba1e6c7468249015e187402595d104ea01542f98ecd1c1a3aba018c0fb021e02bc2668037006212147bf40378492012c0578e89090a3a5a018c41d0baa13341ef84c500620924057861d0096574413a85e9044201542f980850f461e7c44680370cde19ec43f858f0c623ada07dc0fb021f02bc2f481e7000103ee0578249009657447448e2901f63cf412480af0c3a012c7448e911d9a3abc242825f1e6a1fa442d8fce81f709d407d841d0b3503ee01880fb106622941f785db1f2503ee01887a3010a015474640f3842e525a034c019002a549c034801b009206bc0dc82ec80eb175401a83ef105a1e4c41588550b06161414382191daa12942d48616808700cc13c9370806f092405786b109161b6413a8618800b00141248605073e00dc2d883d308960ecc23095fd0a7900de002839f0c0a03cc2e38037081e01d42cd403781e6171c0218791111200141cf860500ea166c2f88399286a1b6405784db2bf20f4c05784db0cf60924225803680eb02bc26d82490de20034afc801507a6112c08783b300ea0dc2079c005073e18141f882490b06160420883d308960ecc23080ab0a7a148c6c880f30871010e30280af07fe12441b4403787661184055853d0a4604d46fd40058c0a001426384cd098a010c0948857100200da021c04301f604441fc87910be222242088e5f1b8e38f2088c249015e120c1d1853c81f70924000804901f6071c740848281f702bc7c48ef10bca0ab2021c5c70002092402189fd09050016002882b0f2221547e78036800b02bc2c1858502223f3c25384a5000a04742d2866f07de103c20880fb1bae0d746ff40fb800203ec057411190ae2004088803789220ffc12480af0736166c3788f57001a38dc274803687370fe46eb80af01aa37a2088c85710020ffc1fc80af02220e6c6ff8ddd0bca1bc46b78de88737044442b880107fe02bc1b4c48f1eae166a19dc4cd1f9d09262a583d4825319d40948dd0826b13e439a81f28223103c1fb8ea8815f152c1cd83d50a9a02bc088839f0c0a135c24d41118996)) (q (ReplayFast.packedGroup 6 0x189c28984f7267100c6028803100da01cc0068015001201dc1a581b509824ca499784d522f209d40bd9325010e576c3eb9393019201748158627017a1e3498f95a7020e0c4a05ed2af0526471c99781b522f2189c603813f00121894310800d002a06442e680d904220c9c0d6863b262a02f490840d980ba40ac313862104ea14140e4930b013a016490883650489032602e902b0c4e301c3128621001a00542888515255e13e427b84fb0f1a0a4c985851d064e471c04e85cd0c764842044c78d038901de03992af006206d40399179007a0024994806d0c4e301c043813f04ea02ac05884c509b6165c9418bb5264a08d43eb87df10aa1ecc6f98547029d01ce13a8621010e01dc0448031007a189c0368c0700e602ac06482930c4a189c00680150a761e341158dbd2be5032600680150e3a0cb431582d88163002404581e7034d02ae3138362811300240da808880ef00240da8077011345dc22d917480ef06d4260800d002a00241a5806d0c4e021c018805d04ea576c3ee8885011201dc05580b126564c6c0838d99161102c622d84d526410226004835b011102ae0188275036a130404395db0fba22143eb8855272600f410f8073052601b4004805d001a01dc05586410162470c99592dd019202746e1805905ae483c18183650ce60bcc94082b905950326004932b036a1304313860d1e120534991827f09ee149a058c45b0e464c82055c03104ea06d426080872bb61f74442803d00120b642d5869b01134cac22d932080ef00f48168089204d01ce004807680db021c018813f001206d4312862704ea491c8a3924b026a17749b887d710aa01b40558073244d02ae018813f036a04d49259147010e002413a800d0e3a06cc0d382d91b2a18c48f64073a48e04fc0528073011602c49228127244101b68a385dd027e04d49b887dd110a493403680898e4622d42d582d880e7451c09f80a5011602c40398480810f00240da86250c4e0b4c04180c92496021c6b79226810f491c219883e806306d4006808700620b4c04180890192438c0249308810f00240da800d22ee434c8bc918508ce41ac021c0810092110416d80ce806300240da805d04ea003400a808705b602ac00180c301aa0d2c2608031249640ac8e380430fb61ff406c844125c103ce09881c481b342ac09c8101108a143c0664031898209d406c825726e21f5c0038421001a0bec079846706d600c485640f3a48e146c85440d9801a0124220800d1dce033e42282f92aed02ae043878d0c4e09fc871408780a20204887805101020024886845b221102060da805d0c4e003400a8003018614540118441177e0744a93405183da00260da80f3001245e48ba8d5b019e06d400481a10c42021caac862704fe1e343c28c07206e00340d5400981e60684273805d001200cc449400981e6188404395590c4e033c13f878d0f0a020c0da81a109ca130426c84e7098a09d49b887d710aa0024990932f0a424c9c091851309de129c28b84450fce02ac98b40098c4e01740d084c509ce136427280cf010609fc3c680f304ea06d426093710fae215406c8621010e55641f887850a721894006819f2212442c887810700124f843078b50801319c4083808326e21f5c42a860d088a380488381c309de0024af280510101070e252851708be02ac82c419f810609d49b887db0ffa1f5c42a87dd0c1a0d6c0a69319264a041c22280cd26220c0c954829323820c14906945d2c4a12d428c414d8ce2048c0a640d99f6e409406c902c81e71884043955907e2189c067827f0f1a1e146038083206e06d40d084e50982136427384c500ba09d4006860d03861a543eb87dd10aa03cc0fd844b08ca067c0ea84c50fce4d2c29080ab0246145c2b384a709e6084a0eac3f10c1a19c40ea905d22320c2c05581cb0a2e13cc252821389de57920eac04103a9067e26c9345033e42f20fdc04126b644949b181d586b60bfa079c0830082343c22b841b1f82412407990528387188404395590c4e033c13f878d0f0a301c81b81a1036a00340e181ab1539070e31080872ab2189c067827f0f1a1e146039037036a0684006918d0896460c0d5c4d90386067e055856709e6084ca2340ab815615e421c847b058d03ce079889c810f06d402e80cf0c4e09fc3c68c070ea6068426c851300e2561423c81f103d607e40cf80870759067ea54939900d62d0a067c7530342139426c84e7036a017431380cf0fca16640cf865705b611e4289419f8ea600340d59055108a0a940cf41ab8f1a157c10a40cf8ea6068427280cf0f0a05fc9cd81aa819f18840d081fb2ab2085c2cc847b03a9013e067804e842f003426c90372ab2072432b85790427159c366826b043614a40fe41fb8c425564006944700ca0754279813283ab0b1c09941c985b6538a0d0c1c90c4e1e3413f82db015a04ca081c1a1020505ee01e817a838b07ec2a1851f0dca13e4296402fa0de4184866802f218e05ee38c87df0f661f5c42a835b096e107c2a493ae81e71c643ee88850fae21541ad85e1024619c425b84a91bd60c7206cc1230ce25624254406186263c9c22985530aba2d4a02ec753053a189c00680d91a16017403080f32b0a01da079c00d0c4a4c1c3a986270c421e3416d827f0b321e340bc40d9853a2d32056c27f02f5021e2898339071d) (q (ReplayFast.packedGroup 6 0x43c3c48623026e004428586010452013c0c88009076903263008067000609c41be9395018e00f411481eb03f20af40ba94f300a607c42f382e72bca055ca54810f0a160bbc0e6879d062d00f601e800302b100f615e860100ce000c138837d06ca01b400680c700a64e547f48081243a04848a1803d00ea48c40558eb504b9031e033800329e64e540fc81eb29520b945a640538006014a057c60100e9014e300806704e20df4a79939503f2031c0648159019e07e406485e7015e019c02994f281934e540638601015e019c138837d29e607e406c81e8818f180405780c700ce09c41be816d272a5094274936d0886303a057c0c70c02019c138837d02da4e54064942502b6037c833831126da396423180ae81931804033827106fa53cc9ca80ed019207a2076c60100ce09c41be94f3272a07e407680c98cb20322076c159019f4fac17794a881931804114825906c5031e067822f0c02019c138837d02da4e540fc81eb0452049406480df0102073c1aa806d1ffa0a0c07680c706da2d5c0a58b6e81db04947fe81132116040456281491505037e04a81b307d1032630080cf045e019c138837d272a03240f440cf845e1804033827106fa4e5426280df03d2033c1c240df80ce53cc0fc80d98bca014ea3685e500a5033e064860117625094033827106fa05b40ba9395019e0b4c274936d02aa110c1bb82831a1e10442738b65212a118c24a405389661a7c029888a819f01b4274815481931804a12806704e20df40b69395012a056c0d980c900da0fa40aa40c9a84a0c0472c830c817b06c40dd81fc816716e42d8808e81631e0c0bf40098dee1b9c00440ad8dfa000c1ca40ab9c823c3a018c3c10062322a052cd9b191e155c63c409d86920b0a047c0030c510236092847f01f5022614285d70945021e041965a810b037c08694af2a45020687c90f708ae43f203bc5ff00eb000c29740738d5e33ac04a852080db0034036834d0f1a020c0c5834280db02440368361072a01b6092806d069a1e3404180b3283e30a2036cad11a96199c79b807480bb19cc1ac88ac80a3014402e8b5c80d70804b2140698006303486e819c80cb000c3334061811e1f14565405d828a052c5d24051828a05245ff404b8dfa030a021c003054500de107833680631544643402b881201940b9808480130c9c38b81f28007014403580310086178c015803701620a4c0018069001201743108275001a012c05584c509b6343c3a99037025219a425d878d00da1154030912520864a3403d838080db47849af8119209901ae03482750062010c34a87d710aa00ac01b80b10012189c2308457009602ac26284db26b24a2c33495e30f1a5622025c6270ebe195c0564043808606d40188009005f11840174043806200240da804b232100de01b81b522ce00dc00481b522ca11840184037806200dc230803700621154964403780124b4400180310012115c891803104ea01a43138043180e00ac31085e30d2a1f6c448803700ba00240618625014a4b343eb885500d60b6c28984ef011a19bc3564037801a005438e8785006e18ac32440038056017400180d5018500ae01580698106010e0048128805706d4018802b00861184025c4552319010e01881b5005600248c8802f88ae4622015c03104ea010c34a802b08ca343c017846108961f5c42a93930012017431286270c4201b427685150a221e3416d84ef009621140398869027a0d4c03483fd0c3601ac8ed9047013a4cf2039c4fd288e00640bc406d805600c413a804308ae343c230800900ba189c094827f207e1e34208851309ee4cd2021c02f0012189c2628ab303261452017c02b0062118400481b5006200ac225800d005e4d542328043219500be0048275006200ac225800d002a0d2c313845708ca00bc67e8d0e805f017400481b50062003401780690102012422082db019e40ec208933280d342c42088434805f002403490be805706d426080310012017431286270c4209d4017802b24d644a48269369180e000c03991e126ca01542658f0326bd01a6310800d010201a416d9446805700bc13a80310d2a1f7444287d710aa002402e8621001a005403684d108c6343c22a912500ee04bc99c81ed05fa01a4024802a80ef00c4224845509a2002402e86250c4e1884006808700ee01cc32b8347267101de0da800d218e020416d8076810f021c6f985450439021e847844124f901de863934f009211040674073801a005426e813101121452036c02f036a1304018800900ba18943138621001a00549388521180e000c8f3806d098a131c28a93670f1a03ca036d05302324d8a017c27500621a543ee88850fbe1ecc004805d01da00bc036845526c61154946886b0aba0872036c6950fba22143ef87b30fae046c02083df209a4da4948886b030208742e1833f02420e04100877702ce071a017c27500621a543ee88850fae21540da84c100121894313862100da14543c68073005e4da49b2835b056901ce006801502765b0432981c4805f00c413a800901da118c313806d0a2a0b6c3c6813f036a0174056802e80db04fc018800904ea13142768d0f00e600c4004805d0c4e144c27b840108aa01b2039c6250c42002427696c10ca61a1c09d81b500ba189c00680150f1a14141fd8717064e080c238406d80ba) (ReplayFast.packedGroup 6 0x2b32044cb77011632440448bd905ee11aa045c08917b200345668781011a02440458781001a2b340448bd90e220ef416f8565191206240b2409181122f6463d854f01160034566820728fa21cc3e3846b2dbe51ec62f82190cb21b1a046c59518bd022e0068acd093230ac0448bd90aa602e403682070116517c085408b81122f640f08940811302240d995051921022600684991599021e6488bd9001a2b34068846a80f302ac75a8c4680ef476490b87ff269101be18194f2809b10a40784017872a1bf400b400580920014026830100a757840f640458be60222021c3b10cae3c6a014c56b061900160368003001a0114026808300de054c07480910052303403682a9079211f423780870106014c02180050efe394a014c045009a01b4151806f02a6012428584e70a0e2d940348083079600a4250810515a901be048806d009a0114037800d012a01dcae383c9010e11bc236847d0366020caff4077800601b2037c045009a01b400182a88083003401dc003012500e601d80410072429a01dc03b22e9015ea798a970cc5010e03786911bb6003403786910eee01dc041805715ba082403d84071c5a32f466e86d502ea59640368083277e11dc3a3804280af01dc02b406f80de01de03680912b8d01be041800d15be1c7402b8ce50a6e21f4adb4057832601b2029d631008d010e0218083283e3392021c00d00da0244041838f04c61a3c18c81f92aca507c6738cb115ba2e34348959b104220240298333178a1a9c021814301d1014e1c386b7006d010e041941f19622e34036838f2aca339cacd881f110e20943d788211156003456e868f01ba024413183190a02010c1f29374808702dc084806f0196010a028d46907b900f62828c84805701b400040278bca023a000c001005604a42708132800348b401380030001009e8728027025202d401e805324c900f6921914b06b6135c18f402780020a6404c4001a486000401584c5007a009c028926509ae439402b80490119015e00092430056131401e802700a2499426b955521c901463788075082611d46914027805601dc00084c5007a0144013813102de439402b80b3248632b426b926507e602fa03bc02b0002131403b81310a22015e01e86f100ad01de00084c5005612fc01e80b5289a1a0c5a2842f0dfa028a028c5ff09ee579c202801b289a1a0c5a28657085d00f601e8097005500f6028803d00af439400083e724c900f60008051007a452c9168057246e05f41298cac80af49848a585d7016a0f1c7f8924f082e58ac5d04051a45a000406a92652486134492f95e1246d013e02695548003026491680b50002439401584dd09561bf4932804f0fca02540d98d86809f2d147d94001805648b404c86fd000217fc27b840505b6144a000c0b51fe202640158001009e179c24587e509b2045403c4001816a48b404c802b2296490c3f280511772076c02b9265016a452c5dc81db00563fc493180010c26488a02bc22909b619ec2f2878b030501468a5813f00a205f2027c2e7075500f60158485245900ae015803d0116499201ec68b00562304930804f21ca139c094402ba4ba02d47f8805724ca19c403b914b0066178401590e502fa048c267803d0fae1f7c3ee88550f6622140fb814f13b2145c0d185490e3a15ec92f403d8056439403b914b00ae499405a8719009e0f1a015c0b51fe201dc8a5803300ae49940159261078e00f4b098e3f244604bc0ad8726807b00ac930805724ca497405a8ff10fbe20c471d9242805702d47f880772296015c932925d2486132c01e92230056468c07f87d710aa48b4af186fd1bf900ae9168133272a1bf4300800d0a2a1444094875305b600ac281403d83ca00f2046c18f210901de921926305ba11948424057a45a015c92e80d50816439202bc0b500ee09d4916805703b602bc1e340578bd2122c02b407780ee0234872407780ee02642f280c7245a48dc7148d6d03dd031e8a58355245a0d9c9114077a45a490c03b914b1182498414c8c4a80ef02d41178bb9063e01dc3f240b5a45a03f404cc8c124c1025e2cc80210251023606a922c81171394094406784b6229202bc1ef00a7094c91b4051a29648dc1aa922303ce022a027d24324ba1334091804f1fe2183401f92650bbe19c491680572296087c1ad80510b62498c02987e5249e2c6c5dc8a8d01de0b4c1e68279067a48dc04b82cf074a488a029d26500ae490c027860d07e2019c13a805280cf49948a5835b0ce2490c266803f047612dc3238e0080a7452c1ad84cd007e076ca048b65244613bc05a4051809e014403380530fc9019e932925d009e490c028922d00ae452c1ad84cd177209d4a3681da80af048c0278ff1248600fc1ef8d750bce0a640ef848b0fca493c84282e900ae20ac04c91f105de48da029c5ff011d014637e922c809f03f4916403d83364212016c4c309c62e5a008c095010201440ee400980120044033860100065ae41384011801202bc01e82d3018e014c033939503f207ac30082290db2003400187890c46024ca7982710cb205d40b694a92ab210bc28687ed058204dc38b802d137219bc525808d123638049e782e701560632004c0030012019c300827102ea53ccab385128013019c063803d00061804138816d03f20af4a7981f1019208a40b594a90cb2)))) (q (q (ReplayFast.packedGroup 6 0x7b485780210cee17fc85e805d0592099c36c81b70c8e02cc44e8edd20ba07f42cf83308073429c012906d0bc6027201ad0a709ae1344057905c8057024c84c4025808e199a007c035213200ac36c800f01aa013c0e980250729003e82e81ed006a429c00780392132009424284cd217900e601a90a7218a135c84c8025a14e0a5c14c828b1f56430400082b720e9003e01a802b0db2429c0928fab21320e441b28039218a135c012908d001e41d403390c103be42bc20882e910564e4c02c827d0001009685390c509ae00ac36c8fab21320e441b2803f06b2170c4028831004a00340554039a132094c8504035a132428401a8275008a00ac03f8fab218a429c83681ed16aa578482e803908221074857823b004242f203fc20d006b00d4022c0750ccd00d60928fab0056431401a807f2c8a01ec006800b159e1a4403c4035806a00e6862906d214e417439382b0805700ac020802b2132075c092803920da430414880010e4e011483a402b8056426202ed0c5217a074c724402b805600d602990a0805700ac33380750dfa11cc235402ba14e3eac01a802b218a426486180472182591402e905d009e42f40e98671075e1c8c85080afabc242fa02ed0a705d20174416908d0f26038c83a800f8516003a023c12d213100ae84c90a700ea43042ea96451f5600d437a846b01aa41740a483ef105a1e4c00090c10512168a00bc0030055004e0068065008e005c00980650465004e023806500da02c405a8013015d02d603280b10cce183405a832f010a2db41628c46816b2cac54782c515f902c66a58046815f0194636832f1659004e32c8c0d28da01d400940a5a0da46342339188814700d41f7409d80660002041c0010506020c13a83c708ba076c7dd8075288641141b28375113205dc7ff409b8cce02b4953409381fa199a048c00100ca01b2047c1ff0f7e055203ac0ad00ea18040494063a6fe410a026c601011e004e00982930c460e52009c2a10b62004c02680130bce0bec18a82a1061a14fc07a88c28027018c00985e705a6002c04d40638016011a009c009054206542d986011c620244a32838304e6018c0094091abc20a82026c2f31aaa050200ec6cb2885002e00e80030c02002c04e9565009a2d14a2194f302e2006c0ca835103b20b82026c003003a1804005809d2aca53cc00c9443001a005431187f70d96098411c804c8017003400a800b004e194c048409d800601b400e87850cd2000c32d8b610fc9023681c8aa704a100760468003001a06cc056801c8127039c0614091801a00544058396811b023437e80030f0a4e6c334865507c204cc111806c811b0104061400b8016009a00ec01d01850226006809c810f02543fd808080fb0c3c9fd81ee80d701ac03f807d152501ae562807b16dd014600184b9012100f62e0834505a1004e05e82ae801f091c0078012806f000417d806c806300dc0d98031006e029429c8c528063003401e855100a21dec565820f18a200c43a8806b011100c6028803d0aa200343bd806b007a014401b800d0aa200c4043877b1596083c0429413103a070435e83cf1901021e3aa8051007a1544628800d1596083c043808985660212043c5510ef601ae565850718d22dd4640807b2d5101465908036807b00dc29c8c53001a2b3c58e8c8e806f003401e803707122f442ae8c7c807b00dc1df803d16ae142c0518a9f0a0a02145e68aff2c7a02bc1af403d806e0efc2ae8c5516f200f435580b0806f14e402880930ab200dc1db8c7901122b2c05d8b750e1e01ac04682df010a0ef4628877f18ba050c043406b8e1e023416f8c51078656ec5ba84af190205a404280b510c61f040354089811a022205ac49f095e56d46404089824a27ec0af40378a721e1cae08539012615642a380b5006e2b1405d8b6f18c61c3c3c380b7010a142463a811718de3dec32b852b0502022205bc07b0efe394c6254037816a02dc541850516e2142c04286bd028e1a2c01b40b78a0a142c04280b7158e1aac55d40b78a0a142c04280b718ca1aac62340b78efe01ec7298fdb189902d663b8c6715922dcc03d850b0a0a02147ed8c7e8163142c0424093979a02c45e8854117aa01445eb8b5717a20fb4062809306560db404a8fb6816301445eb80b11a5602145e68a9f092e2d5c19580930f0e078c1af948f05b602cc1ca960e816301442858bd680a314e42a986ff0da61c3c5ab81f5010a24f400693c305be0dec54f868b037e126435b80512a2502be1ec8bce814714145e94099a78e53ca011c00d0045025e00781988123000c07b408d8d4a02c2019c03308b1022e1978446811357ec5b280c2810f061c0d24085811232340428bd92a8e32445bb800d159a083c092941310421eec63582e30416320c2828c7b07da0e548024085834602140438b76810b022c61581a3001a2b340448c8d07ae02340488c7301c202142b5856118f632240de83ed18d50216006808b18560244639808d16ee024c171800d159a083cab2903f208630fc10c844f010902460068acd011a068c1eb8089191a34d4ab2860d187e3ed43d587a910761f1c0488f7b16ee0fc463582e3084502460448c8d0a7215ac75c8c5f02c20652046c00d159a0224646848d05b631ca045c2d3001a068c04180d7159a02e45bb809305c63e82044c089001a) (ReplayFast.packedGroup 6 0x25c116400780460e540118009010a199c003800b003a01d499d805a80130c94004400b8016004a004c0070046005400d8021001e00ec0128009007206cc6068d3300c50096015842b22ba0c2413b91ae80134cec00495d30899003e011801b0042005400380130c2202b4007401b865e00560098007008a04945b4807b0029001e02d801b064a01b4003801b077606cc0118395065e00e40258021004a1dfcb518691032e208401e88ab01b65684017400780360cbc00d8023005200c4010800700721a443bb8b81104222ac01680eb007900b6011802100721a4410287771702208401b8809004a050c73986a7051a014a003c01b004601b41de8007072a008c010820501b600bc35e8e270c22004a003c0210efe2e0440e8813104220341de804b000e0e3401e86bf066a0dbc1ce824d055600b2018c325003500b617d827b00573bd4015402980360c9401f401b803601b401681b3077600a2016cbc90652010a014c04f003a00d43838023010a1a440188bf4803700dc0d18023010a01b4014805d0efa0494027969102865b4c00e80810a724e7400d80c28053008c0428037008200a400e87770d22068c0278059028639cc282802c8053001c0144041834601340a580410026002c3334041804601ca01bc023072900766208329003900d66198329008100b6374804680471e2400093c72736004c0118325065e122401a4023800200dc0094009802a0a240074003815a000c09280010186008c37386f700d2002401693c70a16014429940098092180400181b9035e002408880a70a620472016c00311920262011c069005a000c09280c30c02012401181512db6390c157812b05c209c2016c003024a030c30080b30a2214543c683a7012a137c7cb8271087a00b2034c0690dfa2d32034c1ed09ce2d5403486530cae10ea034c1ed09ce22bc334406780ca028201bc0890912125c16d8036801b003403c4063801a021a030c00d01f5017e006816280bb00340304059801a3ba202ac00d0471014e006808a809f0034183404d801a017a025c00d15cd011e0068ac6808b003455c4043801a2a7a020c00d157d00fe0068aa2807b0034572403b801a2b8a01cc00d15ed00de0068ac2806b0034575402f801a2bba012c00d150d00860068af4803b00345674019811e489200ac0152039005e00e8224802b405422b9018800f011433380030366003400a800709e6049400580130ad637542b087850002559402b80c30542398416d84eb07420ea425e40078f0a4e6c0034015802a1d14a2b80751819005600a8003002e1e140348c0d19de195c603807c802b003400a801900424f0c1c983948043006403a801707290066092800d036613cc06b80c30f0a006c39880190181006e006801527862fbc1c9804c803301d4a474017813e2fbc690400fa5ea4c02003c5330003199c056929b0036001c00080a500320006003801b0cce024403288c1001a0bcc0009037013602a400785e3002e118490a803500c606a401987d72726004c20893350bfe19dc07282c9097208c406191d509e6010c02a83051c1a17dc042948d1571005e000806526be00c414181252085003e04d8007003600bc8c640078136024400b87530002072c0078035000e199c169800d0bc6009414180330fae215401b9125089601d488c8521004213cc28b8523224209043388d0f094a084c08f4037801a08fa012c017006a001c0068fbb07d6023200bc019001f006c3338065001a003c00b8075004a00045aa9625074a10fc0ec8268804b019401b400f800e006c86b800d07d602445aa82f50991001e01a800f000e006c8c680198032026a003c00f2592003c048800105ea463400681cb09e60bcc90b866700ca0b4c03a936311321f5c01c8007084e3a140378076801f024400782f505e6072c00684f30ea640dc3338065004a030c30094f304e216246a58d551aee01c2012c09b0896199c03a80250bba1d4c000813f08d214e4048806505a6230437e8039243241149a58631050600cc01082d9010a1f5c28b85230eee1b7442a935d115213340fb88870e061ca201cc6670dfa026c00684f30002024403282d311820ac40598039011a0a0c2088085266208ecaf3934480730034000853900ca4fec16d8d551f860182012c667015a458a010d40327da0b6c2148578801f003c232809a8033199c012800f007200640108465109a4492010c025006a006c00b80828033000c01a801b002e003c00c8465267212e45824019800600e400d80190c1a009401a800f010a118c232912520864ce49af8411216608ec010935a807301d4428800e804b01943338035001a00949f483ed03da139c0354025804a178c01a800f27d2119401c8237020622e201cc01b002e01445a18036806b003401d8666804b006c3934017802e006e0128666802f199c0f680172aca0c0417d8223118603e41ec84ff036e061200ccd4b0082000c00c94430095006637e86cb0c46010403a8003018600d4a7980190036034c01b803d02b9009677a8025025a00aa01ac00301860b54a2187890c1100ae001831a804b3bd42f380031a9602b416a400f801e0114862400f804a003c850868b00a611ca007c02b1f561a2c86190a7004a41b42f1800f214200d432690c100721f7c3ee8831110a028c208800b2166)) (q (ReplayFast.packedGroup 2 0x15a002c0050186199c3008065002251b401385e700320032002c0110186019400386591e9e199c03a830328da004c2e785e7000a4f3c14180330fb61ff4066810700010016036800701ca0bcc15f800d000a4db2008d0051eee4042007c65703fe017a005c12500260182004c01f002100161278437000a) (q (ReplayFast.packedGroup 1 0x19401186590056003a003c0050a12142c03280230f12030c5b28007278e015c464800900ea005c25f83a10fca002a003c0050f12019462980551a96) (ReplayFast.packedGroup 0 0x338b4d00ca049433380ad000a1e243348007000a199c00180750002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32995 : (runProg 6 (evenMask 217) (s32995,get4 s32995 0) p32995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h28 h30 h32 h38 h76 h88 h90 h96 h98 h100 h102 h104 h108 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s32995 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3555,Z6817,(R u1 Z3 1)⟩,⟨(R u15 Z759 15),(R Z4420 u90 90),(R (R Z7432 u28 28) u118 118),(R u15 Z759 15)⟩,⟨Z1808,(R Z5111 u90 90),Z1808,Z1808⟩,⟨(R u113 Z2624 113),(R Z6022 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z162,Z3767,(R (R Z6948 u30 30) u88 88),Z162⟩,⟨Z980,(R Z4733 u76 76),(R Z7593 u98 98),Z980⟩,⟨(R Z2025 u104 104),Z5299,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6226 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z365,Z4042,(R (R Z7121 u30 30) u104 104),Z365⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z4819 u90 90),(R (R Z7730 u30 30) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u108 Z2225 108),Z5435,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3124,(R Z6462 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4216 u100 100),Z7264,(R (R Z590 u28 28) u44 44)⟩,⟨Z1389,(R Z4940 u76 76),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5768 u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6666 u118 118),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,(R Z6840 u98 98),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4484,(R (R Z7491 u88 88) u98 98),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1840 u44 44),Z5200,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u120 Z2680 120),(R Z6075 u104 104),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u1 Z212 1),Z3847,(R (R Z6985 u30 30) u104 104),(R u1 Z212 1)⟩,⟨(R Z1018 u88 88),Z4752,(R (R Z7642 u28 28) u30 30),(R Z1018 u88 88)⟩,⟨Z2084,Z5322,Z2084,Z2084⟩,⟨Z2997,Z6290,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4082 u76 76) u100 100),(R Z7152 u104 104),(R u1 Z414 1)⟩,⟨(R u32 Z1184 32),(R Z4860 u100 100),(R (R Z7753 u98 98) u104 104),(R u32 Z1184 32)⟩,⟨Z2321,Z5483,Z2321,Z2321⟩,⟨Z3188,(R (R Z6526 u30 30) u118 118),Z3188,Z3188⟩⟩,⟨⟨Z669,(R Z4276 u100 100),(R Z7311 u88 88),Z669⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z4964 u76 76),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R Z2504 u104 104),Z5821,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3357,(R Z6717 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R Z6866 u104 104),(R u1 Z45 1)⟩,⟨Z903,(R Z4582 u100 100),(R (R Z7523 u88 88) u98 98),Z903⟩,⟨(R u38 Z1925 38),Z5221,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u38 Z2761 38),(R Z6122 u28 28),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z268,Z3879,(R Z7019 u104 104),Z268⟩,⟨Z1052,(R Z4774 u100 100),(R Z7663 u28 28),Z1052⟩,⟨Z2134,Z5359,Z2134,Z2134⟩,⟨(R u63 Z3031 63),Z6346,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z470,Z4129,Z7201,Z470⟩,⟨Z1261,Z4888,Z7793,Z1261⟩,⟨(R u38 Z2353 38),Z5504,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3226,(R (R Z6563 u98 98) u118 118),Z3226,Z3226⟩⟩,⟨⟨Z712,Z4324,(R Z7356 u98 98),Z712⟩,⟨Z1546,(R Z5050 u76 76),Z1546,Z1546⟩,⟨(R u113 Z2534 113),Z5879,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3439,(R Z6746 u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R Z6899 u118 118),(R u65 Z118 65)⟩,⟨Z941,Z4668,(R (R Z7549 u88 88) u104 104),Z941⟩,⟨(R u38 Z1941 38),(R Z5269 u100 100),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2852 127),Z6166,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3994 u90 90),(R (R Z7084 u30 30) u88 88),(R u15 Z309 15)⟩,⟨Z1088,Z4798,(R (R (R Z7695 u30 30) u98 98) u118 118),Z1088⟩,⟨Z2169,Z5408,Z2169,Z2169⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6406 u30 30),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z512,Z4174,(R Z7229 u28 28),Z512⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4917 u76 76),(R Z7831 u104 104),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2377,(R Z5579 u90 90),Z2377,Z2377⟩,⟨(R u127 Z3251 127),Z6619,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4374 u90 90),(R Z7393 u118 118),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5078 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),Z5971,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,(R Z6779 u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R Z6821 u28 28),(R u1 Z8 1)⟩,⟨(R u15 Z763 15),Z4444,(R Z7443 u30 30),(R u15 Z763 15)⟩,⟨(R Z1814 u100 100),(R Z5153 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2635 113),Z6031,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z179,Z3793,(R (R Z6957 u88 88) u118 118),Z179⟩,⟨Z989,(R (R Z4737 u76 76) u90 90),Z7604,Z989⟩,⟨(R u38 Z2031 38),Z5305,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2961,(R Z6246 u28 28),Z2961,Z2961⟩⟩,⟨⟨Z375,(R Z4052 u76 76),(R (R Z7130 u98 98) u104 104),Z375⟩,⟨Z1142,(R Z4825 u90 90),(R Z7738 u98 98),Z1142⟩,⟨(R u108 Z2274 108),Z5441,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3140 63),(R Z6478 u28 28),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4232,(R Z7274 u104 104),(R u15 Z622 15)⟩,⟨Z1429,(R Z4946 u76 76),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5774 u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R u120 Z3295 120) 127),Z6691,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z6845 u98 98),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4496,(R (R Z7503 u28 28) u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1873 38),Z5204,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2697 u100 100),Z6090,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R Z6997 u98 98),(R u65 Z226 65)⟩,⟨(R Z1022 u88 88),(R Z4758 u100 100),(R (R Z7646 u28 28) u98 98),(R Z1022 u88 88)⟩,⟨Z2107,(R (R Z5330 u90 90) u100 100),Z2107,Z2107⟩,⟨Z3008,(R Z6306 u30 30),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z426 1),(R Z4094 u76 76),(R Z7168 u118 118),(R u1 Z426 1)⟩,⟨(R u32 Z1190 32),(R Z4864 u100 100),(R (R Z7764 u98 98) u118 118),(R u32 Z1190 32)⟩,⟨Z2330,Z5488,Z2330,Z2330⟩,⟨(R Z3200 u30 30),(R Z6535 u98 98),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z695 u30 30),Z4292,(R Z7319 u88 88),(R Z695 u30 30)⟩,⟨Z1480,(R Z4983 u76 76),Z1480,Z1480⟩,⟨(R u49 Z2515 49),Z5827,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,Z6723,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,(R Z6872 u118 118),(R u65 Z66 65)⟩,⟨(R Z914 u90 90),Z4624,(R (R Z7528 u88 88) u98 98),(R Z914 u90 90)⟩,⟨(R u38 Z1929 38),(R Z5227 u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2775 u56 56),Z6134,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z284,Z3885,(R Z7032 u118 118),Z284⟩,⟨Z1070,Z4779,(R (R (R Z7671 u28 28) u104 104) u118 118),Z1070⟩,⟨Z2143,(R Z5378 u100 100),Z2143,Z2143⟩,⟨(R u127 Z3050 127),(R (R Z6359 u30 30) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z475,(R Z4134 u90 90),(R Z7206 u88 88),Z475⟩,⟨Z1280,Z4893,(R (R Z7801 u104 104) u118 118),Z1280⟩,⟨Z2358,(R Z5525 u90 90),Z2358,Z2358⟩,⟨(R u63 Z3232 63),(R Z6574 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z716,Z4340,(R Z7361 u98 98),Z716⟩,⟨(R Z1550 u96 96),Z5058,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2538 113),(R Z5907 u28 28),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3454,Z6751,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,(R Z6906 u30 30),(R u65 Z129 65)⟩,⟨Z961,Z4680,(R Z7556 u88 88),Z961⟩,⟨(R u38 Z1946 38),(R Z5273 u100 100),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u120 (R (R (R Z2909 u88 88) u104 104) u118 118) 120),Z6182,(R u120 (R (R (R Z2909 u88 88) u104 104) u118 118) 120),(R u120 (R (R (R Z2909 u88 88) u104 104) u118 118) 120)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4010 u100 100),(R Z7091 u88 88),(R u79 Z328 79)⟩,⟨(R Z1097 u30 30),(R Z4803 u100 100),(R (R Z7703 u30 30) u118 118),(R Z1097 u30 30)⟩,⟨(R u108 Z2178 108),Z5417,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3106,(R Z6422 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z519 15),Z4188,(R Z7237 u28 28),(R u15 Z519 15)⟩,⟨Z1357,(R Z4922 u76 76),(R Z7851 u118 118),Z1357⟩,⟨Z2384,(R Z5586 u90 90),Z2384,Z2384⟩,⟨(R u127 Z3256 127),(R Z6630 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4392 u90 90),(R (R Z7399 u28 28) u88 88),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5083,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2576 113),(R Z5983 u28 28),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3505,(R (R Z6794 u28 28) u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R (R Z6827 u28 28) u118 118),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),Z4452,(R (R Z7451 u98 98) u118 118),(R u15 Z767 15)⟩,⟨Z1822,Z5168,Z1822,Z1822⟩,⟨Z2667,Z6050,Z2667,Z2667⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3813,(R (R Z6971 u28 28) u30 30),(R (R Z191 u76 76) u100 100)⟩,⟨Z1004,(R Z4743 u76 76),(R Z7628 u118 118),Z1004⟩,⟨Z2037,Z5312,Z2037,Z2037⟩,⟨Z2978,(R Z6255 u98 98),Z2978,Z2978⟩⟩,⟨⟨Z390,(R Z4060 u76 76),(R Z7136 u98 98),Z390⟩,⟨(R Z1155 u31 31),Z4832,(R Z7742 u98 98),(R Z1155 u31 31)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z5465 u100 100),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3154 127),(R Z6490 u28 28),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4254,(R Z7288 u118 118),(R u79 Z646 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z4951 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2454,(R Z5779 u100 100),Z2454,Z2454⟩,⟨Z3318,(R Z6702 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R Z6849 u104 104),(R u1 Z37 1)⟩,⟨Z875,(R Z4558 u100 100),(R (R Z7511 u28 28) u88 88),Z875⟩,⟨Z1897,Z5209,Z1897,Z1897⟩,⟨(R u49 Z2707 49),Z6098,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3864,Z7005,(R u65 Z237 65)⟩,⟨Z1031,Z4764,(R (R Z7651 u28 28) u98 98),Z1031⟩,⟨Z2112,(R Z5336 u90 90),Z2112,Z2112⟩,⟨(R Z3015 u90 90),Z6318,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4104 u76 76),(R Z7177 u30 30),(R u65 Z441 65)⟩,⟨(R Z1205 u56 56),Z4877,(R Z7769 u104 104),(R Z1205 u56 56)⟩,⟨Z2343,Z5493,Z2343,Z2343⟩,⟨Z3210,(R (R Z6543 u98 98) u104 104),Z3210,Z3210⟩⟩,⟨⟨Z703,Z4306,(R (R Z7333 u28 28) u98 98),Z703⟩,⟨Z1494,(R (R Z5015 u76 76) u100 100),Z1494,Z1494⟩,⟨(R u113 Z2526 113),Z5834,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,(R Z6729 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3688,(R Z6881 u118 118),Z88⟩,⟨Z924,Z4636,(R Z7535 u88 88),Z924⟩,⟨(R u38 Z1933 38),(R Z5231 u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2829 u56 56),(R Z6143 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z294,(R Z3976 u76 76),(R Z7041 u28 28),Z294⟩,⟨Z1075,Z4784,(R (R Z7683 u28 28) u118 118),Z1075⟩,⟨Z2153,Z5393,Z2153,Z2153⟩,⟨(R u127 Z3061 127),(R (R Z6375 u88 88) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z492,Z4142,(R (R Z7213 u88 88) u118 118),Z492⟩,⟨(R Z1286 u90 90),Z4899,Z7807,(R Z1286 u90 90)⟩,⟨(R u38 Z2362 38),(R (R Z5544 u90 90) u100 100),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3237 63),Z6591,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z720,Z4350,(R Z7375 u118 118),Z720⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5066,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),(R Z5947 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3463,Z6763,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z149,Z3758,Z6916,Z149⟩,⟨Z967,Z4696,(R (R Z7566 u88 88) u118 118),Z967⟩,⟨Z1978,Z5288,Z1978,Z1978⟩,⟨(R u49 Z2920 49),(R Z6195 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4022,Z7098,(R u79 Z340 79)⟩,⟨Z1108,Z4808,(R Z7711 u30 30),Z1108⟩,⟨(R Z2211 u44 44),(R Z5423 u90 90),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3111 108),Z6435,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4192,(R (R Z7246 u30 30) u118 118),(R u79 Z555 79)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z4931 u76 76),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2393,Z5626,Z2393,Z2393⟩,⟨(R u127 Z3261 127),(R Z6643 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4400 u90 90),(R (R Z7404 u88 88) u104 104),(R u79 Z747 79)⟩,⟨Z1765,(R Z5092 u100 100),Z1765,Z1765⟩,⟨(R u49 Z2597 49),(R Z5991 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3528,(R (R Z6799 u88 88) u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R (R Z6832 u30 30) u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z793 79),Z4466,(R Z7473 u104 104),(R u79 Z793 79)⟩,⟨Z1830,Z5193,Z1830,Z1830⟩,⟨Z2671,(R Z6063 u98 98),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z200 1),Z3820,(R (R Z6975 u28 28) u104 104),(R u1 Z200 1)⟩,⟨Z1011,(R Z4747 u76 76),(R (R Z7635 u28 28) u30 30),Z1011⟩,⟨(R u38 Z2045 38),(R Z5317 u100 100),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2989,Z6278,Z2989,Z2989⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4068 u76 76) u90 90),(R Z7145 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1177 u88 88),(R Z4839 u100 100),(R (R Z7748 u98 98) u104 104),(R Z1177 u88 88)⟩,⟨Z2300,(R Z5469 u100 100),Z2300,Z2300⟩,⟨(R u127 Z3165 127),(R (R Z6507 u30 30) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4262,(R Z7307 u88 88),(R u79 Z657 79)⟩,⟨Z1464,(R (R Z4956 u76 76) u100 100),Z1464,Z1464⟩,⟨Z2478,(R Z5788 u100 100),Z2478,Z2478⟩,⟨Z3325,(R Z6711 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R Z6856 u104 104),(R u1 Z41 1)⟩,⟨Z887,(R Z4568 u100 100),(R (R Z7519 u30 30) u88 88),Z887⟩,⟨(R Z1919 u102 102),Z5215,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2743 113),Z6110,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z261,Z3874,(R Z7014 u118 118),Z261⟩,⟨Z1045,Z4769,(R Z7657 u28 28),Z1045⟩,⟨Z2125,Z5344,Z2125,Z2125⟩,⟨(R u63 Z3019 63),Z6334,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4116 u76 76),(R Z7190 u28 28),(R u65 Z450 65)⟩,⟨Z1248,Z4883,(R (R Z7780 u104 104) u118 118),Z1248⟩,⟨Z2348,Z5498,Z2348,Z2348⟩,⟨Z3219,(R Z6555 u98 98),Z3219,Z3219⟩⟩,⟨⟨Z708,(R Z4315 u90 90),(R Z7345 u30 30),Z708⟩,⟨Z1499,(R Z5031 u76 76),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z5864,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3433,Z6739,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,(R Z6891 u98 98),(R u1 Z104 1)⟩,⟨Z935,Z4648,(R Z7542 u88 88),Z935⟩,⟨(R u38 Z1937 38),Z5243,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6158,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R Z298 u102 102),Z3984,(R Z7057 u30 30),(R Z298 u102 102)⟩,⟨Z1080,Z4792,(R (R Z7689 u30 30) u98 98),Z1080⟩,⟨(R u108 Z2163 108),Z5401,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3071,(R (R Z6394 u88 88) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4164,Z7218,(R (R Z508 u76 76) u90 90)⟩,⟨Z1298,(R Z4905 u76 76),(R Z7819 u104 104),Z1298⟩,⟨(R u38 Z2366 38),(R Z5562 u90 90),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6603 u104 104),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4364,(R (R Z7381 u104 104) u118 118),(R u15 Z726 15)⟩,⟨(R u32 (R (R Z1630 u30 30) u31 31) 32),Z5071,(R u32 (R (R Z1630 u30 30) u31 31) 32),(R u32 (R (R Z1630 u30 30) u31 31) 32)⟩,⟨(R u49 Z2546 49),Z5962,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3489,Z6771,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z158,Z3762,(R Z6932 u88 88),Z158⟩,⟨Z973,Z4716,(R Z7574 u28 28),Z973⟩,⟨Z2015,Z5294,Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R Z6207 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4030,(R (R Z7111 u28 28) u104 104),(R u79 Z346 79)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z4813 u90 90),(R (R Z7717 u30 30) u104 104),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 Z2218 108),(R Z5427 u90 90),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3115,(R (R Z6450 u28 28) u30 30),Z3115,Z3115⟩⟩,⟨⟨(R Z586 u28 28),Z4204,(R (R Z7255 u98 98) u118 118),(R Z586 u28 28)⟩,⟨Z1371,(R Z4936 u76 76),Z1371,Z1371⟩,⟨(R Z2398 u102 102),(R Z5761 u100 100),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3267 63),(R Z6651 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4408 u90 90),(R (R Z7424 u28 28) u98 98),(R u79 Z751 79)⟩,⟨Z1787,Z5098,Z1787,Z1787⟩,⟨(R u49 Z2610 49),(R Z6003 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3539,(R (R Z6804 u88 88) u118 118),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R (R Z6818 u28 28) u30 30),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),(R Z4432 u100 100),(R Z7436 u30 30),(R u15 Z760 15)⟩,⟨Z1809,(R Z5113 u90 90),Z1809,Z1809⟩,⟨(R u113 Z2632 113),(R Z6023 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z164,Z3771,(R (R Z6949 u88 88) u98 98),Z164⟩,⟨Z982,(R Z4734 u76 76),(R (R Z7595 u98 98) u118 118),Z982⟩,⟨(R Z2027 u104 104),Z5301,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6227 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z366,Z4044,(R (R Z7126 u30 30) u118 118),Z366⟩,⟨Z1129,(R Z4820 u90 90),(R (R Z7732 u30 30) u118 118),Z1129⟩,⟨Z2241,Z5436,Z2241,Z2241⟩,⟨(R u63 Z3125 63),(R (R Z6466 u28 28) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4222,(R Z7265 u104 104),(R (R Z591 u28 28) u44 44)⟩,⟨Z1390,(R (R Z4942 u76 76) u100 100),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5769 u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),(R Z6667 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,(R (R Z6841 u98 98) u104 104),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4488,(R (R Z7494 u88 88) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1843 u44 44),Z5201,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u120 Z2684 120),Z6078,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u1 Z213 1),Z3848,(R (R Z6990 u30 30) u118 118),(R u1 Z213 1)⟩,⟨(R Z1019 u88 88),Z4753,(R (R Z7643 u28 28) u98 98),(R Z1019 u88 88)⟩,⟨Z2099,Z5323,Z2099,Z2099⟩,⟨Z3002,(R Z6294 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4084 u76 76) u100 100),(R Z7154 u104 104),(R u1 Z415 1)⟩,⟨Z1185,(R Z4861 u100 100),(R Z7755 u98 98),Z1185⟩,⟨Z2326,Z5484,Z2326,Z2326⟩,⟨Z3194,(R (R Z6527 u30 30) u118 118),Z3194,Z3194⟩⟩,⟨⟨Z671,Z4282,(R (R Z7313 u88 88) u104 104),Z671⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z4965 u76 76),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u49 Z2509 49),Z5823,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,(R Z6719 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,(R (R Z6867 u104 104) u118 118),(R u65 Z62 65)⟩,⟨(R Z911 u90 90),(R Z4584 u100 100),(R (R (R Z7524 u88 88) u98 98) u104 104),(R Z911 u90 90)⟩,⟨(R u38 Z1926 38),(R Z5222 u90 90),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2762,(R Z6126 u30 30),Z2762,Z2762⟩⟩,⟨⟨Z275,Z3880,(R (R Z7020 u104 104) u118 118),Z275⟩,⟨Z1053,Z4776,(R (R Z7665 u28 28) u118 118),Z1053⟩,⟨Z2135,(R Z5374 u100 100),Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R Z6350 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z471,Z4130,(R (R Z7203 u28 28) u88 88),Z471⟩,⟨Z1273,Z4889,Z7795,Z1273⟩,⟨Z2355,Z5505,Z2355,Z2355⟩,⟨(R Z3227 u118 118),(R Z6566 u98 98),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z713,(R Z4330 u100 100),(R Z7358 u98 98),Z713⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5052 u76 76),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2535 113),Z5883,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3446,Z6747,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,Z6902,(R u65 Z126 65)⟩,⟨Z948,Z4672,(R (R (R Z7550 u88 88) u104 104) u118 118),Z948⟩,⟨(R u38 Z1942 38),(R Z5270 u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u120 (R (R Z2906 u104 104) u118 118) 120),Z6170,(R u120 (R (R Z2906 u104 104) u118 118) 120),(R u120 (R (R Z2906 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3996 u90 90),(R (R Z7085 u88 88) u98 98),(R u15 Z315 15)⟩,⟨Z1089,(R Z4799 u90 90),(R (R Z7696 u30 30) u98 98),Z1089⟩,⟨Z2172,Z5410,Z2172,Z2172⟩,⟨Z3099,(R Z6410 u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z513 15),Z4176,(R (R Z7231 u28 28) u104 104),(R u15 Z513 15)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4919 u76 76),(R (R Z7832 u104 104) u118 118),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2378,(R Z5580 u90 90),Z2378,Z2378⟩,⟨(R u127 Z3252 127),(R Z6622 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4382 u90 90) u100 100),(R Z7395 u118 118),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5080,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),(R Z5975 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3498,(R Z6781 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R (R Z6822 u28 28) u104 104),(R u1 Z9 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4446,(R (R Z7446 u98 98) u104 104),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1815 u100 100),(R Z5155 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2636 113),Z6034,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3794,(R Z6959 u28 28),(R Z188 u76 76)⟩,⟨Z998,(R Z4738 u76 76),(R Z7614 u104 104),Z998⟩,⟨(R u38 Z2032 38),Z5306,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2965,(R Z6250 u30 30),Z2965,Z2965⟩⟩,⟨⟨Z377,(R Z4054 u76 76),(R Z7131 u98 98),Z377⟩,⟨Z1148,Z4826,(R (R Z7739 u98 98) u118 118),Z1148⟩,⟨(R u108 Z2280 108),Z5442,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3151 127),(R Z6482 u28 28),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4238,(R Z7275 u104 104),(R u15 Z634 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z4947 u76 76),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5775 u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3296 127),(R Z6694 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R (R Z6846 u98 98) u118 118),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4498,(R (R Z7504 u28 28) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1874 38),Z5206,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2700,Z6091,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R (R Z6999 u98 98) u118 118),(R u65 Z227 65)⟩,⟨Z1023,Z4760,(R (R Z7648 u28 28) u98 98),Z1023⟩,⟨Z2108,(R Z5333 u90 90),Z2108,Z2108⟩,⟨Z3012,(R Z6307 u30 30),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z434 65),(R Z4096 u76 76),(R Z7172 u118 118),(R u65 Z434 65)⟩,⟨(R u32 Z1193 32),(R Z4866 u100 100),(R Z7765 u98 98),(R u32 Z1193 32)⟩,⟨Z2338,Z5489,Z2338,Z2338⟩,⟨(R Z3201 u30 30),(R Z6538 u98 98),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z696 u30 30),Z4294,(R Z7321 u30 30),(R Z696 u30 30)⟩,⟨Z1481,(R Z4998 u76 76),Z1481,Z1481⟩,⟨(R u49 Z2518 49),Z5828,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3394,(R Z6724 u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3683,Z6873,(R u65 Z67 65)⟩,⟨(R Z915 u90 90),Z4626,(R (R (R Z7529 u88 88) u98 98) u118 118),(R Z915 u90 90)⟩,⟨(R u38 Z1930 38),(R Z5228 u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2806,Z6138,Z2806,Z2806⟩⟩,⟨⟨Z285,(R Z3919 u90 90),Z7033,Z285⟩,⟨Z1071,Z4780,(R (R Z7672 u28 28) u104 104),Z1071⟩,⟨Z2144,(R Z5380 u100 100),Z2144,Z2144⟩,⟨(R u127 Z3051 127),(R (R Z6362 u88 88) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z478,(R Z4136 u90 90),(R (R Z7208 u88 88) u104 104),Z478⟩,⟨(R Z1282 u90 90),Z4894,(R Z7802 u104 104),(R Z1282 u90 90)⟩,⟨(R u38 Z2359 38),(R Z5528 u90 90),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3233 63),(R Z6575 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z717,Z4342,Z7367,Z717⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5059 u90 90),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2539 113),(R Z5915 u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3456,(R Z6752 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R Z6907 u98 98),(R u65 Z130 65)⟩,⟨Z964,Z4688,(R (R Z7562 u88 88) u118 118),Z964⟩,⟨(R u38 Z1948 38),(R Z5275 u100 100),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u120 (R (R Z2910 u88 88) u104 104) 120),(R Z6186 u28 28),(R u120 (R (R Z2910 u88 88) u104 104) 120),(R u120 (R (R Z2910 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4012 u100 100),(R Z7094 u88 88),(R u79 Z331 79)⟩,⟨(R Z1098 u30 30),Z4805,(R (R Z7705 u30 30) u104 104),(R Z1098 u30 30)⟩,⟨Z2181,(R Z5418 u90 90),Z2181,Z2181⟩,⟨(R u108 Z3107 108),(R Z6423 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4189,(R (R Z7238 u30 30) u98 98),(R u15 Z531 15)⟩,⟨Z1361,(R (R Z4923 u76 76) u90 90),Z1361,Z1361⟩,⟨Z2386,Z5591,Z2386,Z2386⟩,⟨(R u127 Z3257 127),(R Z6631 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4394 u90 90),(R (R Z7400 u30 30) u88 88),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5084,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z5986 u30 30),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3506,(R (R Z6795 u30 30) u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z6828 u28 28),(R u65 Z21 65)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4454,Z7457,(R u32 (R u15 Z768 15) 32)⟩,⟨Z1824,Z5170,Z1824,Z1824⟩,⟨(R Z2668 u56 56),(R Z6054 u28 28),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3814,(R (R Z6972 u28 28) u98 98),(R (R Z192 u76 76) u100 100)⟩,⟨Z1005,(R Z4744 u76 76),(R Z7632 u118 118),Z1005⟩,⟨Z2039,(R Z5313 u90 90),Z2039,Z2039⟩,⟨Z2981,(R Z6267 u104 104),Z2981,Z2981⟩⟩,⟨⟨(R Z400 u88 88),(R Z4062 u76 76),(R Z7138 u104 104),(R Z400 u88 88)⟩,⟨Z1167,Z4834,(R Z7744 u98 98),Z1167⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z5466 u100 100),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3162 127),(R (R Z6494 u30 30) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4256,(R Z7292 u118 118),(R u79 Z647 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z4952 u76 76) u90 90),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2475 u44 44),(R Z5781 u100 100),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3320,(R Z6703 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,Z6850,(R u1 Z38 1)⟩,⟨Z877,(R Z4560 u100 100),(R (R (R Z7512 u30 30) u88 88) u98 98),Z877⟩,⟨Z1911,Z5210,Z1911,Z1911⟩,⟨(R u49 Z2719 49),Z6102,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3866,(R Z7009 u104 104),(R u65 Z238 65)⟩,⟨Z1032,Z4766,(R Z7652 u28 28),Z1032⟩,⟨Z2113,(R Z5338 u90 90),Z2113,Z2113⟩,⟨(R Z3016 u90 90),(R Z6322 u104 104),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4106 u76 76),(R Z7181 u104 104),(R u65 Z446 65)⟩,⟨Z1235,Z4879,Z7772,Z1235⟩,⟨Z2344,Z5494,Z2344,Z2344⟩,⟨Z3213,(R Z6546 u98 98),Z3213,Z3213⟩⟩,⟨⟨Z705,Z4308,(R Z7334 u28 28),Z705⟩,⟨Z1495,(R (R Z5017 u76 76) u100 100),Z1495,Z1495⟩,⟨(R u113 Z2527 113),Z5837,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,Z6731,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,(R Z6883 u118 118),(R u1 Z89 1)⟩,⟨Z925,Z4642,(R Z7536 u88 88),Z925⟩,⟨(R u38 Z1934 38),(R Z5233 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6146,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3978,(R Z7043 u98 98),(R Z295 u102 102)⟩,⟨Z1076,(R Z4785 u90 90),(R Z7684 u28 28),Z1076⟩,⟨Z2154,Z5395,Z2154,Z2154⟩,⟨(R u127 Z3062 127),(R Z6378 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z503,Z4144,(R Z7214 u88 88),Z503⟩,⟨Z1287,Z4900,(R Z7813 u118 118),Z1287⟩,⟨(R u38 Z2363 38),(R (R Z5547 u90 90) u100 100),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3238 63),(R Z6594 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z721,Z4354,Z7376,Z721⟩,⟨(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),Z5067,(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32)⟩,⟨(R u49 Z2543 49),Z5954,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,(R Z6765 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z150,Z3759,(R Z6918 u88 88),Z150⟩,⟨Z969,Z4704,(R (R Z7567 u28 28) u30 30),Z969⟩,⟨Z1999,Z5290,Z1999,Z1999⟩,⟨(R u49 Z2921 49),Z6198,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4024,(R Z7100 u104 104),(R u79 Z341 79)⟩,⟨Z1110,Z4809,(R (R Z7714 u30 30) u104 104),Z1110⟩,⟨(R Z2212 u44 44),(R Z5424 u90 90),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3112,Z6438,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z556 79),Z4194,(R Z7249 u98 98),(R u79 Z556 79)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z4932 u76 76),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2395 u102 102),Z5630,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3263 127),(R (R Z6646 u104 104) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4402 u90 90),(R Z7407 u88 88),(R u79 Z748 79)⟩,⟨Z1770,Z5094,Z1770,Z1770⟩,⟨(R u49 Z2598 49),Z5994,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3531,(R Z6800 u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z6836 u30 30),(R u65 Z25 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4468,(R Z7484 u118 118),(R (R Z810 u76 76) u96 96)⟩,⟨Z1831,Z5195,Z1831,Z1831⟩,⟨(R Z2672 u56 56),Z6067,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u1 Z201 1),Z3823,(R Z6978 u28 28),(R u1 Z201 1)⟩,⟨Z1012,(R Z4749 u76 76),(R (R (R Z7636 u28 28) u30 30) u104 104),Z1012⟩,⟨Z2048,Z5319,Z2048,Z2048⟩,⟨Z2990,Z6282,Z2990,Z2990⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4070 u76 76),Z7146,(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1179 u88 88),Z4843,(R (R Z7750 u98 98) u104 104),(R Z1179 u88 88)⟩,⟨Z2304,(R Z5471 u100 100),Z2304,Z2304⟩,⟨(R u127 Z3166 127),(R Z6510 u30 30),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4264,(R (R Z7308 u28 28) u88 88),(R u79 Z658 79)⟩,⟨Z1465,(R Z4958 u76 76),Z1465,Z1465⟩,⟨(R Z2479 u44 44),Z5817,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3328,Z6713,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,Z6859,(R u1 Z42 1)⟩,⟨Z888,(R Z4572 u100 100),(R (R (R Z7520 u30 30) u88 88) u118 118),Z888⟩,⟨(R Z1920 u102 102),Z5216,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2744 113),(R Z6114 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3875,Z7015,(R u38 Z262 38)⟩,⟨Z1046,(R Z4770 u90 90),(R (R Z7658 u28 28) u118 118),Z1046⟩,⟨Z2130,Z5345,Z2130,Z2130⟩,⟨(R u63 Z3023 63),Z6339,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4120 u76 76),(R Z7191 u30 30),(R u65 Z452 65)⟩,⟨Z1254,Z4884,(R Z7781 u104 104),Z1254⟩,⟨(R u38 Z2350 38),Z5499,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3222,(R Z6558 u98 98),Z3222,Z3222⟩⟩,⟨⟨Z709,(R Z4316 u90 90),(R (R Z7351 u30 30) u118 118),Z709⟩,⟨Z1534,(R Z5032 u76 76),Z1534,Z1534⟩,⟨(R u113 Z2531 113),Z5868,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,(R Z6741 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3704,Z6893,(R u65 Z115 65)⟩,⟨Z938,Z4652,(R (R Z7544 u88 88) u118 118),Z938⟩,⟨(R u38 Z1938 38),(R Z5248 u100 100),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2846 127),Z6159,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z299 u102 102),Z3986,(R Z7071 u30 30),(R Z299 u102 102)⟩,⟨Z1082,Z4793,(R (R (R Z7690 u30 30) u98 98) u104 104),Z1082⟩,⟨(R u108 Z2165 108),Z5402,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z6395 u88 88) u118 118),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4168,(R Z7220 u104 104),(R (R Z509 u76 76) u90 90)⟩,⟨Z1308,(R Z4906 u76 76),(R (R Z7821 u104 104) u118 118),Z1308⟩,⟨Z2367,(R Z5564 u90 90),Z2367,Z2367⟩,⟨(R u127 Z3248 127),Z6607,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4366,Z7384,(R u15 Z727 15)⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),Z5072,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨(R u49 Z2547 49),Z5966,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3491,(R Z6772 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z159,Z3763,(R Z6935 u30 30),Z159⟩,⟨Z974,Z4718,(R (R Z7581 u30 30) u104 104),Z974⟩,⟨Z2016,Z5296,Z2016,Z2016⟩,⟨(R u113 Z2946 113),Z6210,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z349,Z4032,(R Z7112 u28 28),Z349⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z4814 u90 90),(R (R Z7721 u30 30) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u108 Z2219 108),(R Z5429 u90 90),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3116 108),(R (R Z6454 u28 28) u98 98),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z587 u44 44),Z4206,(R Z7256 u98 98),(R Z587 u44 44)⟩,⟨Z1375,(R Z4937 u76 76),Z1375,Z1375⟩,⟨(R Z2399 u102 102),(R Z5762 u100 100),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6658,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4414 u90 90),(R Z7425 u28 28),(R u79 Z754 79)⟩,⟨Z1788,Z5100,Z1788,Z1788⟩,⟨(R u113 Z2621 113),Z6006,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3542,(R Z6805 u88 88),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R (R Z6819 u28 28) u98 98),(R u1 Z5 1)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4438,(R (R Z7437 u30 30) u104 104),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1812 u100 100),(R Z5150 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2633 113),Z6026,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z165,Z3773,(R (R Z6952 u88 88) u104 104),Z165⟩,⟨Z983,(R Z4735 u76 76),(R Z7596 u98 98),Z983⟩,⟨(R Z2028 u104 104),Z5302,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),Z6230,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z369,Z4046,(R Z7127 u30 30),Z369⟩,⟨Z1130,(R Z4822 u90 90),(R (R Z7734 u98 98) u104 104),Z1130⟩,⟨(R u108 Z2269 108),Z5437,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3127 63),(R (R Z6467 u28 28) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,Z4224,Z7268,Z618⟩,⟨Z1392,(R Z4944 u76 76),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5772 u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u120 Z3292 120) 127),Z6670,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R Z6842 u98 98),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4490,(R (R (R Z7501 u28 28) u30 30) u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1844 u44 44),Z5202,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u120 Z2686 120),Z6079,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R Z6993 u98 98),(R u65 Z221 65)⟩,⟨Z1020,(R Z4754 u90 90),(R (R Z7644 u28 28) u98 98),Z1020⟩,⟨Z2104,Z5325,Z2104,Z2104⟩,⟨Z3003,Z6298,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z420 1),(R Z4090 u76 76),(R (R Z7156 u104 104) u118 118),(R u1 Z420 1)⟩,⟨(R u32 Z1187 32),(R Z4862 u100 100),(R (R Z7757 u98 98) u118 118),(R u32 Z1187 32)⟩,⟨Z2328,Z5486,Z2328,Z2328⟩,⟨Z3198,(R Z6530 u30 30),Z3198,Z3198⟩⟩,⟨⟨(R Z692 u30 30),Z4288,(R Z7317 u88 88),(R Z692 u30 30)⟩,⟨Z1478,(R (R (R Z4969 u76 76) u90 90) u100 100),Z1478,Z1478⟩,⟨(R u49 Z2511 49),Z5824,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3372,(R Z6720 u30 30),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R Z6868 u104 104),(R u65 Z63 65)⟩,⟨(R Z912 u90 90),(R Z4586 u100 100),(R (R Z7525 u88 88) u98 98),(R Z912 u90 90)⟩,⟨(R u38 Z1927 38),(R Z5223 u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 Z2770 38),(R Z6130 u98 98),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨Z276,Z3881,(R Z7021 u104 104),Z276⟩,⟨Z1057,Z4777,(R Z7666 u28 28),Z1057⟩,⟨Z2136,(R Z5375 u100 100),Z2136,Z2136⟩,⟨(R u127 Z3045 127),(R (R Z6354 u28 28) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,Z4131,(R (R Z7204 u30 30) u88 88),Z472⟩,⟨Z1274,Z4890,(R Z7797 u104 104),Z1274⟩,⟨(R u38 Z2356 38),Z5508,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3228 u118 118),(R Z6567 u98 98),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z714,(R Z4332 u100 100),(R Z7359 u98 98),Z714⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5053 u76 76),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2536 113),(R Z5899 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,Z6748,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R Z6903 u88 88),(R u65 Z127 65)⟩,⟨Z951,Z4676,(R (R Z7551 u88 88) u104 104),Z951⟩,⟨(R u38 Z1943 38),(R Z5271 u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u120 (R (R Z2907 u88 88) u118 118) 120),Z6174,(R u120 (R (R Z2907 u88 88) u118 118) 120),(R u120 (R (R Z2907 u88 88) u118 118) 120)⟩⟩,⟨⟨(R u15 Z318 15),Z3998,(R (R Z7088 u88 88) u104 104),(R u15 Z318 15)⟩,⟨Z1092,Z4800,(R (R Z7698 u30 30) u104 104),Z1092⟩,⟨(R u108 Z2174 108),Z5413,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u108 Z3100 108),Z6414,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z517 15),Z4184,(R Z7234 u28 28),(R u15 Z517 15)⟩,⟨Z1341,(R Z4920 u76 76),(R Z7838 u118 118),Z1341⟩,⟨Z2380,(R Z5582 u90 90),Z2380,Z2380⟩,⟨(R u127 Z3253 127),(R Z6623 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4384 u90 90) u100 100),Z7396,(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5081,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),Z5978,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3500,Z6789,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R Z6823 u28 28),(R u1 Z18 1)⟩,⟨(R u15 Z765 15),Z4448,(R Z7447 u98 98),(R u15 Z765 15)⟩,⟨Z1819,Z5166,Z1819,Z1819⟩,⟨Z2647,Z6042,Z2647,Z2647⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3800,(R Z6964 u104 104),(R (R Z189 u76 76) u100 100)⟩,⟨Z999,(R Z4739 u76 76),(R (R Z7616 u104 104) u118 118),Z999⟩,⟨(R u38 Z2034 38),Z5308,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2976,(R Z6251 u30 30),Z2976,Z2976⟩⟩,⟨⟨Z378,(R Z4056 u76 76),(R Z7133 u98 98),Z378⟩,⟨(R Z1153 u31 31),(R Z4828 u100 100),(R Z7740 u98 98),(R Z1153 u31 31)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5447,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3152 127),(R Z6483 u28 28),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z643,Z4240,(R (R Z7276 u104 104) u118 118),Z643⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z4948 u76 76),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5777 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z6695 u118 118),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z6847 u98 98),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),Z4500,(R (R (R Z7505 u28 28) u88 88) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1875 38),Z5207,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2701 49),(R Z6094 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R Z7000 u98 98),(R u65 Z232 65)⟩,⟨Z1025,Z4761,(R (R Z7649 u28 28) u98 98),Z1025⟩,⟨Z2109,(R Z5334 u90 90),Z2109,Z2109⟩,⟨(R Z3013 u90 90),(R Z6310 u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4098 u76 76),(R Z7174 u88 88),(R u65 Z437 65)⟩,⟨(R u32 Z1196 32),(R Z4867 u100 100),(R Z7767 u98 98),(R u32 Z1196 32)⟩,⟨Z2340,Z5490,Z2340,Z2340⟩,⟨(R Z3203 u30 30),(R Z6539 u98 98),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z697 u30 30),Z4298,Z7329,(R Z697 u30 30)⟩,⟨Z1482,(R (R Z5013 u76 76) u100 100),Z1482,Z1482⟩,⟨(R u49 Z2524 49),Z5830,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,Z6727,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,(R Z6879 u118 118),(R u65 Z69 65)⟩,⟨Z917,Z4628,(R (R Z7530 u88 88) u98 98),Z917⟩,⟨(R u38 Z1931 38),(R Z5229 u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2824 63),Z6139,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z287,(R Z3934 u100 100),(R Z7036 u118 118),Z287⟩,⟨Z1072,Z4782,(R Z7674 u28 28),Z1072⟩,⟨Z2145,(R Z5381 u100 100),Z2145,Z2145⟩,⟨(R u127 Z3056 127),(R (R Z6363 u88 88) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z483,Z4138,(R Z7211 u88 88),Z483⟩,⟨(R Z1283 u90 90),Z4896,Z7804,(R Z1283 u90 90)⟩,⟨Z2360,(R Z5530 u90 90),Z2360,Z2360⟩,⟨(R u63 Z3234 63),Z6578,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z718,Z4344,(R Z7370 u104 104),Z718⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5063 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),Z5931,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,(R Z6757 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3741,(R Z6910 u104 104),Z139⟩,⟨Z965,Z4692,(R Z7563 u88 88),Z965⟩,⟨(R u38 Z1950 38),(R Z5276 u100 100),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u120 (R (R (R Z2911 u88 88) u104 104) u118 118) 120),(R Z6190 u30 30),(R u120 (R (R (R Z2911 u88 88) u104 104) u118 118) 120),(R u120 (R (R (R Z2911 u88 88) u104 104) u118 118) 120)⟩⟩,⟨⟨(R u79 Z334 79),Z4018,(R Z7095 u28 28),(R u79 Z334 79)⟩,⟨(R Z1100 u30 30),Z4806,(R Z7708 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2187 u98 98),(R Z5419 u90 90),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3108,Z6426,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z550 79),Z4190,(R Z7240 u30 30),(R u79 Z550 79)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z4927 u76 76) u100 100),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2387,(R Z5611 u100 100),Z2387,Z2387⟩,⟨(R u127 Z3259 127),(R Z6639 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4396 u90 90),(R (R Z7401 u88 88) u98 98),(R u79 Z744 79)⟩,⟨(R u38 Z1723 38),Z5086,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2594,(R Z5987 u30 30),Z2594,Z2594⟩,⟨Z3517,(R (R Z6796 u88 88) u98 98),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R (R Z6829 u30 30) u98 98),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),Z4456,(R Z7470 u104 104),(R u79 Z786 79)⟩,⟨Z1825,Z5186,Z1825,Z1825⟩,⟨(R Z2669 u56 56),(R Z6059 u30 30),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3816,(R Z6973 u28 28),(R (R Z193 u76 76) u100 100)⟩,⟨Z1006,(R Z4745 u76 76),(R (R (R Z7633 u28 28) u30 30) u98 98),Z1006⟩,⟨(R u38 Z2041 38),Z5314,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2984,Z6270,Z2984,Z2984⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4064 u76 76),Z7141,(R (R Z402 u88 88) u104 104)⟩,⟨Z1168,Z4836,(R (R Z7746 u98 98) u118 118),Z1168⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5467 u100 100),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3163 127),(R (R Z6495 u30 30) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4258 u90 90),(R Z7293 u88 88),(R u79 Z648 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z4953 u76 76),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R Z2476 u44 44),(R Z5784 u100 100),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3323,Z6706,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,Z6852,(R u1 Z39 1)⟩,⟨Z885,(R Z4564 u100 100),(R (R Z7514 u30 30) u88 88),Z885⟩,⟨Z1912,(R Z5212 u100 100),Z1912,Z1912⟩,⟨(R u113 Z2738 113),Z6106,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,Z7010,(R u65 Z239 65)⟩,⟨Z1037,Z4767,(R (R Z7653 u28 28) u104 104),Z1037⟩,⟨Z2115,(R Z5339 u90 90),Z2115,Z2115⟩,⟨(R Z3017 u90 90),Z6326,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4108 u76 76),Z7185,(R u65 Z447 65)⟩,⟨Z1236,Z4881,(R Z7778 u104 104),Z1236⟩,⟨Z2345,Z5495,Z2345,Z2345⟩,⟨Z3215,(R Z6547 u98 98),Z3215,Z3215⟩⟩,⟨⟨Z706,Z4310,(R (R Z7336 u28 28) u104 104),Z706⟩,⟨Z1496,(R (R Z5019 u76 76) u100 100),Z1496,Z1496⟩,⟨(R u113 Z2528 113),Z5843,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,Z6735,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3697,Z6884,(R u1 Z91 1)⟩,⟨Z926,Z4644,(R (R Z7537 u88 88) u118 118),Z926⟩,⟨(R u38 Z1935 38),(R Z5234 u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6147,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R Z296 u102 102),Z3980,Z7044,(R Z296 u102 102)⟩,⟨Z1077,(R Z4789 u100 100),(R (R Z7687 u28 28) u118 118),Z1077⟩,⟨Z2155,Z5398,Z2155,Z2155⟩,⟨(R u127 Z3063 127),(R Z6379 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4152 u100 100),(R Z7215 u28 28),(R (R Z506 u76 76) u90 90)⟩,⟨Z1296,Z4903,Z7814,Z1296⟩,⟨Z2364,(R (R Z5549 u90 90) u100 100),Z2364,Z2364⟩,⟨(R u63 Z3241 63),(R Z6595 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z722,Z4356,(R Z7379 u104 104),Z722⟩,⟨(R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32),Z5068,(R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32),(R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32)⟩,⟨(R u49 Z2544 49),Z5958,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,(R Z6767 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z155,Z3760,(R Z6925 u104 104),Z155⟩,⟨Z970,Z4708,(R (R Z7568 u28 28) u98 98),Z970⟩,⟨Z2001,Z5292,Z2001,Z2001⟩,⟨(R u49 Z2932 49),Z6202,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4026,(R (R Z7107 u28 28) u30 30),(R u79 Z343 79)⟩,⟨Z1119,Z4811,(R (R Z7715 u30 30) u104 104),Z1119⟩,⟨(R Z2214 u44 44),(R Z5425 u90 90),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3113 108),(R Z6442 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4198 u90 90),(R (R Z7250 u98 98) u104 104),(R u79 Z557 79)⟩,⟨Z1369,(R Z4933 u76 76),Z1369,Z1369⟩,⟨(R Z2396 u102 102),Z5639,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3264,(R (R Z6647 u104 104) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z749 79),(R Z4404 u90 90),(R (R Z7409 u88 88) u118 118),(R u79 Z749 79)⟩,⟨Z1771,Z5095,Z1771,Z1771⟩,⟨(R u49 Z2607 49),Z5995,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3536,(R Z6802 u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R (R Z6837 u30 30) u118 118),(R u65 Z26 65)⟩,⟨Z811,(R Z4476 u100 100),(R (R Z7489 u28 28) u88 88),Z811⟩,⟨Z1834,Z5196,Z1834,Z1834⟩,⟨(R Z2673 u56 56),Z6070,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u1 Z206 1),Z3830,(R (R Z6980 u28 28) u118 118),(R u1 Z206 1)⟩,⟨Z1016,(R Z4750 u76 76),(R (R Z7640 u28 28) u30 30),Z1016⟩,⟨(R Z2055 u56 56),Z5320,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2992,Z6283,Z2992,Z2992⟩⟩,⟨⟨Z406,(R Z4072 u76 76),Z7148,Z406⟩,⟨(R Z1180 u88 88),Z4845,(R (R Z7751 u98 98) u104 104),(R Z1180 u88 88)⟩,⟨Z2318,(R Z5472 u100 100),Z2318,Z2318⟩,⟨Z3177,(R Z6518 u30 30),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),Z4266,(R (R Z7309 u30 30) u88 88),(R u79 Z659 79)⟩,⟨(R (R Z1468 u30 30) u31 31),(R Z4959 u76 76),(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,⟨(R u108 Z2492 108),Z5818,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3351,Z6714,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R Z6861 u118 118),(R u1 Z43 1)⟩,⟨Z889,(R Z4574 u100 100),(R (R Z7521 u30 30) u88 88),Z889⟩,⟨(R Z1922 u102 102),Z5218,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2745 113),(R Z6115 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3876,(R Z7016 u104 104),(R u38 Z263 38)⟩,⟨Z1048,Z4771,(R Z7659 u28 28),Z1048⟩,⟨Z2131,Z5348,Z2131,Z2131⟩,⟨(R u63 Z3024 63),(R Z6342 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,Z4122,(R Z7195 u104 104),Z455⟩,⟨Z1259,Z4885,Z7783,Z1259⟩,⟨Z2351,Z5501,Z2351,Z2351⟩,⟨(R Z3224 u118 118),(R Z6559 u98 98),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z710,Z4320,(R Z7352 u30 30),Z710⟩,⟨Z1535,(R Z5034 u76 76),Z1535,Z1535⟩,⟨(R u113 Z2532 113),Z5871,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3436,Z6742,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3706,(R Z6894 u104 104),(R u65 Z116 65)⟩,⟨Z939,Z4656,(R (R Z7546 u88 88) u104 104),Z939⟩,⟨(R u38 Z1939 38),Z5254,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2847 127),(R Z6162 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z3990,Z7074,Z300⟩,⟨Z1083,Z4795,(R (R Z7693 u30 30) u98 98),Z1083⟩,⟨(R u108 Z2166 108),Z5404,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6398 u88 88),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R Z510 u90 90),Z4170,(R (R Z7227 u28 28) u30 30),(R Z510 u90 90)⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R Z4911 u76 76) u100 100),(R Z7822 u104 104),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u38 Z2368 38),(R Z5570 u90 90),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3249 127),Z6614,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4368,Z7385,(R u15 Z730 15)⟩,⟨Z1659,Z5073,Z1659,Z1659⟩,⟨(R u49 Z2548 49),Z5967,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3493,Z6776,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z160,Z3764,(R Z6944 u118 118),Z160⟩,⟨Z976,Z4720,(R (R Z7586 u30 30) u118 118),Z976⟩,⟨Z2019,Z5297,Z2019,Z2019⟩,⟨(R u113 Z2947 113),Z6218,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,Z4034,(R (R Z7116 u28 28) u118 118),Z353⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z4816 u90 90) u100 100),(R Z7722 u30 30),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u108 Z2223 108),(R Z5430 u90 90),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3117 108),(R (R Z6455 u28 28) u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4208,(R Z7258 u104 104),(R (R Z588 u28 28) u44 44)⟩,⟨Z1381,(R (R Z4938 u76 76) u90 90),Z1381,Z1381⟩,⟨(R Z2400 u102 102),(R Z5764 u100 100),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3270 63),Z6662,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4416 u90 90),(R Z7426 u28 28),(R u79 Z757 79)⟩,⟨Z1789,Z5101,Z1789,Z1789⟩,⟨(R u113 Z2622 113),Z6014,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3547,(R Z6806 u28 28),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3561,(R Z6820 u28 28),(R u1 Z6 1)⟩,⟨(R u15 Z762 15),Z4440,(R (R Z7442 u30 30) u118 118),(R u15 Z762 15)⟩,⟨(R Z1813 u100 100),(R Z5151 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2634 113),Z6030,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z173,Z3774,(R Z6955 u88 88),Z173⟩,⟨Z986,(R Z4736 u76 76),Z7601,Z986⟩,⟨Z2029,Z5303,Z2029,Z2029⟩,⟨(R u113 Z2958 113),Z6242,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z372,Z4048,(R Z7129 u98 98),Z372⟩,⟨Z1141,(R Z4824 u90 90),(R Z7737 u98 98),Z1141⟩,⟨(R u108 Z2271 108),Z5439,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3128 63),(R Z6470 u28 28),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4228,(R Z7270 u118 118),(R u15 Z621 15)⟩,⟨Z1393,(R Z4945 u76 76),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5773 u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),Z6690,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R Z6844 u98 98),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4494,(R (R (R Z7502 u28 28) u88 88) u98 98),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,Z5203,Z1871,Z1871⟩,⟨(R u120 Z2691 120),Z6086,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R (R Z6994 u98 98) u104 104),(R u65 Z225 65)⟩,⟨(R Z1021 u88 88),Z4755,(R (R (R Z7645 u28 28) u98 98) u104 104),(R Z1021 u88 88)⟩,⟨Z2105,Z5326,Z2105,Z2105⟩,⟨Z3005,(R Z6302 u28 28),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z424 1),(R Z4092 u76 76),(R Z7157 u104 104),(R u1 Z424 1)⟩,⟨Z1188,(R Z4863 u100 100),(R Z7758 u98 98),Z1188⟩,⟨Z2329,Z5487,Z2329,Z2329⟩,⟨(R Z3199 u30 30),(R Z6534 u98 98),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z694 u30 30),Z4290,(R (R Z7318 u88 88) u118 118),(R Z694 u30 30)⟩,⟨Z1479,(R (R Z4977 u76 76) u90 90),Z1479,Z1479⟩,⟨(R u49 Z2514 49),Z5826,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,(R Z6721 u98 98),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,Z6870,(R u65 Z64 65)⟩,⟨Z913,(R Z4588 u100 100),(R (R Z7527 u88 88) u98 98),Z913⟩,⟨(R u38 Z1928 38),(R (R Z5225 u90 90) u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u38 Z2773 38),(R Z6131 u98 98),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z281,Z3882,(R Z7025 u118 118),Z281⟩,⟨Z1064,Z4778,(R (R Z7669 u28 28) u104 104),Z1064⟩,⟨Z2141,(R Z5376 u100 100),Z2141,Z2141⟩,⟨(R u127 Z3049 127),(R (R Z6358 u30 30) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z473,Z4132,(R (R Z7205 u88 88) u98 98),Z473⟩,⟨Z1277,Z4892,(R Z7799 u104 104),Z1277⟩,⟨(R u38 Z2357 38),(R Z5514 u90 90),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3229 u118 118),Z6570,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z715,Z4338,(R (R Z7360 u98 98) u118 118),Z715⟩,⟨(R (R Z1549 u90 90) u96 96),Z5057,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2537 113),Z5903,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R Z6750 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R Z6905 u28 28),(R u65 Z128 65)⟩,⟨Z960,Z4678,(R Z7553 u88 88),Z960⟩,⟨(R u38 Z1944 38),(R Z5272 u100 100),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u120 (R (R (R Z2908 u88 88) u104 104) u118 118) 120),(R Z6178 u88 88),(R u120 (R (R (R Z2908 u88 88) u104 104) u118 118) 120),(R u120 (R (R (R Z2908 u88 88) u104 104) u118 118) 120)⟩⟩,⟨⟨(R u15 Z320 15),Z4002,(R Z7089 u88 88),(R u15 Z320 15)⟩,⟨Z1095,Z4801,(R Z7702 u30 30),Z1095⟩,⟨(R u108 Z2175 108),Z5414,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3105 108),Z6418,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4186,(R (R Z7236 u28 28) u118 118),(R u15 Z518 15)⟩,⟨Z1356,(R Z4921 u76 76),(R Z7842 u118 118),Z1356⟩,⟨Z2381,(R Z5583 u90 90),Z2381,Z2381⟩,⟨(R u127 Z3254 127),Z6626,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4390 u90 90),(R Z7397 u118 118),(R (R u15 Z741 15) u31 31)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5082,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2571 113),(R Z5982 u28 28),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3501,(R Z6793 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R Z6826 u28 28),(R u65 Z19 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4450,(R Z7449 u98 98),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1821,Z5167,Z1821,Z1821⟩,⟨Z2661,(R Z6046 u88 88),Z2661,Z2661⟩⟩,⟨⟨(R Z190 u100 100),Z3810,(R Z6969 u118 118),(R Z190 u100 100)⟩,⟨Z1000,(R (R Z4741 u76 76) u100 100),(R Z7617 u104 104),Z1000⟩,⟨Z2035,Z5309,Z2035,Z2035⟩,⟨Z2977,(R Z6254 u98 98),Z2977,Z2977⟩⟩,⟨⟨Z380,(R Z4058 u76 76),(R (R Z7135 u98 98) u118 118),Z380⟩,⟨(R Z1154 u31 31),Z4831,(R (R Z7741 u98 98) u104 104),(R Z1154 u31 31)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5450,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3153 127),(R (R Z6486 u28 28) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4250,(R Z7277 u104 104),(R u79 Z645 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z4950 u76 76),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5778 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z6698,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,Z6848,(R u1 Z36 1)⟩,⟨Z864,Z4512,(R (R (R Z7510 u28 28) u88 88) u118 118),Z864⟩,⟨(R u38 Z1879 38),(R Z5208 u90 90),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2706 49),(R Z6095 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R Z7002 u104 104),(R u65 Z233 65)⟩,⟨Z1027,Z4762,(R (R (R Z7650 u28 28) u98 98) u118 118),Z1027⟩,⟨Z2110,(R Z5335 u90 90),Z2110,Z2110⟩,⟨(R Z3014 u90 90),(R Z6311 u98 98),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4100 u76 76),(R Z7176 u28 28),(R u65 Z440 65)⟩,⟨(R u32 Z1199 32),Z4876,(R (R Z7768 u98 98) u118 118),(R u32 Z1199 32)⟩,⟨Z2342,Z5492,Z2342,Z2342⟩,⟨Z3209,(R (R Z6542 u98 98) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z702,Z4300,(R (R Z7332 u28 28) u30 30),Z702⟩,⟨Z1490,(R (R Z5014 u76 76) u100 100),Z1490,Z1490⟩,⟨(R u113 Z2525 113),Z5833,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,Z6728,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3686,Z6880,(R Z87 u98 98)⟩,⟨Z922,Z4634,(R (R Z7532 u88 88) u104 104),Z922⟩,⟨(R u38 Z1932 38),(R Z5230 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2826 63),(R Z6142 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z290,(R Z3974 u76 76),(R Z7039 u88 88),Z290⟩,⟨Z1074,Z4783,(R Z7677 u28 28),Z1074⟩,⟨Z2146,Z5391,Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R Z6370 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z484,Z4140,(R Z7212 u88 88),Z484⟩,⟨(R Z1285 u90 90),Z4897,(R Z7806 u118 118),(R Z1285 u90 90)⟩,⟨Z2361,(R (R Z5543 u90 90) u100 100),Z2361,Z2361⟩,⟨(R u63 Z3235 63),Z6590,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z719,Z4348,Z7374,Z719⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5065,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,Z5943,Z2541,Z2541⟩,⟨Z3460,Z6761,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R Z6915 u118 118),Z141⟩,⟨Z966,Z4694,(R (R Z7564 u88 88) u118 118),Z966⟩,⟨Z1977,Z5285,Z1977,Z1977⟩,⟨Z2912,(R Z6194 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z335 79),Z4020,(R Z7097 u98 98),(R u79 Z335 79)⟩,⟨Z1107,Z4807,(R (R Z7710 u30 30) u118 118),Z1107⟩,⟨Z2189,(R (R Z5421 u90 90) u100 100),Z2189,Z2189⟩,⟨(R u108 Z3109 108),Z6434,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4191,(R (R Z7241 u30 30) u104 104),(R u79 Z551 79)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z4930 u76 76),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2390,(R Z5615 u100 100),Z2390,Z2390⟩,⟨(R u127 Z3260 127),(R Z6642 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4398 u90 90),(R Z7402 u88 88),(R u79 Z745 79)⟩,⟨Z1736,(R Z5088 u90 90),Z1736,Z1736⟩,⟨(R u49 Z2595 49),(R Z5990 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3527,(R Z6797 u88 88),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R Z6830 u30 30),(R u65 Z23 65)⟩,⟨(R u79 Z788 79),Z4464,(R (R Z7472 u104 104) u118 118),(R u79 Z788 79)⟩,⟨Z1828,Z5188,Z1828,Z1828⟩,⟨(R Z2670 u56 56),(R Z6062 u98 98),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z194,Z3817,(R Z6974 u28 28),Z194⟩,⟨Z1010,(R Z4746 u76 76),(R (R Z7634 u28 28) u30 30),Z1010⟩,⟨(R u38 Z2043 38),Z5315,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2986,Z6271,Z2986,Z2986⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4066 u76 76) u90 90),Z7144,(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1176 u88 88),Z4837,(R Z7747 u98 98),(R Z1176 u88 88)⟩,⟨Z2295,(R Z5468 u100 100),Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R (R Z6506 u30 30) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4260 u90 90),(R Z7296 u30 30),(R u79 Z656 79)⟩,⟨Z1447,(R Z4954 u76 76),Z1447,Z1447⟩,⟨(R Z2477 u44 44),(R Z5785 u100 100),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3324,(R Z6710 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,Z6853,(R u1 Z40 1)⟩,⟨Z886,(R Z4566 u100 100),(R (R (R Z7515 u30 30) u88 88) u104 104),Z886⟩,⟨(R Z1918 u102 102),Z5214,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2739 113),Z6107,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z247,Z3873,Z7012,Z247⟩,⟨Z1038,Z4768,(R Z7654 u28 28),Z1038⟩,⟨Z2121,(R Z5342 u100 100),Z2121,Z2121⟩,⟨Z3018,Z6327,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),(R Z4114 u76 76),(R Z7188 u88 88),(R u65 Z449 65)⟩,⟨Z1247,Z4882,(R Z7779 u104 104),Z1247⟩,⟨Z2347,Z5497,Z2347,Z2347⟩,⟨Z3216,(R Z6554 u98 98),Z3216,Z3216⟩⟩,⟨⟨Z707,(R Z4314 u90 90),(R (R Z7341 u28 28) u118 118),Z707⟩,⟨Z1497,(R Z5030 u76 76),Z1497,Z1497⟩,⟨(R u113 Z2529 113),Z5853,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3432,(R Z6738 u98 98),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3699,(R Z6889 u28 28),(R u1 Z92 1)⟩,⟨Z934,Z4646,(R (R Z7539 u88 88) u104 104),Z934⟩,⟨(R u38 Z1936 38),Z5240,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6154,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R Z297 u102 102),Z3982,(R Z7046 u104 104),(R Z297 u102 102)⟩,⟨Z1079,Z4791,(R (R Z7688 u30 30) u98 98),Z1079⟩,⟨Z2156,Z5399,Z2156,Z2156⟩,⟨Z3068,(R Z6391 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R Z507 u76 76),Z4160,(R Z7217 u98 98),(R Z507 u76 76)⟩,⟨Z1297,(R Z4904 u76 76),(R Z7817 u118 118),Z1297⟩,⟨(R u38 Z2365 38),(R (R Z5550 u90 90) u100 100),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3242 63),Z6598,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z723,Z4362,(R Z7380 u104 104),Z723⟩,⟨(R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32),Z5069,(R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32),(R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32)⟩,⟨(R u49 Z2545 49),Z5959,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,(R Z6769 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z156,Z3761,(R Z6930 u118 118),Z156⟩,⟨Z971,Z4714,(R (R Z7571 u28 28) u104 104),Z971⟩,⟨Z2002,Z5293,Z2002,Z2002⟩,⟨(R u113 Z2940 113),(R Z6206 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4028,(R (R Z7108 u28 28) u98 98),(R u79 Z344 79)⟩,⟨(R Z1123 u88 88),Z4812,(R (R (R Z7716 u30 30) u104 104) u118 118),(R Z1123 u88 88)⟩,⟨(R u108 Z2217 108),(R Z5426 u90 90),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3114 108),Z6446,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z562 u76 76),Z4202,(R Z7253 u98 98),(R Z562 u76 76)⟩,⟨Z1370,(R Z4935 u76 76),Z1370,Z1370⟩,⟨Z2397,Z5682,Z2397,Z2397⟩,⟨(R u63 Z3265 63),(R Z6650 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4406 u90 90),(R Z7412 u30 30),(R u79 Z750 79)⟩,⟨Z1786,Z5097,Z1786,Z1786⟩,⟨(R u49 Z2609 49),Z5998,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3538,(R Z6803 u88 88),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R Z6839 u98 98),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4482,(R (R Z7490 u30 30) u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1837,(R Z5198 u100 100),Z1837,Z1837⟩,⟨(R u120 Z2678 120),Z6071,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u1 Z207 1),Z3842,(R Z6981 u28 28),(R u1 Z207 1)⟩,⟨(R Z1017 u88 88),Z4751,(R (R (R Z7641 u28 28) u30 30) u118 118),(R Z1017 u88 88)⟩,⟨Z2083,Z5321,Z2083,Z2083⟩,⟨Z2994,(R Z6287 u118 118),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z411 1),(R Z4076 u76 76),Z7151,(R u1 Z411 1)⟩,⟨Z1183,Z4847,(R (R (R Z7752 u98 98) u104 104) u118 118),Z1183⟩,⟨Z2319,Z5481,Z2319,Z2319⟩,⟨Z3182,(R Z6522 u30 30),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z660 79),(R Z4274 u100 100),(R (R Z7310 u88 88) u98 98),(R u79 Z660 79)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z4962 u76 76),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u108 Z2493 108),Z5819,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3352,Z6715,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R Z6865 u104 104),(R u1 Z44 1)⟩,⟨Z902,(R Z4576 u100 100),(R (R Z7522 u88 88) u98 98),Z902⟩,⟨Z1923,Z5220,Z1923,Z1923⟩,⟨(R Z2750 u118 118),Z6118,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u38 Z267 38),Z3878,(R Z7018 u104 104),(R u38 Z267 38)⟩,⟨Z1051,Z4772,(R (R Z7660 u28 28) u104 104),Z1051⟩,⟨Z2133,Z5356,Z2133,Z2133⟩,⟨(R u63 Z3025 63),(R Z6343 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,Z4126,(R Z7200 u118 118),Z459⟩,⟨Z1260,Z4887,(R Z7792 u118 118),Z1260⟩,⟨Z2352,Z5502,Z2352,Z2352⟩,⟨(R Z3225 u118 118),(R (R Z6562 u98 98) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z711,Z4322,(R (R Z7355 u98 98) u104 104),Z711⟩,⟨Z1536,(R Z5047 u76 76),Z1536,Z1536⟩,⟨(R u113 Z2533 113),Z5875,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3437,Z6744,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,Z6897,(R u65 Z117 65)⟩,⟨Z940,Z4660,(R (R Z7548 u88 88) u104 104),Z940⟩,⟨(R u38 Z1940 38),Z5256,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2850 127),(R Z6163 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3992,(R (R Z7083 u28 28) u88 88),(R u15 Z308 15)⟩,⟨Z1086,Z4797,(R (R Z7694 u30 30) u98 98),Z1086⟩,⟨Z2168,Z5406,Z2168,Z2168⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6402 u28 28),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4172,(R (R Z7228 u28 28) u98 98),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4916 u76 76),(R (R Z7828 u104 104) u118 118),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2375,(R Z5577 u90 90),Z2375,Z2375⟩,⟨(R u127 Z3250 127),Z6615,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4370 u90 90),Z7387,(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5074 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z5970,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3495,(R Z6777 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z161,Z3765,(R (R Z6947 u28 28) u88 88),Z161⟩,⟨Z977,Z4732,(R Z7591 u98 98),Z977⟩,⟨(R Z2024 u104 104),Z5298,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),Z6222,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z359,Z4036,(R Z7117 u28 28),Z359⟩,⟨(R Z1127 u118 118),(R Z4818 u90 90),(R (R Z7728 u30 30) u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z2224 108),(R Z5433 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3119,(R Z6458 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4214 u100 100),Z7261,(R (R Z589 u28 28) u44 44)⟩,⟨Z1382,(R Z4939 u76 76),Z1382,Z1382⟩,⟨Z2401,(R Z5766 u100 100),Z2401,Z2401⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6663,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z758,(R Z4418 u90 90),(R (R Z7427 u28 28) u104 104),Z758⟩,⟨Z1791,(R (R Z5105 u90 90) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2623 113),Z6019,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,(R Z6811 u104 104),Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32995 ok32995)
