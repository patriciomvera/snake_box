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
private def s29727 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 756690501989793816) (lf 90117) (lf 90117)) (node (lf 57727649128457) (lf 74773166637064) (lf 57727649128457) (lf 57727649128457)) (node (lf 134154915848402) (lf 765686708007419912) (lf 134154915848402) (lf 134154915848402)) (node (lf 16980598973) (lf 103360267517988) (lf 16980598973) (lf 16980598973))) (node (node (lf 24740957888517) (lf 8855211860285916020764) (lf 24740957888517) (lf 24740957888517)) (node (lf 11215841098488869093392) (lf 105013293416468) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1585320401457348640) (lf 4563697676) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391773) (lf 118759604289584) (lf 3391773) (lf 3391773))) (node (node (lf 5838675991) (lf 9150666016837537234984) (lf 5838675991) (lf 5838675991)) (node (lf 16644513960) (lf 12818645040) (lf 16644513960) (lf 16644513960)) (node (lf 16980517093) (lf 801722100888141844) (lf 16980517093) (lf 16980517093)) (node (lf 3408225) (lf 945857082321043512) (lf 3408225) (lf 3408225))) (node (node (lf 1826977) (lf 131953878499386) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 122608834904134) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135043461982863572) (lf 891794096254402580) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 963864889196724268) (lf 134148204068956) (lf 963864889196724268) (lf 963864889196724268)))) (node (node (node (lf 1335443) (lf 1080956277062172696) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 122606686879756) (lf 129204361732267) (lf 129204361732267)) (node (lf 118211661586583) (lf 7305712368694143107080) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105583) (lf 14496366628) (lf 2105583) (lf 2105583))) (node (node (lf 13892706443) (lf 136349911810076) (lf 13892706443) (lf 13892706443)) (node (lf 4094058533) (lf 108864469516324) (lf 4094058533) (lf 4094058533)) (node (lf 1892547) (lf 891806189405683724) (lf 1892547) (lf 1892547)) (node (lf 3326251) (lf 108856617779248) (lf 3326251) (lf 3326251))) (node (node (lf 1269787) (lf 11543511084) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 101161445654584) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16175194343) (lf 6789167512429386874900) (lf 16175194343) (lf 16175194343)) (node (lf 3441009) (lf 891816085010546748) (lf 3441009) (lf 3441009))) (node (node (lf 6509830169) (lf 138552827412566) (lf 6509830169) (lf 6509830169)) (node (lf 12322920488879339945998) (lf 1098993765584724050) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577781975) (lf 91264028819492) (lf 16577781975) (lf 16577781975)) (lf 16107044899))) (node (node (node (lf 2617319431) (lf 1080963973643681816) (lf 2617319431) (lf 2617319431)) (node (lf 33538124898317) (lf 6375948300) (lf 33538124898317) (lf 33538124898317)) (node (lf 51133398278219) (lf 9002857859474782650376) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067553) (lf 828755793683021866) (lf 8658067553) (lf 8658067553))) (node (node (lf 5570256915) (lf 6420241649148895789096) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 860290894061338662) (lf 1499191) (lf 1499191)) (node (lf 1892455) (lf 846774590507466764) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 134148204068912) (lf 3260741) (lf 3260741))) (node (node (lf 51129505521677) (lf 1135001672419639340) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100906021021) (lf 122608163569724) (lf 139100906021021) (lf 139100906021021)) (node (lf 1974511) (lf 6789203541226405904404) (lf 1974511) (lf 1974511)) (node (lf 3391869) (lf 1098981670956892220) (lf 3391869) (lf 3391869))) (node (node (lf 100617059377319) (lf 8043744303011894837332) (lf 100617059377319) (lf 100617059377319)) (node (lf 102157552558725185994768402) (lf 846751500762972168) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303956283577) (lf 97859890708516) (lf 141303956283577) (lf 141303956283577)) (lf 6346436645261274316816))) (node (node (node (lf 2751668233) (lf 138546787385368) (lf 2751668233) (lf 2751668233)) (node (lf 131403384938639) (lf 122605479002132) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725987057749) (lf 74773770764296) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293443) (lf 891806191687614506) (lf 3293443) (lf 3293443))) (node (node (lf 1677893637) (lf 9150422822457658785832) (lf 1677893637) (lf 1677893637)) (node (lf 1515577) (lf 93464864456746) (lf 1515577) (lf 1515577)) (node (lf 108807751488355205487820840) (lf 103361072824332) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162451) (lf 891810589734125618) (lf 3162451) (lf 3162451))) (node (node (lf 103364630364308) (lf 117659958689846) (lf 103364630364308) (lf 103364630364308)) (node (lf 581699) (lf 12818546756) (lf 581699) (lf 581699)) (node (lf 2007157) (lf 846758098370002964) (lf 2007157) (lf 2007157)) (node (lf 1597464) (lf 108857825771590) (lf 1597464) (lf 1597464))) (node (node (lf 22542605918217) (lf 14966128703) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132995625029) (lf 666607518621007880) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315739) (lf 118759201587236) (lf 16846315739) (lf 16846315739)) (lf 102264245534736)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85768349646872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166412513416) (lf 74773166784520) (lf 101166412513416) (lf 101166412513416)) (node (lf 134154915848340) (lf 828737101985349640) (lf 134154915848340) (lf 134154915848340)) (node (lf 1153060609606975676) (lf 115454224400420) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 9887652997285959254020) (lf 7600842270470639566876) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133603213631667) (lf 105014769303588) (lf 133603213631667) (lf 133603213631667)) (node (lf 843877) (lf 14495809548) (lf 843877) (lf 843877)) (node (lf 3522847) (lf 103358656905264) (lf 3522847) (lf 3522847))) (node (node (lf 14429642899) (lf 95669054717996) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124557991190806554) (lf 1004403883919212594) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1974445) (lf 891794094777729044) (lf 1974445) (lf 1974445)) (node (lf 3514795) (lf 1098979471933341752) (lf 3514795) (lf 3514795))) (node (node (lf 1826971) (lf 13825212494) (lf 1826971) (lf 1826971)) (node (lf 7046995977) (lf 14496292938) (lf 7046995977) (lf 7046995977)) (node (lf 2023543) (lf 972892978165727252) (lf 2023543) (lf 2023543)) (lf 1135001675037114412))) (node (node (node (lf 872488965) (lf 11543085080) (lf 872488965) (lf 872488965)) (node (lf 129205167055019) (lf 14965669900) (lf 129205167055019) (lf 129205167055019)) (node (lf 8191327264458147414166) (lf 6936804508817045258248) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056431) (lf 134148204068900) (lf 2056431) (lf 2056431))) (node (node (lf 7600842263877932630150) (lf 954848889352650780) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852154917) (lf 14965882916) (lf 7852154917) (lf 7852154917)) (node (lf 1925283) (lf 93465468026892) (lf 1925283) (lf 1925283)) (node (lf 3211569) (lf 108858631045168) (lf 3211569) (lf 3211569))) (node (node (lf 6107144219) (lf 927836087681400876) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 101161445703736) (lf 1548349) (lf 1548349)) (node (lf 16040943791) (lf 765693307493105684) (lf 16040943791) (lf 16040943791)) (node (lf 3539313) (lf 103361072889916) (lf 3539313) (lf 3539313))) (node (node (lf 303139) (lf 138553095848026) (lf 303139) (lf 303139)) (node (lf 16040714383) (lf 134154915668084) (lf 16040714383) (lf 16040714383)) (node (lf 66528440393785) (lf 1098969576328445988) (lf 66528440393785) (lf 66528440393785)) (lf 16644333688))) (node (node (node (lf 10134560903) (lf 14362001432) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 14496292876) (lf 33538124849165) (lf 33538124849165)) (node (lf 104576584825608357357895706) (lf 74772965261320) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050873) (lf 93463454810154) (lf 17249050873) (lf 17249050873))) (node (node (lf 12013707411) (lf 774711501327269928) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 122606687322150) (lf 101717107957911) (lf 101717107957911)) (node (lf 16040911047) (lf 101159633616908) (lf 16040911047) (lf 16040911047)) (node (lf 3424585) (lf 9002839868166017318962) (lf 3424585) (lf 3424585))) (node (node (lf 51131384569869) (lf 102266258800686) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551150198940) (lf 122608163815484) (lf 138551150198940) (lf 138551150198940)) (node (lf 7986896979) (lf 972875385979420692) (lf 7986896979) (lf 7986896979)) (node (lf 3539325) (lf 1098987168514752580) (lf 3539325) (lf 3539325))) (node (node (lf 127005875314855) (lf 9298140914424935563348) (lf 127005875314855) (lf 127005875314855)) (node (lf 133605092925651) (lf 74772964802568) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153058410315284664) (lf 108856349163556) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 756683908678221840))) (node (node (node (lf 756683911430455428) (lf 92369446043676) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664227982) (lf 1004406080929234964) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839492374438441861204) (lf 81367081844748) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3244301) (lf 828760191729549360) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670547) (lf 119858042454056) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772715033) (lf 101161445556272) (lf 31339772715033) (lf 31339772715033)) (node (lf 7181262891) (lf 6979878924) (lf 7181262891) (lf 7181262891)) (node (lf 3391829) (lf 118759202029618) (lf 3391829) (lf 3391829))) (node (node (lf 270351) (lf 138550679928886) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 6980100164) (lf 1728707) (lf 1728707)) (node (lf 8121131093) (lf 972880883537641492) (lf 8121131093) (lf 8121131093)) (node (lf 11275624488) (lf 1098997069622706246) (lf 11275624488) (lf 11275624488))) (node (node (lf 57727649128487) (lf 122604673597448) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734814781461) (lf 801715503818375176) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846119099) (lf 846777889042399268) (lf 16846119099) (lf 16846119099)) (lf 9664462864)))) (node (node (node (node (lf 1335429) (lf 819747494782369816) (lf 1335429) (lf 1335429)) (node (lf 12349415560) (lf 1098953083654496264) (lf 12349415560) (lf 12349415560)) (node (lf 12618104422856248573974) (lf 74771757137928) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007735) (lf 134148203773988) (lf 1007735) (lf 1007735))) (node (node (lf 5301723147) (lf 9150404801462079504412) (lf 5301723147) (lf 5301723147)) (node (lf 1089973376620322978) (lf 122607492284452) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 106994141370981130044981282) (lf 91262686642188) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 1098981670956531760) (lf 3309861) (lf 3309861))) (node (node (lf 963870385950048390) (lf 100067101294636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399583387) (lf 122607492481074) (lf 103916399583387) (lf 103916399583387)) (node (lf 2072749) (lf 81370840072212) (lf 2072749) (lf 2072749)) (node (lf 3309923) (lf 972892980581646392) (lf 3309923) (lf 3309923))) (node (node (lf 1564815) (lf 117661971955796) (lf 1564815) (lf 1564815)) (node (lf 50033081278475) (lf 14966128714) (lf 50033081278475) (lf 50033081278475)) (node (lf 8121147447) (lf 118757188763668) (lf 8121147447) (lf 8121147447)) (lf 13087719478))) (node (node (node (lf 2483134469) (lf 981879282806915096) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 122607894986764) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 136903762043093) (lf 828737105206640648) (lf 136903762043093) (lf 136903762043093)) (node (lf 2023647) (lf 118758396264486) (lf 2023647) (lf 2023647))) (node (node (lf 10035172900632860393480) (lf 9150566931048665137180) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7852236857) (lf 6376095780) (lf 7852236857) (lf 7852236857)) (node (lf 1876069) (lf 103358119936012) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 115454895603760) (lf 3522871) (lf 3522871))) (node (node (lf 12550643867) (lf 963864884700430380) (lf 12550643867) (lf 12550643867)) (node (lf 33539064438813) (lf 122610043519032) (lf 33539064438813) (lf 33539064438813)) (node (lf 8855513644349823500462) (lf 846758097833033748) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375481) (lf 891816087292264508) (lf 3375481) (lf 3375481))) (node (node (lf 1368227) (lf 136355548954736) (lf 1368227) (lf 1368227)) (node (lf 1974417) (lf 134148203995228) (lf 1974417) (lf 1974417)) (node (lf 13872528070710259515448) (lf 846770192460890148) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 981901273039798307))) (node (node (node (lf 13355835527) (lf 16643981336) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349415) (lf 14966128652) (lf 26941189349415) (lf 26941189349415)) (node (lf 1126021967331868826) (lf 972886380290555912) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162371) (lf 801734196724121642) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 95668786282536) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 1099000915765919782) (lf 100617327796375) (lf 100617327796375)) (node (lf 15503777959) (lf 101162049536012) (lf 15503777959) (lf 15503777959)) (node (lf 3244363) (lf 846774593460338738) (lf 3244363) (lf 3244363))) (node (node (lf 85837127663781805736280076) (lf 11677728814) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 12818399300) (lf 516155) (lf 516155)) (node (lf 16443662547) (lf 828743699860488212) (lf 16443662547) (lf 16443662547)) (node (lf 3539327) (lf 115455700910148) (lf 3539327) (lf 3539327))) (node (node (lf 6715398561535624495238) (lf 1135026961187078234) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133605361377491) (lf 6567707497755597504520) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056315) (lf 6979715108) (lf 2056315) (lf 2056315)) (lf 94567664025616))) (node (node (node (lf 1138699) (lf 8855193845887406506012) (lf 1138699) (lf 1138699)) (node (lf 62125695688749) (lf 1004411578487455764) (lf 62125695688749) (lf 62125695688749)) (node (lf 794719) (lf 118757188075532) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 118759201587248) (lf 3457297) (lf 3457297))) (node (node (lf 116558702747794) (lf 138549740404776) (lf 116558702747794) (lf 116558702747794)) (node (lf 8120639513) (lf 122608834625584) (lf 8120639513) (lf 8120639513)) (node (lf 1925291) (lf 108858631045132) (lf 1925291) (lf 1925291)) (node (lf 3473751) (lf 1098976173398753330) (lf 3473751) (lf 3473751))) (node (node (lf 778267) (lf 1135007169977778230) (lf 778267) (lf 778267)) (node (lf 47834057990151) (lf 134155384815684) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905641320661) (lf 891794094777991188) (lf 136905641320661) (lf 136905641320661)) (node (lf 819749701120606252) (lf 118761349414994) (lf 819749701120606252) (lf 819749701120606252))) (node (node (lf 31339370061861) (lf 1004400582565707784) (lf 31339370061861) (lf 31339370061861)) (node (lf 64327672045589) (lf 891787497707962376) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329235005) (lf 101161244229668) (lf 68727329235005) (lf 68727329235005)) (lf 927820694518611984)))) (node (node (node (node (lf 1335431) (lf 954855485616750616) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 12818087948) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804250415303) (lf 74773770403848) (lf 135804250415303) (lf 135804250415303)) (node (lf 909407) (lf 6979928100) (lf 909407) (lf 909407))) (node (node (lf 9731956871) (lf 117658213859356) (lf 9731956871) (lf 9731956871)) (node (lf 4094107699) (lf 122608163455012) (lf 4094107699) (lf 4094107699)) (node (lf 1876163) (lf 801734195516096524) (lf 1876163) (lf 1876163)) (node (lf 3424553) (lf 14496071728) (lf 3424553) (lf 3424553))) (node (node (lf 10330428900450345598996) (lf 113261241024556) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260109995) (lf 122607492726834) (lf 138001260109995) (lf 138001260109995)) (node (lf 7584210991) (lf 747678906567671828) (lf 7584210991) (lf 7584210991)) (node (lf 3506539) (lf 118759604682808) (lf 3506539) (lf 3506539))) (node (node (lf 2214830105) (lf 138552693194836) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519691862294538) (lf 115461539463250) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712130775) (lf 1098959680724336660) (lf 16712130775) (lf 16712130775)) (lf 14228676692))) (node (node (node (lf 4630814725) (lf 11677319192) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350187) (lf 6375899148) (lf 33538393350187) (lf 33538393350187)) (node (lf 136354006221012) (lf 7748479262460251439112) (lf 136354006221012) (lf 136354006221012)) (node (lf 9445859000902036996286) (lf 91266444984358) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 87970662170760) (lf 1134992876326617116) (lf 87970662170760) (lf 87970662170760)) (node (lf 4093943829) (lf 134148203995172) (lf 4093943829) (lf 4093943829)) (node (lf 7852564549) (lf 6174408716) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 14496366640) (lf 3547567) (lf 3547567))) (node (node (lf 12550627467) (lf 9150566939844758159404) (lf 12550627467) (lf 12550627467)) (node (lf 8389107757) (lf 105015977476156) (lf 8389107757) (lf 8389107757)) (node (lf 1657386792662138928) (lf 118757188304916) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3506553) (lf 118759873118268) (lf 3506553) (lf 3506553))) (node (node (lf 88255274378863047984037892) (lf 954876377143345230) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 63228026216531) (lf 134155384815720) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905775554777) (lf 118758664650788) (lf 136905775554777) (lf 136905775554777)) (lf 9663873040))) (node (node (node (lf 1122313) (lf 116554675683352) (lf 1122313) (lf 1122313)) (node (lf 91277957943849737030778894) (lf 81370236092436) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332555816989) (lf 945830694713180168) (lf 53332555816989) (lf 53332555816989)) (node (lf 3227907) (lf 93463454973994) (lf 3227907) (lf 3227907))) (node (node (lf 1677893651) (lf 100066832859176) (lf 1677893651) (lf 1677893651)) (node (lf 9076653869361651925158) (lf 105014769516586) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8121098345) (lf 103359059558412) (lf 8121098345) (lf 8121098345)) (node (lf 3359055) (lf 118759201734706) (lf 3359055) (lf 3359055))) (node (node (lf 103914654638229) (lf 9150512897748741242926) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564855) (lf 122609640030276) (lf 1564855) (lf 1564855)) (node (lf 16846315731) (lf 972878684514353172) (lf 16846315731) (lf 16846315731)) (node (lf 13087408144) (lf 134154915053636) (lf 13087408144) (lf 13087408144))) (node (node (lf 8486322024707295297670) (lf 1135043453861691488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929188018558074372242) (lf 7305577260705321746440) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980599027) (lf 97861098684452) (lf 16980599027) (lf 16980599027)) (lf 9297933711458680799248))) (node (node (node (lf 11476787339) (lf 7600833263271384809500) (lf 11476787339) (lf 11476787339)) (node (lf 26941055115281) (lf 118760074805268) (lf 26941055115281) (lf 26941055115281)) (node (lf 1827035) (lf 3221520396) (lf 1827035) (lf 1827035)) (node (lf 3375385) (lf 101159633616944) (lf 3375385) (lf 3375385))) (node (node (lf 1237015) (lf 981877084186689576) (lf 1237015) (lf 1237015)) (node (lf 136351858475176) (lf 14967046192) (lf 136351858475176) (lf 136351858475176)) (node (lf 1974507) (lf 6980075532) (lf 1974507) (lf 1974507)) (node (lf 3244381) (lf 846777891189915704) (lf 3244381) (lf 3244381))) (node (node (lf 1319067) (lf 116560715481146) (lf 1319067) (lf 1319067)) (node (lf 1035945575865442498) (lf 122610043633734) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905641205973) (lf 81370035027988) (lf 136905641205973) (lf 136905641205973)) (node (lf 11543273516) (lf 1098993765584797778) (lf 11543273516) (lf 11543273516))) (node (node (lf 57728185999397) (lf 74773166587912) (lf 57728185999397) (lf 57728185999397)) (node (lf 134704738771155) (lf 747672308155727880) (lf 134704738771155) (lf 134704738771155)) (node (lf 14020102025499227422780) (lf 891816085010481188) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 9150566924451595370512))))) (node (node (node (node (node (lf 90119) (lf 774704900767711256) (lf 90119) (lf 90119)) (node (lf 57728185999369) (lf 122604673908744) (lf 57728185999369) (lf 57728185999369)) (node (lf 118761551708308) (lf 7305676339897124077576) (lf 118761551708308) (lf 118761551708308)) (node (lf 17249050869) (lf 103361072824356) (lf 17249050869) (lf 17249050869))) (node (node (lf 9887580933094851559428) (lf 9150359765465805717532) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 122605479460884) (lf 1466419) (lf 1466419)) (node (lf 12987084341976450695200) (lf 108856349065228) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522845) (lf 101161244229680) (lf 3522845) (lf 3522845))) (node (node (lf 5838659603) (lf 9298239969427482083368) (lf 5838659603) (lf 5838659603)) (node (lf 1531963) (lf 14966128688) (lf 1531963) (lf 1531963)) (node (lf 1974501) (lf 828743699055018004) (lf 1974501) (lf 1974501)) (node (lf 3440993) (lf 118759604387896) (lf 3440993) (lf 3440993))) (node (node (lf 1269911) (lf 136351925076026) (lf 1269911) (lf 1269911)) (node (lf 7047012421) (lf 1098987168514957382) (lf 7047012421) (lf 7047012421)) (node (lf 1117027414004498644) (lf 891794097059708948) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 963877534184423468))) (node (node (node (lf 1597587) (lf 1134999473395925016) (lf 1597587) (lf 1597587)) (node (lf 102815948431499) (lf 105014769303564) (lf 102815948431499) (lf 102815948431499)) (node (lf 135804116164759) (lf 972875385174114312) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105567) (lf 134154915053604) (lf 2105567) (lf 2105567))) (node (node (lf 11745222791) (lf 138548935098396) (lf 11745222791) (lf 11745222791)) (node (lf 4094058517) (lf 122608834625572) (lf 4094058517) (lf 4094058517)) (node (lf 1892515) (lf 93463454760972) (lf 1892515) (lf 1892515)) (node (lf 3359023) (lf 945864778902454320) (lf 3359023) (lf 3359023))) (node (node (lf 1946378259) (lf 131952938975276) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150620029082) (lf 122607895085112) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16175194319) (lf 6936741465019331723284) (lf 16175194319) (lf 16175194319)) (node (lf 3457393) (lf 945859281344299068) (lf 3457393) (lf 3457393))) (node (node (lf 6509830161) (lf 14630518874) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339913230) (lf 14496292956) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577781943) (lf 91264431472676) (lf 16577781943) (lf 16577781943)) (lf 16107462768))) (node (node (node (lf 4764803079) (lf 12482723864) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350181) (lf 115461539381260) (lf 33538393350181) (lf 33538393350181)) (node (lf 67626206978131) (lf 74771757301768) (lf 67626206978131) (lf 67626206978131)) (node (lf 8658034801) (lf 846770192460939306) (lf 8658034801) (lf 8658034801))) (node (node (lf 5570453523) (lf 6715389554328785485864) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 122606687125542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047274567) (lf 97861098684428) (lf 7047274567) (lf 7047274567)) (node (lf 3293509) (lf 6936804531906789441586) (lf 3293509) (lf 3293509))) (node (node (lf 33537050976269) (lf 9150666019036560490540) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905906333) (lf 1004418178241675324) (lf 139100905906333) (lf 139100905906333)) (node (lf 2105585) (lf 6936777493816350752788) (lf 2105585) (lf 2105585)) (node (lf 3416479) (lf 945864778902454340) (lf 3416479) (lf 3416479))) (node (node (lf 96218610196615) (lf 963886874932985940) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438002440724053245970) (lf 74771354189832) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641107641) (lf 101158828245028) (lf 136905641107641) (lf 136905641107641)) (lf 6420223621556246741008))) (node (node (node (lf 92918464454791) (lf 1117024657037197336) (lf 92918464454791) (lf 92918464454791)) (node (lf 855780147877691534) (lf 1004400583371014164) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332555767837) (lf 1098953083654471688) (lf 53332555767837) (lf 53332555767837)) (node (lf 3318163) (lf 93464662982698) (lf 3318163) (lf 3318163))) (node (node (lf 5704458261) (lf 113260972589096) (lf 5704458261) (lf 5704458261)) (node (lf 3825655849) (lf 122606955855914) (lf 3825655849) (lf 3825655849)) (node (lf 1925227) (lf 108856349327372) (lf 1925227) (lf 1925227)) (node (lf 3227987) (lf 9002902918560800620594) (lf 3227987) (lf 3227987))) (node (node (lf 103364831715476) (lf 12214599734) (lf 103364831715476) (lf 103364831715476)) (node (lf 614467) (lf 6376095812) (lf 614467) (lf 614467)) (node (lf 8389566579) (lf 7305757411287486660628) (lf 8389566579) (lf 8389566579)) (node (lf 10940022812) (lf 945864779573641286) (lf 10940022812) (lf 10940022812))) (node (node (lf 57727112241189) (lf 122604673400840) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327672045651) (lf 9002677715489687502856) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315707) (lf 97862709297188) (lf 16846315707) (lf 16846315707)) (lf 116557896908816)))) (node (node (node (node (lf 1106053) (lf 1134992876326060056) (lf 1106053) (lf 1106053)) (node (lf 12349415590) (lf 122604674056200) (lf 12349415590) (lf 12349415590)) (node (lf 1761367) (lf 846751500763267080) (lf 1761367) (lf 1761367)) (node (lf 1056887) (lf 14496071716) (lf 1056887) (lf 1056887))) (node (node (lf 9887652997286160605188) (lf 783712103512260636) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 133602945163411) (lf 12818186276) (lf 133602945163411) (lf 133602945163411)) (node (lf 876645) (lf 6174310412) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 118759872757808) (lf 3178789) (lf 3178789))) (node (node (lf 12282159239) (lf 783720899605282860) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 105015306387506) (lf 103916399648939) (lf 103916399648939)) (node (lf 2072805) (lf 945837291111481364) (lf 2072805) (lf 2072805)) (node (lf 3539297) (lf 972886383511781432) (lf 3539297) (lf 3539297))) (node (node (lf 1237135) (lf 131955220676686) (lf 1237135) (lf 1237135)) (node (lf 180326886850568) (lf 14967046218) (lf 180326886850568) (lf 180326886850568)) (node (lf 8121147507) (lf 945837291782946836) (lf 8121147507) (lf 8121147507)) (lf 1135014320024813612))) (node (node (node (lf 1409359877) (lf 927836086473162776) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 97862910623756) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9076798002144061571222) (lf 828737102790721544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056415) (lf 765703201084489766) (lf 2056415) (lf 2056415))) (node (node (lf 1187857) (lf 9298113862040845713436) (lf 1187857) (lf 1187857)) (node (lf 7852154901) (lf 122609640030244) (lf 7852154901) (lf 7852154901)) (node (lf 1990851) (lf 1098971775351734284) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 1098987168514752560) (lf 3359031) (lf 3359031))) (node (node (lf 6107389979) (lf 9150512896649229615148) (lf 6107389979) (lf 6107389979)) (node (lf 4094124077) (lf 122607895134264) (lf 4094124077) (lf 4094124077)) (node (lf 16040911055) (lf 9002776801278559600660) (lf 16040911055) (lf 16040911055)) (node (lf 3277173) (lf 1098981670956597308) (lf 3277173) (lf 3277173))) (node (node (lf 319523) (lf 16107044960) (lf 319523) (lf 319523)) (node (lf 1071978770998018190) (lf 134154915053663) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926621122617) (lf 93461709930532) (lf 70926621122617) (lf 70926621122617)) (lf 16644595832))) (node (node (node (lf 11208302727) (lf 14630469656) (lf 11208302727) (lf 11208302727)) (node (lf 12684992683) (lf 6376095756) (lf 12684992683) (lf 12684992683)) (node (lf 138003407855771) (lf 74773770567688) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249050865) (lf 118758664699946) (lf 17249050865) (lf 17249050865))) (node (node (lf 14161191059) (lf 8855211866882985787432) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 105014501376038) (lf 135802102669491) (lf 135802102669491)) (node (lf 16040911015) (lf 891813885987192844) (lf 16040911015) (lf 16040911015)) (node (lf 3457353) (lf 846774591044419634) (lf 3457353) (lf 3457353))) (node (node (lf 85835946946058649289785356) (lf 116559910174766) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1135011022429847708) (lf 108864469516356) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7718199347) (lf 801722104512135188) (lf 7718199347) (lf 7718199347)) (node (lf 3359103) (lf 6174621764) (lf 3359103) (lf 3359103))) (node (node (lf 127004935774343) (lf 1135023662652194900) (lf 127004935774343) (lf 127004935774343)) (node (lf 118211795902611) (lf 74773770108936) (lf 118211795902611) (lf 118211795902611)) (node (lf 1121531563521802424) (lf 115454224236580) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 8855193839290336739344))) (node (node (node (lf 92368171745412) (lf 7822176177757792567324) (lf 92368171745412) (lf 92368171745412)) (node (lf 8781505959233624260750) (lf 105013293121556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12839366271999406669852) (lf 828743699054886924) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3293453) (lf 846774590507466800) (lf 3293453) (lf 3293453))) (node (node (lf 117108525670533) (lf 11275075624) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279136281) (lf 12818350128) (lf 66524279136281) (lf 66524279136281)) (node (lf 13355992209000575352874) (lf 134148203773964) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3424597) (lf 1098997068280528946) (lf 3424597) (lf 3424597))) (node (node (lf 778273) (lf 8043744286519220420662) (lf 778273) (lf 778273)) (node (lf 11953940565910645915652) (lf 14966128708) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389566549) (lf 846758099980615700) (lf 8389566549) (lf 8389566549)) (node (lf 13087604776) (lf 108858631225414) (lf 13087604776) (lf 13087604776))) (node (node (lf 31338833174537) (lf 1004393985495842824) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327135158293) (lf 828737101985251336) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298289549712696230074) (lf 101159633616932) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 131951059927056)))) (node (node (node (node (lf 1597573) (lf 837761893560287256) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1099000913752653832) (lf 1400875) (lf 1400875)) (node (lf 119311441748167) (lf 945830694041813000) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007727) (lf 118760543928356) (lf 1007727) (lf 1007727))) (node (node (lf 5301723143) (lf 102265050841116) (lf 5301723143) (lf 5301723143)) (node (lf 1089971177395601554) (lf 105015708942372) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1892581) (lf 91264028819468) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 108856349327408) (lf 3326245) (lf 3326245))) (node (node (lf 31337759285257) (lf 819749696624312364) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393259) (lf 118760075051058) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135039063198040236) (lf 1098959680723779604) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3342691) (lf 945857082992246840) (lf 3342691) (lf 3342691))) (node (node (lf 1826959) (lf 14227865684) (lf 1826959) (lf 1826959)) (node (lf 12175328519692063694914) (lf 134148203995210) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986667575) (lf 1098997066267262996) (lf 7986667575) (lf 7986667575)) (lf 12483584058))) (node (node (node (lf 4630618117) (lf 94564442800152) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 105015977410572) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 136354006221012) (lf 9002839845076273135624) (lf 136354006221012) (lf 136354006221012)) (node (lf 2023615) (lf 91266444820518) (lf 2023615) (lf 2023615))) (node (node (lf 10035244966473436872712) (lf 9298140883638609985564) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 3825508373) (lf 14966030372) (lf 3825508373) (lf 3825508373)) (node (lf 7852597349) (lf 4563795980) (lf 7852597349) (lf 7852597349)) (node (lf 3359035) (lf 115455700910128) (lf 3359035) (lf 3359035))) (node (node (lf 14698127515) (lf 9150548925446248644652) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860077) (lf 105015709335608) (lf 68723570860077) (lf 68723570860077)) (node (lf 1974385) (lf 81368424251412) (lf 1974385) (lf 1974385)) (node (lf 3424633) (lf 103361072939068) (lf 3424633) (lf 3424633))) (node (node (lf 1400995) (lf 138554572243056) (lf 1400995) (lf 1400995)) (node (lf 16107815056) (lf 134155384815708) (lf 16107815056) (lf 16107815056)) (node (lf 13872496543863466164280) (lf 93463052107812) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 116554675683363))) (node (node (node (lf 11208417415) (lf 16912449560) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060971) (lf 134153237331980) (lf 61026184060971) (lf 61026184060971)) (node (lf 137453853434010) (lf 891787499184635912) (lf 137453853434010) (lf 137453853434010)) (node (lf 3187075) (lf 801734199140040746) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 783718700582027304) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 105014769352746) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108016365720617126) (lf 1098979471933243404) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260747) (lf 9002857882564526833714) (lf 3260747) (lf 3260747))) (node (node (lf 85837127663780156267462668) (lf 131953073193006) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516151) (lf 6375948356) (lf 516151) (lf 516151)) (node (lf 16443662515) (lf 7305739396888977145876) (lf 16443662515) (lf 16443662515)) (node (lf 1597475) (lf 1098993765584617540) (lf 1597475) (lf 1597475))) (node (node (lf 8486322024707362447522) (lf 9298239996915272777818) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605092909203) (lf 6789068426640514777096) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615707) (lf 134148203610148) (lf 8389615707) (lf 8389615707)) (lf 8043555114444149587984))) (node (node (node (lf 2885787659) (lf 9150341751067296202780) (lf 2885787659) (lf 2885787659)) (node (lf 26941189333009) (lf 81370236403732) (lf 26941189333009) (lf 26941189333009)) (node (lf 778331) (lf 1098959680723648524) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 97863514603568) (lf 3490065) (lf 3490065))) (node (node (lf 116558232961156) (lf 954855486422417448) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279021593) (lf 6375948336) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040943787) (lf 1098993765584617484) (lf 16040943787) (lf 16040943787)) (node (lf 3359067) (lf 846777889579302968) (lf 3359067) (lf 3359067))) (node (node (lf 188431) (lf 9150666024534118629430) (lf 188431) (lf 188431)) (node (lf 98531217821735768159698950) (lf 108858027098182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104664576213) (lf 81368827068436) (lf 139104664576213) (lf 139104664576213)) (node (lf 878301994438541356) (lf 1098997070428012626) (lf 878301994438541356) (lf 878301994438541356))) (node (node (lf 26940786647049) (lf 1004403881100640264) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327135043605) (lf 118756382900232) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020102025499227619420) (lf 101162049536036) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 8043735258429244735504)))) (node (node (node (node (lf 1597575) (lf 963862685005709336) (lf 1597575) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 6375637004) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119311441649815) (lf 1098953083654111240) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457138689183988937637950) (lf 118761349333028) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 11745239183) (lf 119857237147676) (lf 11745239183) (lf 11745239183)) (node (lf 3825623077) (lf 12818350116) (lf 3825623077) (lf 3825623077)) (node (lf 1876131) (lf 828755793682972684) (lf 1876131) (lf 1876131)) (node (lf 3162411) (lf 6174572592) (lf 3162411) (lf 3162411))) (node (node (lf 10330428896601853558792) (lf 116559775957036) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260109979) (lf 1099000916571226162) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449960527) (lf 747678908983590932) (lf 7449960527) (lf 7449960527)) (node (lf 3285391) (lf 1098997068683182136) (lf 3285391) (lf 3285391))) (node (node (lf 2214830097) (lf 14362083414) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 115455097012306) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130743) (lf 765703198936973348) (lf 16712130743) (lf 16712130743)) (lf 14362894422))) (node (node (node (lf 10000343173) (lf 981880382318559256) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 14965833740) (lf 26941055131661) (lf 26941055131661)) (node (lf 16644776150) (lf 972880882732335112) (lf 16644776150) (lf 16644776150)) (node (lf 2105473) (lf 91266445033510) (lf 2105473) (lf 2105473))) (node (node (lf 1204243) (lf 9150666010240467468316) (lf 1204243) (lf 1204243)) (node (lf 7852236837) (lf 134155384815652) (lf 7852236837) (lf 7852236837)) (node (lf 7852564517) (lf 6979715084) (lf 7852564517) (lf 7852564517)) (node (lf 3178821) (lf 134154915053616) (lf 3178821) (lf 3178821))) (node (node (lf 14698111115) (lf 9298140892434703007788) (lf 14698111115) (lf 14698111115)) (node (lf 8389107741) (lf 103360468910140) (lf 8389107741) (lf 8389107741)) (node (lf 1657395039200722992) (lf 81370034864148) (lf 1657395039200722992) (lf 1657395039200722992)) (node (lf 3187075) (lf 1098997068951617596) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 963883576398102606) (lf 1368103) (lf 1368103)) (node (lf 50033618214931) (lf 666607512983797768) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905775554745) (lf 93464662720548) (lf 136905775554745) (lf 136905775554745)) (lf 6198808649475800924176))) (node (node (node (lf 1677795333) (lf 1135023662652096536) (lf 1677795333) (lf 1677795333)) (node (lf 96218744414351) (lf 122605478903828) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718605909) (lf 9002956938666584981512) (lf 68725718605909) (lf 68725718605909)) (node (lf 3252619) (lf 118758664863786) (lf 3252619) (lf 3252619))) (node (node (lf 1946329107) (lf 7896026211044618059816) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 122606955561002) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66528037642281) (lf 945859281344233484) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440975) (lf 97863514751026) (lf 3440975) (lf 3440975))) (node (node (lf 846764701413228692) (lf 102266795671606) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564847) (lf 14496292932) (lf 1564847) (lf 1564847)) (node (lf 16846315699) (lf 828743701471100948) (lf 16846315699) (lf 16846315699)) (node (lf 107212852920344) (lf 6980075588) (lf 107212852920344) (lf 107212852920344))) (node (node (lf 1384489) (lf 9298276037806919712880) (lf 1384489) (lf 1384489)) (node (lf 8929206032956583854226) (lf 7748299118475156291592) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980599019) (lf 891810587452260388) (lf 16980599019) (lf 16980599019)) (lf 95667175669776))) (node (node (node (lf 11476885643) (lf 7822194192156302082076) (lf 11476885643) (lf 11476885643)) (node (lf 62125695672361) (lf 122610043224084) (lf 62125695672361) (lf 62125695672361)) (node (lf 1827031) (lf 97859890610188) (lf 1827031) (lf 1827031)) (node (lf 3408153) (lf 891813885987192880) (lf 3408153) (lf 3408153))) (node (node (lf 1677910035) (lf 1080956277062631464) (lf 1677910035) (lf 1677910035)) (node (lf 16644513974) (lf 6376095792) (lf 16644513974) (lf 16644513974)) (node (lf 2072811) (lf 134148203970572) (lf 2072811) (lf 2072811)) (node (lf 3277149) (lf 846777891995222072) (lf 3277149) (lf 3277149))) (node (node (lf 1319063) (lf 117660227125306) (lf 1319063) (lf 1319063)) (node (lf 963883583311200390) (lf 108858027245638) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104664461525) (lf 81370840334356) (lf 139104664461525) (lf 139104664461525)) (node (lf 13087637548) (lf 14496366684) (lf 13087637548) (lf 13087637548))) (node (node (lf 57727112224777) (lf 122604673859592) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311307530389) (lf 6789149491433807593480) (lf 119311307530389) (lf 119311307530389)) (node (lf 14020102025498824769596) (lf 103359059558436) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 9298140877041540218896))))) (node (node (node (node (node (lf 155655) (lf 10469212184) (lf 155655) (lf 155655)) (node (lf 89464347826477860678565896) (lf 1004418174752014344) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1098997070630109332) (lf 765686710423339016) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17249050813) (lf 1098981670956531748) (lf 17249050813) (lf 17249050813))) (node (node (lf 9887652990688889487364) (lf 9297933718055750565916) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 1099000914557960212) (lf 3959873587) (lf 3959873587)) (node (lf 12987084341976450695200) (lf 4966350860) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3359007) (lf 101162049536048) (lf 3359007) (lf 3359007))) (node (node (lf 5838921751) (lf 9298275998224501112872) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 134153237332016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2072817) (lf 846758097832935444) (lf 2072817) (lf 2072817)) (node (lf 3473761) (lf 101161244327992) (lf 3473761) (lf 3473761))) (node (node (lf 1269903) (lf 138550948364346) (lf 1269903) (lf 1269903)) (node (lf 4765294601) (lf 115455096930378) (lf 4765294601) (lf 4765294601)) (node (lf 1135041812513980628) (lf 9002902902068126203924) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 94568939520044))) (node (node (node (lf 7158066364012550996100) (lf 783720896249823256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 93464864047116) (lf 129205167038635) (lf 129205167038635)) (node (lf 135804116066455) (lf 801715507442368520) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105535) (lf 6980075556) (lf 2105535) (lf 2105535))) (node (node (lf 13892706439) (lf 927827291588378652) (lf 13892706439) (lf 13892706439)) (node (lf 7852236851) (lf 12818399268) (lf 7852236851) (lf 7852236851)) (node (lf 1990891) (lf 118758664650764) (lf 1990891) (lf 1990891)) (node (lf 3506479) (lf 118760543928368) (lf 3506479) (lf 3506479))) (node (node (lf 1946378251) (lf 136350985551916) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150619963546) (lf 891817741928415288) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16175194287) (lf 765693305077186580) (lf 16175194287) (lf 16175194287)) (node (lf 3482023) (lf 118759872823356) (lf 3482023) (lf 3482023))) (node (node (lf 10805813393) (lf 131956025983066) (lf 10805813393) (lf 10805813393)) (node (lf 16040714439) (lf 14967046236) (lf 16040714439) (lf 16040714439)) (node (lf 16577650871) (lf 118758396182564) (lf 16577650871) (lf 16577650871)) (lf 16107044931))) (node (node (node (lf 4765048839) (lf 13825064984) (lf 4765048839) (lf 4765048839)) (node (lf 26941055082509) (lf 115455096930316) (lf 26941055082509) (lf 26941055082509)) (node (lf 67626072694859) (lf 945830694041976840) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658034785) (lf 93463052156970) (lf 8658034785) (lf 8658034785))) (node (node (lf 10134659219) (lf 94569274638376) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 105014501130278) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047274535) (lf 1098976173398310924) (lf 7047274535) (lf 7047274535)) (node (lf 3342661) (lf 972878686527619122) (lf 3342661) (lf 3342661))) (node (node (lf 51129237020685) (lf 9298276000423524368428) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916332482716) (lf 118760075132988) (lf 103916332482716) (lf 103916332482716)) (node (lf 1990771) (lf 801722102096216084) (lf 1990771) (lf 1990771)) (node (lf 3473789) (lf 118760543928388) (lf 3473789) (lf 3473789))) (node (node (lf 127005338443943) (lf 981901273442500692) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438020455122562727954) (lf 891787497707765768) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303956054201) (lf 103358119936036) (lf 141303956054201) (lf 141303956054201)) (lf 6862945479326081286160))) (node (node (node (lf 92918464454789) (lf 6346436651858344083484) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664260774) (lf 1004403881905946644) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057693) (lf 1098953083654569992) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326211) (lf 93465468289066) (lf 3326211) (lf 3326211))) (node (node (lf 5704491029) (lf 116559507521576) (lf 5704491029) (lf 5704491029)) (node (lf 3825655833) (lf 1099000916034355242) (lf 3825655833) (lf 3825655833)) (node (lf 7449960523) (lf 14496071692) (lf 7449960523) (lf 7449960523)) (node (lf 3277139) (lf 1098976173398507570) (lf 3277139) (lf 3277139))) (node (node (lf 270363) (lf 131953610063926) (lf 270363) (lf 270363)) (node (lf 680003) (lf 14966030404) (lf 680003) (lf 680003)) (node (lf 68727597867093) (lf 846758098772656148) (lf 68727597867093) (lf 68727597867093)) (node (lf 13087506460) (lf 118760544108614) (lf 13087506460) (lf 13087506460))) (node (node (lf 31339370061863) (lf 1004384089891045384) (lf 31339370061863) (lf 31339370061863)) (node (lf 51132995624981) (lf 747672307484622856) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250203) (lf 97863514603556) (lf 16846250203) (lf 16846250203)) (lf 117657408552976)))) (node (node (node (node (lf 1138821) (lf 774711497837576216) (lf 1138821) (lf 1138821)) (node (lf 11342758024) (lf 105012488110088) (lf 11342758024) (lf 11342758024)) (node (lf 12617996332616565440534) (lf 74771354484744) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1056879) (lf 6174572580) (lf 1056879) (lf 1056879))) (node (node (lf 3154255887) (lf 100066027552796) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 6375735332) (lf 133603213598867) (lf 133603213598867)) (node (lf 876647) (lf 6979616780) (lf 876647) (lf 876647)) (node (lf 3195173) (lf 103360267518000) (lf 3195173) (lf 3195173))) (node (node (lf 14429642887) (lf 8855220876281263800364) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 122607492431922) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980418733) (lf 118757188206612) (lf 16980418733) (lf 16980418733)) (node (lf 3162467) (lf 891813888269008952) (lf 3162467) (lf 3162467))) (node (node (lf 1564823) (lf 136353267253326) (lf 1564823) (lf 1564823)) (node (lf 180326886834184) (lf 6376095818) (lf 180326886834184) (lf 180326886834184)) (node (lf 8121147495) (lf 9002956945263654748180) (lf 8121147495) (lf 8121147495)) (lf 11678277678))) (node (node (node (lf 2483101701) (lf 954857684640038936) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695816810658) (lf 105015708942348) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9076798002144061472918) (lf 7305739390291907379208) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056383) (lf 828753594659766310) (lf 2056383) (lf 2056383))) (node (node (lf 26939175854093) (lf 981870487116922908) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094107685) (lf 14497079332) (lf 4094107685) (lf 4094107685)) (node (lf 1990819) (lf 97859890708492) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 14496120880) (lf 3424567) (lf 3424567))) (node (node (lf 10537361555) (lf 9298086849239174463532) (lf 10537361555) (lf 10537361555)) (node (lf 4094124061) (lf 1004418177973239864) (lf 4094124061) (lf 4094124061)) (node (lf 16040911023) (lf 801722100888240148) (lf 16040911023) (lf 16040911023)) (node (lf 3309941) (lf 972886383780216892) (lf 3309941) (lf 3309941))) (node (node (lf 352291) (lf 16643981408) (lf 352291) (lf 352291)) (node (lf 1974479) (lf 134155385634932) (lf 1974479) (lf 1974479)) (node (lf 66528306077753) (lf 801734195516096548) (lf 66528306077753) (lf 66528306077753)) (lf 16912769148))) (node (node (node (lf 13355786375) (lf 786456) (lf 13355786375) (lf 13355786375)) (node (lf 12617883818) (lf 14966030348) (lf 12617883818) (lf 12617883818)) (node (lf 137453853434066) (lf 1098953083654275080) (lf 137453853434066) (lf 137453853434066)) (node (lf 17249018097) (lf 93465468076074) (lf 17249018097) (lf 17249018097))) (node (node (lf 12013723795) (lf 9150359772062875484200) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 122606687420454) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577781959) (lf 118759604289548) (lf 16577781959) (lf 16577781959)) (node (lf 3490121) (lf 972880885550907442) (lf 3490121) (lf 3490121))) (node (node (lf 85837127537679366701088780) (lf 117659421818926) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135011022429847708) (lf 108858027065412) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16577896691) (lf 9002812830075578630164) (lf 16577896691) (lf 16577896691)) (node (lf 3383707) (lf 118761349333060) (lf 3383707) (lf 3383707))) (node (node (lf 100617059360903) (lf 1080983764853325914) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605361361107) (lf 666607514057605128) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153058410315055288) (lf 14495907876) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 9297915697060171284496))) (node (node (node (lf 92368641532038) (lf 8043537106642709839900) (lf 92368641532038) (lf 92368641532038)) (node (lf 26941189365801) (lf 81370236354580) (lf 26941189365801) (lf 26941189365801)) (node (lf 12839492372788973043740) (lf 846758097832804364) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3326221) (lf 97861098684464) (lf 3326221) (lf 3326221))) (node (node (lf 85771907383428) (lf 131952670539816) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825541145) (lf 6375899184) (lf 3825541145) (lf 3825541145)) (node (lf 1958123) (lf 118760543928332) (lf 1958123) (lf 1958123)) (node (lf 3359063) (lf 97863514947634) (lf 3359063) (lf 3359063))) (node (node (lf 221207) (lf 981884780768084022) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 134153237332036) (lf 1630279) (lf 1630279)) (node (lf 112434676557187077582389332) (lf 846758100785922068) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 783720904101576748) (lf 1098987168515031110) (lf 783720904101576748) (lf 783720904101576748))) (node (node (lf 57728185999399) (lf 1004396184519131144) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327672045637) (lf 846751500763168776) (lf 64327672045637) (lf 64327672045637)) (node (lf 2072701) (lf 891813885987192868) (lf 2072701) (lf 2072701)) (lf 136349106503696)))) (node (node (node (node (lf 1138823) (lf 11274616856) (lf 1138823) (lf 1138823)) (node (lf 32438747504683) (lf 81370235961356) (lf 32438747504683) (lf 32438747504683)) (node (lf 135804250415315) (lf 118756382998536) (lf 135804250415315) (lf 135804250415315)) (node (lf 1007711) (lf 108858631045156) (lf 1007711) (lf 1007711))) (node (node (lf 5301985295) (lf 113260167282716) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376418857106) (lf 122607894986788) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1925349) (lf 91266444738572) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 4966613040) (lf 3162407) (lf 3162407))) (node (node (lf 31338296188937) (lf 9297978762848117375020) (lf 31338296188937) (lf 31338296188937)) (node (lf 138001394393243) (lf 122610043469874) (lf 138001394393243) (lf 138001394393243)) (node (lf 1957999) (lf 747678905225494548) (lf 1957999) (lf 1957999)) (node (lf 3178857) (lf 9002956965054864048184) (lf 3178857) (lf 3178857))) (node (node (lf 8191210140627507527822) (lf 131955623329876) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175256455500754599946) (lf 134155384815690) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712130803) (lf 81370840530964) (lf 16712130803) (lf 16712130803)) (lf 13087752250))) (node (node (node (lf 2483200005) (lf 1116987273641295896) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 103360468844556) (lf 1417261) (lf 1417261)) (node (lf 14564376788) (lf 846751501300236296) (lf 14564376788) (lf 14564376788)) (node (lf 1958111) (lf 801731997700866086) (lf 1958111) (lf 1958111))) (node (node (lf 9731956873) (lf 1080949679992864796) (lf 9731956873) (lf 9731956873)) (node (lf 7852204069) (lf 12818645028) (lf 7852204069) (lf 7852204069)) (node (lf 7047258181) (lf 108856349163532) (lf 7047258181) (lf 7047258181)) (node (lf 3522875) (lf 1098993765584617520) (lf 3522875) (lf 3522875))) (node (node (lf 12550627475) (lf 9298122878036193493036) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 122607895380024) (lf 68723570860061) (lf 68723570860061)) (node (lf 70926084153393) (lf 891794094777827348) (lf 70926084153393) (lf 70926084153393)) (node (lf 3449251) (lf 945859282820808764) (lf 3449251) (lf 3449251))) (node (node (lf 1466531) (lf 138555109113976) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 134153237332072) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259417144) (lf 891806189405683748) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 756683904919994384))) (node (node (node (lf 13355901063) (lf 113256140750872) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 134148203995148) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332555817045) (lf 9002902895471056437256) (lf 53332555817045) (lf 53332555817045)) (node (lf 3195139) (lf 846770194608521258) (lf 3195139) (lf 3195139))) (node (node (lf 14161436819) (lf 8855220874082240544808) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 860288695306485802) (lf 135801968320663) (lf 135801968320663)) (node (lf 7584161895) (lf 103358656905228) (lf 7584161895) (lf 7584161895)) (node (lf 3293515) (lf 891810587452407858) (lf 3293515) (lf 3293515))) (node (node (lf 85837127663781805736230924) (lf 136351119769646) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516143) (lf 14965882948) (lf 516143) (lf 516143)) (node (lf 16577880275) (lf 828743700263141396) (lf 16577880275) (lf 16577880275)) (node (lf 878287698908119056) (lf 14496268356) (lf 878287698908119056) (lf 878287698908119056))) (node (node (lf 8486285992611741450374) (lf 9298276025712291807322) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929206034056162730178) (lf 6936642379230459625480) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389615675) (lf 828760191729549348) (lf 8389615675) (lf 8389615675)) (lf 774698307187736592))) (node (node (node (lf 5033271307) (lf 9297915703657241051164) (lf 5033271307) (lf 5033271307)) (node (lf 62125695688745) (lf 122605479215124) (lf 62125695688745) (lf 62125695688745)) (node (lf 778327) (lf 91262015537164) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 1098976173398310960) (lf 3522833) (lf 3522833))) (node (node (lf 954848892909928580) (lf 8855392010868080934952) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136901614297257) (lf 122609640030256) (lf 136901614297257) (lf 136901614297257)) (node (lf 16846250155) (lf 14496268300) (lf 16846250155) (lf 16846250155)) (node (lf 3391835) (lf 7305757431078695960632) (lf 3391835) (lf 3391835))) (node (node (lf 778255) (lf 9298276005921082507318) (lf 778255) (lf 778255)) (node (lf 127008023109831) (lf 122608834658374) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104933028069) (lf 945837291111743508) (lf 139104933028069) (lf 139104933028069)) (node (lf 11543085091) (lf 115455700992082) (lf 11543085091) (lf 11543085091))) (node (node (lf 57727649128485) (lf 1004406080123928584) (lf 57727649128485) (lf 57727649128485)) (node (lf 12544308438262509879316) (lf 74773770305544) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14020102025499227619388) (lf 1098979471933243428) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 9298113855443775946768)))) (node (node (node (node (lf 1204363) (lf 981877083783626776) (lf 1204363) (lf 1204363)) (node (lf 102816082665643) (lf 14965571596) (lf 102816082665643) (lf 102816082665643)) (node (lf 135804250415255) (lf 6789203534629336137736) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105595) (lf 115454895603748) (lf 2105595) (lf 2105595))) (node (node (lf 13892722831) (lf 10469769244) (lf 13892722831) (lf 13892722831)) (node (lf 3825623061) (lf 6375899172) (lf 3825623061) (lf 3825623061)) (node (lf 1925351) (lf 846770192460890124) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 6979878960) (lf 3195179) (lf 3195179))) (node (node (lf 10330428900450345598984) (lf 117659287601196) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260044443) (lf 1004406083345154104) (lf 138001260044443) (lf 138001260044443)) (node (lf 7449731119) (lf 9002758786880050085908) (lf 7449731119) (lf 7449731119)) (node (lf 3375473) (lf 1098979471933538360) (lf 3375473) (lf 3375473))) (node (node (lf 6509830173) (lf 131955757547606) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 122609640112210) (lf 1695823) (lf 1695823)) (node (lf 16577880279) (lf 91262686642212) (lf 16577880279) (lf 16577880279)) (lf 14631329882))) (node (node (node (lf 9933226117) (lf 95663954444312) (lf 9933226117) (lf 9933226117)) (node (lf 33538124898341) (lf 108858027065356) (lf 33538124898341) (lf 33538124898341)) (node (lf 16644776148) (lf 846751502910849032) (lf 16644776148) (lf 16644776148)) (node (lf 8658067577) (lf 118758396723238) (lf 8658067577) (lf 8658067577))) (node (node (lf 5570207763) (lf 9298239962830412316700) (lf 5570207763) (lf 5570207763)) (node (lf 7852236821) (lf 860285396503117862) (lf 7852236821) (lf 7852236821)) (node (lf 6778560549) (lf 134148203610124) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 6980075568) (lf 3195205) (lf 3195205))) (node (node (lf 14698373275) (lf 1080958476085887020) (lf 14698373275) (lf 14698373275)) (node (lf 68723570745373) (lf 122608163520572) (lf 68723570745373) (lf 68723570745373)) (node (lf 13577380161132323209264) (lf 81370840170516) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3219847) (lf 103361073086524) (lf 3219847) (lf 3219847))) (node (node (lf 88859811084653856798556166) (lf 981897974907617358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 63228026183699) (lf 74769206706184) (lf 63228026183699) (lf 63228026183699)) (node (lf 136905775325369) (lf 93465468026916) (lf 136905775325369) (lf 136905775325369)) (lf 85771570872336))) (node (node (node (lf 1677860873) (lf 119853210615832) (lf 1677860873) (lf 1677860873)) (node (lf 131403384971431) (lf 860278798225293332) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398294557) (lf 118756383457288) (lf 51133398294557) (lf 51133398294557)) (node (lf 3260675) (lf 93465468239914) (lf 3260675) (lf 3260675))) (node (node (lf 1946361877) (lf 102265856147496) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651826838) (lf 118760074985514) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7584161833) (lf 118759872757772) (lf 7584161833) (lf 7584161833)) (node (lf 3457359) (lf 1098976173398458418) (lf 3457359) (lf 3457359))) (node (node (lf 87971467575444) (lf 113261912113206) (lf 87971467575444) (lf 87971467575444)) (node (lf 1597507) (lf 14967046212) (lf 1597507) (lf 1597507)) (node (lf 16309182643) (lf 828743702276407316) (lf 16309182643) (lf 16309182643)) (node (lf 94568939094040) (lf 134148203970628) (lf 94568939094040) (lf 94568939094040))) (node (node (lf 26940786663461) (lf 14965792804) (lf 26940786663461) (lf 26940786663461)) (node (lf 8929206034056095482002) (lf 972858892499451912) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599003) (lf 97861501337636) (lf 16980599003) (lf 16980599003)) (lf 8855220860888101011472))) (node (node (node (lf 93468824289419) (lf 8043555121041219354652) (lf 93468824289419) (lf 93468824289419)) (node (lf 62125695672337) (lf 81370236551188) (lf 62125695672337) (lf 62125695672337)) (node (lf 1827023) (lf 101158828146700) (lf 1827023) (lf 1827023)) (node (lf 3424537) (lf 101160036270128) (lf 3424537) (lf 3424537))) (node (node (lf 1677910023) (lf 1116985074618466344) (lf 1677910023) (lf 1677910023)) (node (lf 136351858475176) (lf 14966030384) (lf 136351858475176) (lf 136351858475176)) (node (lf 16980467885) (lf 747678904554389524) (lf 16980467885) (lf 16980467885)) (node (lf 3318163) (lf 9002857885863061717048) (lf 3318163) (lf 3318163))) (node (node (lf 1319055) (lf 119859250413626) (lf 1319055) (lf 1319055)) (node (lf 1035941177349128326) (lf 122608834805830) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9298276040563618513108) (lf 1098959680724041748) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 927836092177694764) (lf 134154915053660) (lf 927836092177694764) (lf 927836092177694764))) (node (node (lf 31339370061833) (lf 891817738707189768) (lf 31339370061833) (lf 31339370061833)) (node (lf 134704470319253) (lf 747672311913824264) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599029) (lf 945859281344233508) (lf 16980599029) (lf 16980599029)) (lf 1116971880478933008))))) (node (node (node (node (node (lf 155659) (lf 981870486713761816) (lf 155659) (lf 155659)) (node (lf 101716168335497) (lf 122610043125768) (lf 101716168335497) (lf 101716168335497)) (node (lf 134154714497172) (lf 801715503818473480) (lf 134154714497172) (lf 134154714497172)) (node (lf 16980549821) (lf 108856349327396) (lf 16980549821) (lf 16980549821))) (node (node (lf 9887652997286160605194) (lf 95667980976156) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 102816619585683) (lf 105014500835364) (lf 102816619585683) (lf 102816619585683)) (node (lf 1585337444088922144) (lf 115454224138252) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3490079) (lf 1098979471933243440) (lf 3490079) (lf 3490079))) (node (node (lf 12282159251) (lf 6715398563727063498796) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 134155384815664) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980517037) (lf 81368424153108) (lf 16980517037) (lf 16980517037)) (node (lf 3490145) (lf 101162049634360) (lf 3490145) (lf 3490145))) (node (node (lf 1564827) (lf 116562057658446) (lf 1564827) (lf 1564827)) (node (lf 7047012361) (lf 122609640030282) (lf 7047012361) (lf 7047012361)) (node (lf 1135043461982748884) (lf 1098959680724090900) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 107213927219244))) (node (node (node (lf 1089541) (lf 819749693805658136) (lf 1089541) (lf 1089541)) (node (lf 102816082649227) (lf 12818186252) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798002144061571270) (lf 9002812823478508863496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056439) (lf 134148203970596) (lf 2056439) (lf 2056439))) (node (node (lf 13892968591) (lf 8043735265026314502172) (lf 13892968591) (lf 13892968591)) (node (lf 3422855189) (lf 6375948324) (lf 3422855189) (lf 3422855189)) (node (lf 1925315) (lf 93464662720524) (lf 1925315) (lf 1925315)) (node (lf 3178801) (lf 108857825738800) (lf 3178801) (lf 3178801))) (node (node (lf 3959660571) (lf 138550008840236) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 1004411580903374904) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040943823) (lf 765693305479839764) (lf 16040943823) (lf 16040943823)) (node (lf 3506545) (lf 103360267583548) (lf 3506545) (lf 3506545))) (node (node (lf 10805805200) (lf 136354072559706) (lf 10805805200) (lf 10805805200)) (node (lf 13893165199) (lf 14967046248) (lf 13893165199) (lf 13893165199)) (node (lf 2039929) (lf 91266444738596) (lf 2039929) (lf 2039929)) (lf 16107724912))) (node (node (node (lf 9597689991) (lf 14227767320) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350157) (lf 14497079308) (lf 33538393350157) (lf 33538393350157)) (node (lf 104576584825608357357961242) (lf 118756383162376) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657969249) (lf 891806189405732906) (lf 8657969249) (lf 8657969249))) (node (node (lf 10403094675) (lf 8043555127638289121320) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 122606687174694) (lf 101717107957927) (lf 101717107957927)) (node (lf 6912794663) (lf 846777889042399244) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 828760194950823986) (lf 3162439) (lf 3162439))) (node (node (lf 51131384569877) (lf 100067235512366) (lf 51131384569877) (lf 51131384569877)) (node (lf 138551150198956) (lf 103360469106748) (lf 138551150198956) (lf 138551150198956)) (node (lf 7852679251) (lf 7305712375291212873748) (lf 7852679251) (lf 7852679251)) (node (lf 3506557) (lf 108857825738820) (lf 3506557) (lf 3506557))) (node (node (lf 100616656707719) (lf 8855419056655101018196) (lf 100616656707719) (lf 100616656707719)) (node (lf 120410953392339) (lf 118756382703624) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153058410315284696) (lf 4563796004) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 92368640737296))) (node (node (node (lf 79174032212100) (lf 6420223628153316507676) (lf 79174032212100) (lf 79174032212100)) (node (lf 1071961176664260750) (lf 846758100181942292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725718556701) (lf 81366276538380) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178765) (lf 1098997067743658026) (lf 3178765) (lf 3178765))) (node (node (lf 83418980732527781374738436) (lf 117659019165736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639543) (lf 105015708942384) (lf 8120639543) (lf 8120639543)) (node (lf 8255266891) (lf 6174572556) (lf 8255266891) (lf 8255266891)) (node (lf 3342675) (lf 9002956961756329164850) (lf 3342675) (lf 3342675))) (node (node (lf 270359) (lf 136351656640566) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 12818645060) (lf 1630403) (lf 1630403)) (node (lf 8389599349) (lf 7748479269057321205780) (lf 8389599349) (lf 8389599349)) (node (lf 774711505823563816) (lf 118760544206918) (lf 774711505823563816) (lf 774711505823563816))) (node (node (lf 26940786663433) (lf 105012487553032) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327135158341) (lf 74770012209160) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250171) (lf 1098976173398310948) (lf 16846250171) (lf 16846250171)) (lf 119856431841296)))) (node (node (node (node (lf 1204357) (lf 783718697226534936) (lf 1204357) (lf 1204357)) (node (lf 101166412513416) (lf 122604674154504) (lf 101166412513416) (lf 101166412513416)) (node (lf 12618104422856248672278) (lf 891787497708060680) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1056863) (lf 6979878948) (lf 1056863) (lf 1056863))) (node (node (lf 5301739535) (lf 819740900531290140) (lf 5301739535) (lf 5301739535)) (node (lf 837769598262853778) (lf 14965669924) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 942187) (lf 134148203511820) (lf 942187) (lf 942187)) (node (lf 3227941) (lf 103361072824368) (lf 3227941) (lf 3227941))) (node (node (lf 14429905047) (lf 9297942734051098345516) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 891817741525762098) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876141) (lf 81370034765844) (lf 1876141) (lf 1876141)) (node (lf 3195235) (lf 118759604437048) (lf 3195235) (lf 3195235))) (node (node (lf 1826967) (lf 138552290541646) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 14966030410) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147479) (lf 118757188665364) (lf 8121147479) (lf 8121147479)) (lf 13087653934))) (node (node (node (lf 1409392645) (lf 963864884028997656) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 101161445556236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9076798001593970114710) (lf 972878683709046792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023663) (lf 91264028901414) (lf 2023663) (lf 2023663))) (node (node (lf 26939175837705) (lf 8855419025868775440412) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094107669) (lf 14967046180) (lf 4094107669) (lf 4094107669)) (node (lf 8929278100447367282850) (lf 101158828245004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506487) (lf 6979928112) (lf 3506487) (lf 3506487))) (node (node (lf 10537361547) (lf 8043735273822407524396) (lf 10537361547) (lf 10537361547)) (node (lf 8389107771) (lf 118760075100216) (lf 8389107771) (lf 8389107771)) (node (lf 16040714415) (lf 828743699055116308) (lf 16040714415) (lf 16040714415)) (node (lf 3252619) (lf 891816086486958140) (lf 3252619) (lf 3252619))) (node (node (lf 417827) (lf 16912449632) (lf 417827) (lf 417827)) (node (lf 1695889) (lf 14966128732) (lf 1695889) (lf 1695889)) (node (lf 13872528070710259515496) (lf 828755793682972708) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 16913031292))) (node (node (node (lf 11208351879) (lf 16107044888) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 6980100108) (lf 1433647) (lf 1433647)) (node (lf 122060489244826) (lf 891787497976676360) (lf 122060489244826) (lf 122060489244826)) (node (lf 141304157634800) (lf 1098971775351783466) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 14161207443) (lf 9297933724652820332584) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 1098983323579875366) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577781927) (lf 101161244229644) (lf 16577781927) (lf 16577781927)) (node (lf 3162443) (lf 846774592655032370) (lf 3162443) (lf 3162443))) (node (node (lf 85837127663781805736280084) (lf 119858445107246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138551150084252) (lf 122608834625604) (lf 138551150084252) (lf 138551150084252)) (node (lf 16846332147) (lf 6936804515414115024916) (lf 16846332147) (lf 16846332147)) (node (lf 3506559) (lf 115454895603780) (lf 3506559) (lf 3506559))) (node (node (lf 127005875364007) (lf 1117012562409160794) (lf 127005875364007) (lf 127005875364007)) (node (lf 133604958691475) (lf 666607514862911496) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153058410180837560) (lf 6174408740) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 6420241635954756255760))) (node (node (node (lf 92368641532036) (lf 756690505747988508) (lf 92368641532036) (lf 92368641532036)) (node (lf 26941189365777) (lf 122605479165972) (lf 26941189365777) (lf 26941189365777)) (node (lf 1826911) (lf 81368424022028) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 891810587452260400) (lf 3375377) (lf 3375377))) (node (node (lf 954848892909928580) (lf 136350717116456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639529) (lf 108864469516336) (lf 8120639529) (lf 8120639529)) (node (lf 2056427) (lf 108857825738764) (lf 2056427) (lf 2056427)) (node (lf 3424599) (lf 1098976173398655026) (lf 3424599) (lf 3424599))) (node (node (lf 221199) (lf 1116992771199860790) (lf 221199) (lf 221199)) (node (lf 5839118407) (lf 134148203995204) (lf 5839118407) (lf 5839118407)) (node (lf 139104933028083) (lf 9002857866071852417044) (lf 139104933028083) (lf 139104933028083)) (node (lf 878297596391964716) (lf 6980075594) (lf 878297596391964716) (lf 878297596391964716))) (node (node (lf 57727112241161) (lf 105012487651336) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995510293) (lf 74771354386440) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926889558109) (lf 118759604289572) (lf 70926889558109) (lf 70926889558109)) (lf 138548129792016)))) (node (node (node (node (lf 1204359) (lf 927833887449874456) (lf 1204359) (lf 1204359)) (node (lf 25841543503883) (lf 122605478772748) (lf 25841543503883) (lf 25841543503883)) (node (lf 119311441748119) (lf 74772965097480) (lf 119311441748119) (lf 119311441748119)) (node (lf 974959) (lf 1098987168514752548) (lf 974959) (lf 974959))) (node (node (lf 9731956875) (lf 116558702215196) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 105015977410596) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990885) (lf 93461709930508) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 115454224400432) (lf 3211559) (lf 3211559))) (node (node (lf 10330320810210796666888) (lf 102266124582956) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 102816351084699) (lf 105015306682418) (lf 102816351084699) (lf 102816351084699)) (node (lf 7584211023) (lf 6936723450620822208532) (lf 7584211023) (lf 7584211023)) (node (lf 3211625) (lf 118759604584504) (lf 3211625) (lf 3211625))) (node (node (lf 1318945) (lf 136353669906516) (lf 1318945) (lf 1318945)) (node (lf 12175328513094792527882) (lf 122610043732050) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712130791) (lf 1098959680724238356) (lf 16712130791) (lf 16712130791)) (lf 13826023502))) (node (node (node (lf 4630683653) (lf 1135001672419213336) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 12818350092) (lf 26941055131685) (lf 26941055131685)) (node (lf 136354006221012) (lf 7305757404690416893960) (lf 136354006221012) (lf 136354006221012)) (node (lf 1958079) (lf 828753597881057318) (lf 1958079) (lf 1958079))) (node (node (lf 10805715081) (lf 1116978477548699676) (lf 10805715081) (lf 10805715081)) (node (lf 7852204053) (lf 14966128676) (lf 7852204053) (lf 7852204053)) (node (lf 7047258149) (lf 14495907852) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 14496268336) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 981879283209945132) (lf 14698111123) (lf 14698111123)) (node (lf 4094009373) (lf 1099000916973879352) (lf 4094009373) (lf 4094009373)) (node (lf 1657395039200723048) (lf 945837291111579668) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3473785) (lf 118759873019964) (lf 3473785) (lf 3473785))) (node (node (lf 3020234789) (lf 8043735292514105196622) (lf 3020234789) (lf 3020234789)) (node (lf 50033618231379) (lf 134148204068959) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710125199416) (lf 93463454760996) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 774698303697911824))) (node (node (node (lf 13356032135) (lf 981901273039798296) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 134155384815628) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 68725987057755) (lf 74773770616840) (lf 68725987057755) (lf 68725987057755)) (node (lf 3219847) (lf 891806189405896746) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 9297942731852075089960) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 1004403883382341674) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7584161893) (lf 891816085010481164) (lf 7584161893) (lf 7584161893)) (node (lf 3342667) (lf 97861501485106) (lf 3342667) (lf 3342667))) (node (node (lf 103914386186389) (lf 138550143057966) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564859) (lf 115455096930372) (lf 1564859) (lf 1564859)) (node (lf 16577880243) (lf 7748461254658811691028) (lf 16577880243) (lf 16577880243)) (node (lf 10939924496) (lf 14496366660) (lf 10939924496) (lf 10939924496))) (node (node (lf 8486322021408760414342) (lf 1135039055815114848) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8043744303020015894674) (lf 666607516205088776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255135803) (lf 846774590507466788) (lf 8255135803) (lf 8255135803)) (lf 8855211853688846254096))) (node (node (node (lf 5033517067) (lf 94568469331996) (lf 5033517067) (lf 5033517067)) (node (lf 62125695688721) (lf 1004418175557320724) (lf 62125695688721) (lf 62125695688721)) (node (lf 778319) (lf 93461307228172) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 846777889042399280) (lf 3326229) (lf 3326229))) (node (node (lf 116558702747780) (lf 9298113868637915480104) (lf 116558702747780) (lf 116558702747780)) (node (lf 12416630952) (lf 14497079344) (lf 12416630952) (lf 12416630952)) (node (lf 16980517099) (lf 14496366604) (lf 16980517099) (lf 16980517099)) (node (lf 3178845) (lf 972880885953560632) (lf 3178845) (lf 3178845))) (node (node (lf 86441664369572614215221262) (lf 113262180548666) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393151111) (lf 1004418178912763974) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104933028053) (lf 118757188468756) (lf 139104933028053) (lf 139104933028053)) (node (lf 11544059948) (lf 1098993765584699474) (lf 11544059948) (lf 11544059948))) (node (node (lf 31338833158153) (lf 105012487815176) (lf 31338833158153) (lf 31338833158153)) (node (lf 12544308438262509764628) (lf 1098953083654012936) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 114852675792889672658288700) (lf 103358656905252) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 981863890047156240)))) (node (node (node (node (lf 1597579) (lf 92365419511832) (lf 1597579) (lf 1597579)) (node (lf 96218878664843) (lf 105014500835340) (lf 96218878664843) (lf 96218878664843)) (node (lf 135804116164807) (lf 801715505026449416) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105591) (lf 1098993765584617508) (lf 2105591) (lf 2105591))) (node (node (lf 11745222795) (lf 131951865233436) (lf 11745222795) (lf 11745222795)) (node (lf 7852204083) (lf 14965833764) (lf 7852204083) (lf 7852204083)) (node (lf 1990887) (lf 93463052107788) (lf 1990887) (lf 1990887)) (node (lf 3309867) (lf 134148203774000) (lf 3309867) (lf 3309867))) (node (node (lf 10330428900450345582600) (lf 119858310889516) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 7010609527555859234970) (lf 105015709040696) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16175194347) (lf 765693303735009300) (lf 16175194347) (lf 16175194347)) (node (lf 3408241) (lf 1098979471933636664) (lf 3408241) (lf 3408241))) (node (node (lf 2214797329) (lf 136353804124246) (lf 2214797329) (lf 2214797329)) (node (lf 43435743043599) (lf 122609640210514) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880247) (lf 828753594659684388) (lf 16577880247) (lf 16577880247)) (lf 1597536))) (node (node (node (lf 1105927) (lf 12214255640) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 122608834625548) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794139) (lf 846751503716155400) (lf 1794139) (lf 1794139)) (node (lf 8658067569) (lf 1098969576328986662) (lf 8658067569) (lf 8658067569))) (node (node (lf 5570224147) (lf 9298275991627431346204) (lf 5570224147) (lf 5570224147)) (node (lf 7852040213) (lf 860288695038050342) (lf 7852040213) (lf 7852040213)) (node (lf 2007269) (lf 828760191729549324) (lf 2007269) (lf 2007269)) (node (lf 3227973) (lf 134148203970608) (lf 3227973) (lf 3227973))) (node (node (lf 1286173) (lf 1116987273641721900) (lf 1286173) (lf 1286173)) (node (lf 103916399599773) (lf 103360468959292) (lf 103916399599773) (lf 103916399599773)) (node (lf 1657395039200673840) (lf 1098959680723877908) (lf 1657395039200673840) (lf 1657395039200673840)) (node (lf 3375485) (lf 1098981670956793916) (lf 3375485) (lf 3375485))) (node (node (lf 88859811120682653817520134) (lf 1135020364117311566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438020456222141603906) (lf 74770012012552) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303956283609) (lf 1098971775351734308) (lf 141303956283609) (lf 141303956283609)) (lf 9150287701274697891856))) (node (node (node (lf 2751602697) (lf 1135026961187029016) (lf 2751602697) (lf 2751602697)) (node (lf 131403384971407) (lf 1004396185324437524) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718605853) (lf 1098997065461956616) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 891806189674348586) (lf 3285391) (lf 3285391))) (node (node (lf 46731190542357) (lf 8855274917277769089064) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 122610043404330) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8121032745) (lf 103360267517964) (lf 8121032745) (lf 8121032745)) (node (lf 3490127) (lf 972886383109128242) (lf 3490127) (lf 3490127))) (node (node (lf 103364831715482) (lf 116560447045686) (lf 103364831715482) (lf 103364831715482)) (node (lf 565315) (lf 6174572607) (lf 565315) (lf 565315)) (node (lf 9224480056519836713138) (lf 9002839851673342902292) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 107213926793240) (lf 134148204068932) (lf 107213926793240) (lf 107213926793240))) (node (node (lf 31338833174565) (lf 122607492390962) (lf 31338833174565) (lf 31338833174565)) (node (lf 1744981) (lf 666607517815701512) (lf 1744981) (lf 1744981)) (node (lf 16980598971) (lf 945853783786012708) (lf 16980598971) (lf 16980598971)) (lf 100065222246416))) (node (node (node (lf 24740957921293) (lf 774704904257503260) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695639569) (lf 122605479362580) (lf 62125695639569) (lf 62125695639569)) (node (lf 1585337444088922204) (lf 103358119837708) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3490073) (lf 945857082320945200) (lf 3490073) (lf 3490073))) (node (node (lf 3691192343) (lf 1134999473396383784) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475176) (lf 6979838000) (lf 136351858475176) (lf 136351858475176)) (node (lf 1925293) (lf 81367081975828) (lf 1925293) (lf 1925293)) (node (lf 3375457) (lf 891813885987291192) (lf 3375457) (lf 3375457))) (node (node (lf 1564833) (lf 12483035194) (lf 1564833) (lf 1564833)) (node (lf 1035945575395639430) (lf 108864469794886) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135043461982863588) (lf 972886381095862292) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 927848737165393964) (lf 134154915053672) (lf 927848737165393964) (lf 927848737165393964))) (node (node (lf 57728186064937) (lf 1004411577682149384) (lf 57728186064937) (lf 57728186064937)) (node (lf 134704738771093) (lf 765686706665242632) (lf 134704738771093) (lf 134704738771093)) (node (lf 139105067245757) (lf 118759872757796) (lf 139105067245757) (lf 139105067245757)) (lf 9298275985030361579536))))))
set_option maxRecDepth 524288 in
private def p29727 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x111a207c475081d103623a840c882311d420843a388ee0e8a1cac36307290e661b1839887270d8c1c943c586ca0f12822c471090511fe238847e890311c4240502b86ae40aa078c47901e1407e0d8901ea02f0d5c80b502386d2408a7f0c4d11fc13fbe0d18fee9ff313a47fc4fe58aba3f927e1c35f1f853f260268fc89fab11e47ea4fb586b63ed27d8c3571f6109961ad826484d70d6c13543ab88fa0eaa115c1b3045508be0d9822e845b06cc116444d88f211327cec1b51f390b661ac82d885bb0d6416e42df86b20b7a193c357064d0c861ab8320863f0d5c18f41d78362075a0e9c1b103a507660d881d8846306cc118428f836a0a3a149c1b505250f761b483dc87af0da41eb41d1836207421bfc36706fd10be23d842e885b11ec216442b88f610aa16bc35905ad0b6e1ac82da852f06d414b4291836a0a4214ac1b5052908ce0d9823287030d9c1c0437d86ce0df21bcc36706f10dee1b3837a87b70da41ed442788f6109a214c47b0851114623c8450889f11e4227445388f2114a81bc367206d0f561b483d49f8311ec7e045cf836a173a32dc3590cb5410e08c90418e0619f639a867c84cf07440eb84cb04cd40fe24f857e8d331cd434c46ad8e6a1ab281ec13102b540ee26785c8a07313dc28084ae84c318e41308194a06f015c26883809d1b028c04f8024997334ec7468143197140d613c827b0fd536266c483eb07ce35da6c4cd8907e63d321ecc36907b140ce1f58f4ea063025c0ca502f8c8a118c5e4902d833a1c2c0a786838d721a0a815c5df0641405680a8e091a0e0f94706448788e2121a814c5210a3e12ba7bbc7030e671cd43994bc988e20674231848297773ddc5e4814702922eea5e4cbdf02862f227bbcbd51782051461e4f5d9b2e3d741f48f7687b315741ec5027825e0652812ce9f1a7e0fa475a43d981aa0f62191c35706451a8635b86a0a047032c1ed5021a03a407a21bc47b086d407e02581d687ab11e423d83d4a03b133c2658638a03709dc4aa501986d2032c1ec50178bbe0c8a80ad0151a160f84687501587de0fa470e501386d20f62808c4ed095d403e01d806a8dcb0b74085806a8d471b94351500d811a095a805c1a50682401a192c357064940261ab85df0649401e098815ea00b18f42b385f684d30d6c134500384ca40062968529095d3d9e0d6807304353d167b38f57070e3d127b3c389070a3d9a7ffc6270c3a17327fec63f0bed3fee1ab854f0aa60c827fcc1ad00ee086a7fbc5810aa2100a361c6fd0d853fd625f86070afd19de35b867698c7316463183e718913fce24e849f0bd53e7e2688f9e9fe303940a74fef88e2191c2424fed8bb6192431c4feb86ce11f423d83809fd301dc10c4fe784ea1f6a7f2c0d507b90b0e1a982c29fc70d9c02880a707013f861638f9e9fbf00947d1828b05b53f7623d8fa5004a04b40ca4fdb8e9a1a8a7ecc7011faf1d0c34045db8bb6176425741d5836207527cfc1b11f3d3f562f083cd08a11c1e38487068bcf0d5c2f3851f0c713f4e23c83570bd218e27e8c5770c11173e2ae80d50525058e2a684af0b2e160a0b0c16102f2058a034cf1900d23f3461745cb8b9e187c2e54fcf8dda1d3433c4fcd87123c0a6acc1fb037101a678180691ab13f2e0fa823703713f2624c849306f935666f784bf1e363f2401d82bf1ab13f266f78fc9097e3c6c24d8499004a0afc1548d5901923b127e4c04d1e163f1e1c18f028d9f37bc1548f1a8cb7169408782da80d33f1c3678ccd1bde01a41228e8080d3333435f865b0cd212c4038806901093f1e01c8dee8d9f1b3c25f8f1a8d9f0d7c258836b07da3c5a331c6cf0e761aea034c6c30cc61a446f780ab002a00340dc81db00d230bc0578e809f8b005400680669f8712e401b83f306d53f062d2810f08553efe0ce817709061a143a686fe9f7b1b3c39d86669f7719fc38487389f730ffc0374fb782fa05ec134862f05b93ed6292826881ef0d4c07f8591058a16d4355874d0e6103c62ee845080df03dc00780f080db01bc005806c9f673eb40764fb18bce0c827d7c4af0a62153c31c4fad818e03140ca4fab86b6099a7ccc47d0a5e0eaa38ec1b51f311c5e30d853d0e961b963a6871c8d8f1cec36746538ca61b1a34dc73b0d35197e32f86e48caf195c38b46d58daa1a7a34bc73d0d2d098e1ad82628dab198c36a469d8d2e1cf434e46958e761a527d4c0cb07f603d27d3c7050ce31c943384fa5821204340124fa38216041c0124fa18bba04cc2284f9f80ae075a7cec0c90525161e0318065004916062c384970b013e6e7cd896705c623ba7cdc2e705de23624bec97d05e20b9c41f497d92ce0b94428497992f225f4195891f08aa24824bec97f08aa25f24bcc91b065625e2788cf0307c23c427ccc0c90aa60a4a7cbc17b0306057a7cac17d030a057a7c9cf1d057637c27c8c3ed07c23c52628c383071231427c6c2c705f506e60d481b89f0b06c424f828903b13b267648f851f1a381414d8ed29d933b247c7c2b105320ab46f34f879f0e0ac41568dd29f1b0a7c15a8dd69f171e9c3ac82770f1d3e266e282a91cd53e167c28ec99d920a9415d8dd49d9337d41508ec89f0f370c15d8e869f0b37a476182a91df93e0e0278053032900ae0158f83005200b46334f8380562f340188bba805700ac01780351779) (ReplayFast.packedGroup 6 0x42928aac09701320092867c431219d454e2d182dea2a3190422b9044a29f068c243514d8b260414162508d867a0854846514b8202163c20746878d261a1a754cea9070a3a7247bc46511ed45260fb8dd09f973f2c2fd5147a28e45246f981f31d09452610081fb1b85451e6048c3103ea2faa8a2c7030e0a1ccc38c85b50c2e14da358c48722821ac4385514388be11744e5513385d644ca8a0c2eb01fe44fe2c882c498e31c0c243493b828e0524638487d90fa24ec22c888490fb115c232887ca27b1364482513b821e10ba405c457101544e62e98fdea26f068408e51358b1e16c2899c0ff225544c6096815a81a7034c0678194a25f057c803812f046144b6006801500d544ae322907b834241ea7fec5d308b63ff2894c35702620652893c1310649449683c90f70049448e0e0826aa24308fc545511f825e4476050807c9c873714658823f1c85446e0ac8faca23343cc764511789e208ba853c341214d44560989016a227028c0e68268a0bf068c82f5111878e10aa887c4bf0afd443602081bea1c714bc871510b83160b7a884c05d0239441e2e985f8a20b09dc29d51038552306a880c03b00cd43fe08382d6a1fb0e8487dc6dd0e0943e619f9006a1ef04b4074815ca1eb11840d090ee8c37041430d50f381920a3a878c10f085943be82290ed9f9617da30dc47506a2164c14282c30d62186a875c3dd080d43a62bf8406a1571b6437690ab07453f7e3208fdea1cf3a3413450e586d2113a871c0a704d1438608e81730165430e07f90c2a1bf04ec22950dd8076019c844c01701d919ee33d814aa0ef422436d4fef8d0605423a0c27d0c823fbc83b87050c261d0286dc6830bed12162328484a1b3087c7d550d786a21acc332830501f20a0c16d50d581fe0462868c1c104ca098c31790d0a1a7070413490d183160b72867c3c71f814336268805706fd432e10e900d814e4032864c085218f19b436241238cc21a7a06dc0db0245431629783b2a1870b9483e50c18cae1af284cc357213142fe01d8729004942f679d8d6907e63c9285dcfcb208942e6266837ea147067406f90a3179142de06480f2a16b12542528582850f088c14350b38dde1c0a37ac6f50e010a1e1438024a16304b40978586860f049c18350af8d4614ea856c12d025e0092183c335060d42ae30b8410a15306ec16e4fe989ba017c7f450a782624022852c4872147410408f50a18a32427e3a08704a13b167431c509b8a3a0e8284cc5e30646155e2ab8638a12f147412a50958cae1a32848c1312121424e0268066a12308743a4908f8c520c92846c127060f1754183508b89e208b2365c6cb0e0942263778410a10f017405950858bba4172841c0f901ae045a827d04f0a7542063a3907f8e0e11fa83ec1a300ba41ee2439041023941e6075815ca0ef191c7e88feea0eb098c1348529046141ce34986c4a0e33e8c16e506f812a0e8a836c5e908a1048e091814ea0d70dbc2c98105082141a60e0897ca0cf178c09a828d064d419604d8749843a3eaa341c6830e91175e09585d7060d11260958448a0c703e40ca50618096075282fc0b30ce21c14243505d8266114a82dc6070811416609e85e908a5415e06f814e8a7f18bc21645398a7e183429c505581363eaa829c09b2041414628b836f074519ee7eb867aa09f411c243504d86de0e2a825c1290ba60edc2235049a08a411e38387268ceb19d405950218a4a3eaa806c52f1f55400e28e82569fd302cc33a853c9fcf197c3604fdfa08a3f462fc8fcb8e261c027dfc1ef1ba13ede35086868ea31c3437f4729808e01240ca46858cc21a1233ac6750e511d3e04780b28e9b371c25c8dd28e97190423290448e870f9c69947418e3214ea39ec52504c91ad635a870a8e77035439ac55d05291cbe005801701e909861ad82608e570d647ef472588e23efa133c1b104cd1b961ac86e48e470d6c801471b83624082241c645090503de17580f68e130d5480646fd84fe3f9a36fc4e91fd11ae60bf8fb6878719247e8439b896e3f2a12ac35504a9086e0d6821a843306b410c435386c60e6a162c353058906fe0d581be837b06ac0de425786aa095a1cbc363072d09661aa825886d70d7c1b5437386ca0f0a1b0c36106e50efe1b283be87830d941e0444988e611221d0c47707411a0635c86808d6b1ae435a46b18d721ac233ac6b90ce905de38481768d9b1c2436f46738e1219ca35bc7090d9919fe384867e80131adc00446938d6e1a4a336c6b70cd9198637e86608cd71bf433547198e4a1c8a36ec7250db91b2e39286ca8dd71cd437546ef8e6a1bba364c7350d911c4e3a187408deb1d0c37a46e98e861ba2386c74d0e1919963a686648de71d3437946ed8e9a1bb236cc74d0db11ace3a686b28d571d3435547118e361caa37dc71b0df51be639786f88da31cbc36846698e5e19a2354c73d0d511a2639d86888ca31cec32846e18e761b8230dc7510c351c3e3a7861a8e1b1d2c30d44eb8e3213aa248c70f09211a2638684908d0f1c4c24846858e2212420bbc68702ed1a0634481768ccb1a140bb40098cca0022330c6610011197632e80088cb3196400446558caa0022328c651001112160ce8471090a1c043a18681024e053c3a085d50bee1bfc3a686b305560c12184c35106110c161a88304860f0d44183444788e6)) (q (ReplayFast.packedGroup 6 0xefc08086c10df6411c45585ef10bd2b8e3328a51011e020a42fca830c5611ec23e8acd08d604fc1c2885f01d92b360d089cb823219f463848ab8e2212e423d8a3f0ad920ce1f983e710662a0a430c47b08fa474242fcb351701212e8f28ab6907b11e445589c908b2272a41dc553052920de23d8434906747645cf472d85562a0a048c09101261942315c181031211e45d7862b100e0574419862b175e218423c885f08aa216c42e872c90672ebc23c884d08ae212a396ca51156e4794396483186160d1a396cbaf0c562ee45a4872d1506479c55b82a9163211e4403883710620cfc12590f3058e20ea418c4791062115c419483b95c618d40c98acd04d620ec22b8b03107920ee23c883b1607094458151e7975e11e43158bb910be2adc1548b19157e2e7c8f1c44117212d265dc8b4905762ada396cbb9057e2ada315cab70e5a2a0c31582bf177118ae303862a957f11ec23c91d48e5b2944288872d156e2ebc55f91e308b2479441951e388f247944184abfa3ca200a39ac039157d1cb655b872d163218ac154860717711cb63158a51068217b45d780c9052a1cd42a28553173e2ee41f18ab7097600c48f185a70ada1cb4361836b16d5478e23d91e2a3cb0914581462b830206240af862a90bb0ffc5d3462b90ba18ac31191e50c112cd6005837a90bb2d2454182b9156d20de41b8bb9208e2cd2403c80723ce2174232885ea3cf116422f8860a3c710ec5d34837966a2ebc23c91e323ce2adc15682b305362d245418b190aa603245288295067e0c2c571823f106620c422b8836a3cf2adc59a82b3150647967dc8ba6a3c72cd43038b49055a2ada84bc095212d478628283b2a08f0ad455b466988f610d45d3453da08e14f232cc6690cb1477e0b38486a3bb2e9c503838916b9278e4f18a50a3b7012c03551d988f611e48eb43d58aa20f528ebc0cb07ad47561b48fe4a3a711ec51fc5a70875288651f903714414746026837a93c711ec23e8383147e0e241bd804d13c517ee32085faa39f22ac22b88a6a39b17a409e8324a3970cd442151c98362082a405c47108c2159424188099eee16c2403c807101620228e3c64d0b99471605b83b2a38701140de4bd197a20aa41558bcc97a32f4415f8be8a383123c1e251bf8bba11328dec49f03ad425684a81b8a37701d404251b9887a46dc3268638a36f10f42cc8434a36b131402081bc8d2f0b1c0eb46558d2e19528d9c2c7052546c62d2913aa35f00c40168bc2a35b088c09c831ea3173f9c1b5518783ba06e28b4c039097a0daa5bfc35722d1152e061854b07892d8625f858496170a84585412382463fe25a5c62506b218cc2e382fa963f1b141b54b0f8d2a06f2567cfe706e52afe50f81b895430d5c1ac8abe94d70d5c1ac90f294470fa41b54a1f959e1a42506c2bf14d527de50f918713ed27f603a8441073127de4fb8a0d143e45fc5878383161527de5508a1f13ee08d48cc89fd144608dc51349fd943e08d48cc8aa1048a08fc56949f7941a287c8bf89f700b22dfc5a549f7963e2a8450684b7143e45fc5b081b903b6457c4fe89f696c32c7c5508a0d143e45fc5b089fd0706462c14d8b2496c31a443358a1f146e27dc5a8804b010a02240558b61028a44045354aef87062bba58fcaa1005a00e414d89f7143e462c58f519b87f21732506ca1f141a462c5998aa10536466a506ca0d16fe2d9a8d5c26f12a546a60259100a34f199c363839695432a6c50f917f1541469613b883896ff287c8bf8389070a2dfa8d1c35706b646825a8c07516a1468612684f104653ede2748fb71ff1467e34d821aa33b0bac48849fd87060e244fe519ba30e2c5a8ccc35706b20d6c8bdc22d22f608aa5a5cb4b070e27da8cbd197096e12d454d519796ce12f455a5105820244d47ddcfbb02311c2613b91050d461c228cac2771295464e1ff85cca32312942bf4aa1956a0e0c550518f8aa2032c1fe9012a31b002c00b80f2a317081c8af42f986b20be28c4c2a91615461e1ab835906b64616148828f093e005c0ec518380e602128c0c4e9072d45fe1ac835b22fb134402b81d8a2f7127400a81d8a2f3169c21e4acb80ea2b2a8bac41322d701341bf516580ee13a41cc516180ea0222567c6c306d51986021866095971a443358088958b251c1758838958315442be4a8786ae0d6c8454a1f943e2a1a55fc55305212af6039808894bb00740794a1fa2c2076c8b58abd054e0a841548a5d15822b3c8bc8abf159612dc8b28a1f006206e4562868f8cd21a3a8b2c35722ca01ba562c13f143e022403a8ac4957f45ac55e829b22ea2afa8bcd16b157a0aa456782a115820d5c11a9168a2ef170c17d517586b20bea8b9c5a705f545c62099018a2df00ec1fe916d819603ca8b5c35706b20a44879855314ba0afc56742f9a2c60be28b4c607068d459e1ac82f6a2c718941ac863305ee17228b0ca8722c22af41ac829b22c545962bb8348a2c70bdc55f516186ae0d6414890f30aa6297456782bf150d457e1ac835b22bb012c0e851058a3244121a8c3510baa1c328adc49f06fa0f4a8acc1b3036209921e9c3d3085d155e2ad8556a1b3009474690d8a1fb15cc2bd9000a137025484d46f18346023c87e84868dbb06940af460d811e1bc437686dd0dfe0e8c306914ea0db04f483650ef8c8243ba8abc1a100ba) (ReplayFast.packedGroup 6 0x2fe25b8d58817712dc0dc409189e208c201fc651077a1a22002c007000a29bc01f8a7110c20e244f2403f870629ba002c0bf0122001c221885f007e0d7c25a8033000a02ec5c38b9507c2151c1b586bb01821a240d48aa8818311ec23e84c509862b1c81b8b748177001c25a80c1071202ea060c03307c227f4331836a8177001c42f80ba800b02fc0488443007e001c42f8005071202ee502886107062dda002c0bf0122110c01f8007000a27840488005017e110c01f800710c20e0c5ba4005817e0244221803f0066001c25a83e106d61aec3708695091e1234311847b0302062431884e9088222ac1e28005017603045728b1b15760e24509803b087617240bb80ed15a2057c0f181bf06160b0414740c1891e024405f8443007e0f840198007096a0dac35d86e108820f1405d86c700ea0e5445584e90d821bec38886c50cda138c060846f23a615b42f8838913e227d44f683630616092c006823088df01d423d8059007628fc1b143bb8cf21bb420843638ada17bc076813f0112020c23582450207023c82f40c1891e024405f8443007e0f840198007096a0dac35d86e108820f1406083bf020602ec3638075072a1b0437d87110d8a19b423783630076474c2b685ef01da04fc041846b011e068c24386ff13ba19921b1c091017e110c01f8007071227a201fc03f16a9030e5619037169d00fe5b8885f16b20f8c2a38007096601d431186310776172401f8b4f070e130c4fd8177158606ac0228363161a13ac061436382ee2b0c0d5803b00ea06040c480c901da04fc0af8363051e146c275c031153d0d8e1b184ea8a370b0417a806d01562a7c04181e30cce1a540df44eb86060c2c56d8a9f047e3eda01fc85f16b2110403a847b0302062423c847d206e0de41bd8ac3093e002c01f8017009a06ac4fd802903de030c58682951f3a03b417a815f067e0c2c4638a9f047e2b6a061c3631156030c32e444381222eb48ee803b155e0aa458a8abf01920e6e20080f282ef00ec10391da817f02fc5ce885f174902fe04880bf000e2ecc1cd8b6509660f7c1b586bd0cae1b1433684430b4e05dc1c48a0a82ef2e3c5b2807508fa05dc29983b30156021457e8245156505de0bb84e10706076c5be804d201d110e04880bf076a10041ddc47b08750e6e0198b6482ef11ec23e84c509862b2481b8b7c81230e6c0038091017f20dc5d24091812202fc1f0883716b902fe1ea847b086a2e5a048c09100ea0f5405f844116b212d4019836b0d8a19b40bb8089027e052422f8b430c0e20f21b8c4f10a2502fe048807507aa02fc5ac84b500660dac35d86c50d8e19b41cc83bb011205de555824515e902fe0488181031211e405f817702be2cf40a488a682ef11e423d89c10f6211f44db84bf00ea0d8c3038a9f0b0a00c424f8553161a22ac06186e7001200fc1b88feb169d02fe23e8479136e271425f809100ea15840c0818908de12d4019836b0d761b1436086c70dc219b437d89fd1156123c27383c5017e03041dd88a708da020c0af85ed0c82023c0d183290bea16143a3855313be05da1ddc09109ca11e44e2813f029205043348465107a181c2828a99138e09141dcc647209d02461ea8b87171e2d5425a803307c20dac35d86e1097e02442a58b110aa6161430386a102922d02048cb8f07aa2e1c1f08033096a0dac35d836508f611f4221892f138626e43d983b9077602445018b7509860dc434486510a3601cc1d086cd09d5280e23d847d06f601344f0c389140524be5c784bf08b21a8455485850b02154c588829b1656170c5c546a183020624288860702be2d04554824910f519a623c8669138a24bc2328511139119a623c846308ce24dc28889d08737001c0c0818907be19a453f8a7502ba01d44f08a6f096a00cc1b586bb0d8a19b43498089029229a4350824b14be29841cd8a5a93c319a452d824514c122ae220854a8d43181c37086c707be0d343508a77088227f42a584e914c60c2c52f46a187f229ea334c3ff174a001c1ef83fd07fe19a456f8b8b09d222ac5ac844113fa1b5c36986a10cbe152c586885d06063d9c11f8a9e915713a425a803306d61aec36286c70d2627f4555839b15e921762a9884b81920a52334c3fd07be001c3348a9f15662aac55484b500660dac22080750d761b1436086e10cda1bec2a58a910aa6032414a830b15320524044833908d919a61ff83df000e12dc018866916ba0dac3628693037207d457c4833858e1c72334c24515f1001e528884b0cd2001c42e883316d62adc25e8a51006619a41ef836b16d6294401986c50cda022403a8b9090bb2174541483394a205145d74007800e2daa32ec65f0cb9001e5dc800707be20ca003c00700722ada396cf770b69001e396800723c62eba396cbb908f611e43964007977211ec23c80070e5b2e7c1b48fe516322e9c396885f87f64762003c007175d18ae08081a10c8210de8219044800f2ee425c836b0d761b842a383c5017a0304003862b077e040436087110d8a19b44f0862308de18c423c847d10be27144db8ba7034210dc2d385c90ada0b84232811915c619e242fc62b177212e41b586c1076a151c35d86e1077e0f1405e8a830176040437d840110be016401d904701da04fc236846b0bde41ea42fca0f09720dac35d86e10a8e0f1405e80bb0c56))) (q (q (ReplayFast.packedGroup 6 0x258a913c6370c6a18bc16f9225862e06524b0caab20f603e407f810112c2038c216843112bd488e26c8b74a44313644b3521f89b2267a90ec1a10a2a2dd290dc27112a1486613884d912a92dd63238b75090d485e0688194a42b081c24d84992362043c16f80d50e76089c2c3521392424846323907aa41f480c1065207887a0f1c21d4af5892a124c57a9206a41b04f409a83daa40f0ecc29791ab240e248a905c10f05b9482632180f6a40f3e9c8504b0f961e1a2a902c01700cd1ade35b87269f4f43148d540b18346121c7d380b0a387131c8e1520383820bea162c6ab058948066c882a71dd147fe06891cea3fb0b9483d4fd980623f648c14fef806200047ecc68f03712e460948fef220d243623288f082cb2f445f182a7184d054e0a9816502a9232e3228aaa823f16dc39c867f0237047c0b3811a8faf05b40a747cf88ca1b7c7ec81548f871f0c3e788cb0fae09cc4864b8f97222e3c49151fb936626ac44f8981206f19042424fe3a06e3f8c13151f986fa028c1314af9a3c6015c57c51f7908209f48f982e70fbd47d613e87e2a3e709f43f651f1826a161a4b9cdd50556340a431c1ff03ca369a420c86305e20b9c420486392e60b9443151aba35609f413887da96872d3c1388b4323df0bc441c51ed91b20b9440a42f391da0bcc42751eb80a6075a8f4c8ef04f626c270bc227068d342670b8d090556376a8f3c049085d40d621e87cb817e10ea3e1c7cb04fa09c413d87c297232e4481a827d0f8d47964d889651356164482351c1a38209c413d88d0a383470447651e380ae07528eccbe503d22fd282fcbd117ed31762b480e31b25314662f8f7f07123d62404c5671012121a623cc5d18a2311a62ac18520be098a46ac6ed1ecd1f7662a8c65070631323e5c8d50f9609b43ee48d584de09e446a51d380aa106c1bf51cf861a0a528d7c1a1235d46ae8d587eaa35f164407f8645235d4706136895297232e4481a87caa35f121c381867d0d5a1ccc8d7461b8baa186a8d7c2c302320aac2d851719af627846cc515b89be37ca8a4c63d0ace16c26d2ce2103d236928a1c04b00920b7a89dc645227306842434fe59fca249287ac2e51221230646282ed10511f3e460827504fe1f3a34ec0ff20f506f634e81bc91831f0413b88c0a1b33edc1a750a5874a015c1be504ba09620a2850d0c5175d424648c836f12391b2e365848696fb190c5be505f862201ec83a504f862208c2825c0611189411e322872c9fd70bcc4624fe585ce24427dbc1a517293e8606e89ca9ecf0dbc2084d59918a09d44844c7189be232a5cacb951773062c05c4baf921209dc3e84ba78ad6246a396c72d090d2e7e0e082dc972f2494178882890f7038c43d4b95892a124c31b8b2b017211f404d85308117170c21e40878b2216d2000c08b0002021a5c8c27911d92e3e3e8827f11892e2e7bb8486970f01c40424b8185e620a25bec5910a6e16d4399872096ef026c1314b758e0a2dae38c8536969f26c4178884e96930ce44ab4b4384e225525a0c4d912492cf612e8530966b245c19789269593125c24a84930c522b241638293002e04d40ec825d06492cae0bc818501712c660d2815a96230e0c66b4b0d820241ea581c04d06f92be629789fa95eb0ebc2984af1874a27ea572c3a51f912b8e478833d10d12b7e0d280b895b706745414ad1802a08ba564c62906420c8c12e8ac780f608ba561c25d04592ade8ac90d8955706848524aa984fa4282395c4ab0e55288e01b8a22901718f44054a8388ae44e2384c5190e1129ee32090f4890b0cbc242471ba2be1c6a4e0c0d1138129de019836a94eb11648a14a71867e42424f8c45d2095120e2388482918f042c4f840bf8b4a231a016c02d017d29be01c91ae87a716741e9474b87f645c236fc19d0e9506b60d686de94c311e47d04a5f868e29461a78131064d28fe8a381f103fe2fd2510c03b01e5287e2d290f0858716441614a17a08a43ec1d14a13878e283e099845094170acc15b8bf6940b0184174913687a317841e84a0380aa0dea4ffc18302f605721e8c13307a211424fec0170212456a4fdc4c906f927d6028819493e3071c16e49ed83fa080c8a449eb93d635241508d0c93d70ae41518de093cb03cc0ae49e3834a02640ca49e187da0fcc6ca49df93be0aa41538d8493bf351c15f8ee293bb277477882bf1a95277615482a71b31274e4fb81e303be2cca4e3c9f703c207744f749c18312061c4dbc557052911f623e809d032924be0d8836709a2176a463d13b021e0fe421648bd88c6363a454c8a901ca037442348a9900a038c44b48a797e6308c1508c3a907b149c25747b38c7e14ea3d8c6490b8d1d1e0ce814e8e23191489a456d857e0aac54840c38ada11bc06146bd8aa20f722f7c04b00cd15b623d856d0bde130a2b6c56d097e2a7c15c8b3d0c0e0acc1538b23161a170c350c5530afd1a268e788a88ca311048e089fc8adb0e0c061c56d0ca20e2423d847d018519a606480f48adb218455184b715e215b45be8b4f000a00bc1b183ef143d197634881b88ca311ec23e89ff206e27aa2f7c3ff086915b623d847d1441152e103901e8a37278c51d44eb858e0a42261c005142d11be1c18b5c888722f44e9845913ad0f1609f8088877b03240764363806212dc12281f5037103061b590c70111) (ReplayFast.packedGroup 6 0x20a448487750ef22464490805d011a1bc4058c0b100ea0bc402e88cb20fa038406c80fd0cb202227ddcfbb0b613ede185822c9b7f175486b47cf81ba1f3a6d7c645090d09e6821848084db09e46d787d104da1f6a6d7c7c704f336bc13c8273121136be462826f11a1326e08782de991f037419d86df08ca1c0c380867d1fae045c0b687468f9f0cec3e74b95a17617ea5bec4eb13be0e1c0b2440f820a103a572c4650dbe0cec7e549e58ad2038c689824518e521ee06e887a8297068424387011fae03744e58aab02da02bc0a549dda05a411246dc10111b524060e0820a91ab36fc11d8c8e8f4b06840cf87c88b17191448044eb93ba13ac2c58e2882cb059482f47a18f4231f411b8c9a8f43091411d8dae8d0b08ec640458d89b22df22c5c2ab057e3792242c2a918490e8607f921082ab0e840aa884e874312fc3178621096212140aa8ae51ab2124c2978b031246262c1d085c905c201644d5858b133a040489b907b0cf2182c46a458b82aa2b946ac852f131612fc3178621096212142498b0312460e842e385c905c2016421889951356038c5ca8aaa874323b428a91e909be0bcc3d287a100b226ac0d086450e5a3edc8958487155647944f2858b0b1a26740b980fb01fa1bfc01b91b1143e1b6421e83a1078e26941c783910d0941a683b83a295cb0554572884ea09b090c1238c88a04f0e0c6cc4fa7841607044b24ae5a04e3e9c0aa89ab097e18843178ae50b920bd425f862f0c421724170848500b205544b280ff20f62e56320850b13652b960aa89ab0342121402c84930c5e26c43228ae50a5e2c0c4c5848722661c0c4b286ef172a2b8c4ce4ae582aa26ac4d88645090a0164834904d15ca2c344ce4ae5936201648a68ae5143d41a60aa89ab136212148138059087a10ec8269069229b44cc4b2506993622b940878953092a124c298864500b2126c24c86370a2a18bc8d883cb0b0e2aac834820705be1cec06e8139113e43660d2847ca0d3082c0dd864503420164895848702e61bfc7ed8259046e08ec63e504d9686409e0aa89229f6f040457188e79f9e04720aac155090a3edc13d84bf11ce205235bc64309b214dc35b904c91cf09ec02c86210c5e409c8f485c90b8e23ac170864720f62aac08088e70862038c472502784f6145426c8f4511d53ede4628515105213744908f4583422dd26bfc0d7080d2bd608483da93cb383c1228ce88cf735dc6bf83831b2105562428059097e18843178af504fa05543f486470cf647cc2e482f505c21f7c34e87b88cf709f43f485150f720684911415582aa19ec31f850b135d19ee25f862f0c42121457a815504e225447a285c70b920bd44b182e10a5e26242498b0301362134032806300b2126c24c86370c6a145405b850b1f6e19ec4f2889c8cf726bc19c813f0cf60d3c1228fdd9bf20e0c6fb4fb78a6e1c8433e86c902364134071899b0862264a33dc6290cf60484094845313453d16297898909262c0c42680590a2a18bc4d6864309b214dc39086c9209a266c5ca8d2b92c60bac9144155890a01940318af500b212fc24d8499092618dc31a86210c5e191c69585c905ea171c1708f450a5e026c5818961108a20fc05b850b02aa20144f2c9e5086a43dc2c38111204d279624d849908623f7400e812f13c905564298339027e0554232834f048a38020aac13f033a256c38187010dde3f5c83588490862211c454846302a93d163238271245e1a744a34d2b8c8e016424985150c5e34242978b031a563d14422885109b214dc39086c90e6641342da88490b222e5441f4f45892614bc581864700b218bc90e907b01fe040490f9221172b07045ca820a9a57342417090690415342690c922e97a3038c5554af5890a016425f8af4972b48545bb4af58c42145431789211052191c0d08b7509b224942e482f505c21a744884ae382022e52564ce0f03e6312a242cac9090a248c5c789ab0c523edc44f850b033a2cac22989b3134a0cf45414ac9890a2e3c31485151f6e2b2413d88eb10d2067428588f115c62cac541845311d12b26462892110ee13740ce8b748cf703fc06e867a890b2bd4108820d090a14bc1d98fb70a16436456491fa972b0dbc4bdc58f0821121657a852f090a0eca4adc647090d186e323847e89d727746884485842248d47a28af5041a070c0e0825d037614bc24b89fb0a16436456484eb0a1612fc31786210b8e0b8428a8fb7172a065c4ad8485086201bc45489df1a562f441c383851af51216242899b135e25fc31f861a890b191c24387030d5a45344bd8899090a26824adc96312d2256c44686470909277e4ef8d088cf7066433d81189a5734ac11b8d12a46b084457a820d0a5e0b840e189fb246a48dc42880ff1f6e26b4450850b243a48444da8389070e11947a35237841a06ec28a8b95032e4824911884ca46b2bd4106821103820b8428a883f12ce136490e9228858b0b1433c4f459e8a431457a5233841a070417d82108d63248441481a11052248448889250c8e1ac27a2d23315e9311e7a28c46a41313649045233841a09743148fb70a162e545958453032e248443b891f124e2a0c1948335064a245a5d7d1ab175e248a6acd1c11ab2248a703c389070e381a90cc271243248744a85231909e48be1388838a45b00e41b5522b9f5a0442914c9ad16fa)) (q (ReplayFast.packedGroup 6 0x14cc6ac80db00860b8449081a10c8e121c37f86d920ee18bc1728911118e0ebc0438909233a18bc48c89fb012a414448e843121e1010e4939077075e021c48480db124206840218647090e1bfc36c919d20ee14543178919012a41bc828836d123a10c42168a1f0316417c4b04153894e14c206dc087123624840d085331ab2191c24387030cfa038c06d815305c20b94484891102de045c02c821082df0b8404385331ab218bc46389210342010c32384870dfe3f6c83b851502e603e408082db05ba24740dd82590426429c39d91b1075e27ea0a9c0db010e246c0718921034214cc6ac80430c8e121c381867d233a41dc31b86290c6a1884317811901f203fc0808911123a0bd446382db05ba407480583af0e7604961be91b081b7021c48d80e3124206840218647090e1c0438987030dd619f437f9077034a18a449384610ad60fd43bb877b076a036c17082e51222049408b805902a60ca459a869f224d054e7fe9090824b249c0d084710c5e05cc0b68ff9122e2cd46df40db810e246c0718921124e11840d085331ab2191c24387030dd615ac1fa83b5233a18bc21b862b01fe247448891b105ea231c57840439242010c04388770c8e14cc6ac919d0c4218bc06d857706122444091c2f50b91036e043887701ba068432390770a2a18bc493834f08ca0cec82287d70e061bfc38082e105ca19f47ed8fd7121224443a3816f0252049c48f8917239a202c109817b21520962021c08710ee24840d0864720ee1454317891b01be118c5e487030dfe1c0433e8fdb0db23f5c80882e123f601bc1728ff10cc224243ba877912221dfc3a3815301b605bc0b68125022e016401480b90316027416e8919037641bc84d82590086048a3bfc0870342118c3238bc90e023f5c06f901105c23fc448b82e512221dec3bb89090e061bac8ce80e10c520a6415883f5076a3fe43bf89190a56149c257856f051235323bfc3550c8e0254392812102521dfa7fcc0870a66356431788c701c218dc31486350c4203e408082db05ba2474144901d236242ec257480b834218a43a3816d0242045c19280590d3f13cc405466182f605e480882e10c8e2f243808fd70dfe1b647ed87030cfa118c06f81a1010e038431b86290c6a188428a862f05ca24243bb877b0eea1de448882db05ba06ec80e8ff1122e0a24257852709e62464804809520de426c19482590e8e054c06d80771ff205b434f8117005219827f8c127065a3fc28fdc92110ee246c493864717921c043898463067615ac2fd50118c8e021c2998d59233a18dc31486350c4218bc71e80ff0202244448e82f50cb6482c80e90a52362157480844378342038c2308436a083410482251e583060c9a8dac4ed0a2546764908925226f068489b514d836206d416c4f779eee16ca89bc5152445435e31486210c11428619d90a0a177149c4fd47d78332411438187010cfa3f5c3eb8118a14311942b39005a00a4112848ca0f123d16c6323856508c216c430885f2a023188431b86350c5240740d880e10ef6404283bc533214141a617591ae907b14ac41e505f80b22b7a043c0870a4a248a141c62f050516c631e85650b613fae23180df09023e868208116871b043c1c691b098e30a0c35884ae8ebf0cec43b43cd879a283a353c0e30ad23eea1c6c55d05bd021e490808710510a0e218875e810f03843c3809b010e0e3414180ff0d4e21dc56f805905ca4842353c647061303fc0d082e51f410a0e0d0895b10f614bc317877b20021bfc36c86b30e061bbc48c891103820bd44658b7705ba0b6448e821301f20a0c14490511ece245c0b786110611021e41480e10f0e249429789190a5a02ac127838d03b614a431781a11b5e1c0c377873315c624745e886a7010d2f460e08785021e2c0c16f875d2361232e0e082f524151e1e297852507651e160e0820c8eff114448f477d8eee1dec257475f879210ac213810d06f91ac61b48367084d1a9e8ce8924810f191c14089110d621a9c89980870d2a46d23aec1b506d21574257416982d20e8a39cc75d0ebe12ba396c77d0efe12ba364c7850f0e12ba2dac58f0c8e1cb42da81690e721b34828438d8a4a248c414852f0c5e231426e806112420684323895b0e061b24399838b071a0db484888cb124a0bb483d80f9085a10c448d864717a1232e2928b8f10f603847f585b32266232c48883f318e2246a821c2bd1c4540b61558de09c7b068406f90431791385678c81f51bdd369670a83851c1d31c68d88369079240025a4c3c9087928fe26c8c7090f706cc0d88b768b6f16dc6d2482d90f620b407288028c173e9421645b783ea077471e45b38b6e182c2d941fd947e07f48a347db8c8a1f6c82f8b4912ae159c8a78703200a1ccc23084570e22252c816894ea0bf19145a48957110e159c8a784652009059e2c88087050a1cb439881670d560b0a802c7030e021ccc38985b10c22401257ac42d15ea109a7e5c079045d281607f8a0484f3068407f82788d0702542fbc1051f95053e2fb8683029d40b6509894c9f970dbc2c9906892c319044b0480b845e01e405c465981fe1962378c1f503ba2ff232cc64120f5055610081e703e6369a0a5c1a1101615943088a7a81c3140c0aa40b1924220a4178863d01c224243ba877912321bc40a5805d011a02c2070c63d0676) (ReplayFast.packedGroup 6 0x2f1e111807c8f0718dc31a8783178e40c25e8c13923e12f2616d820705bd2f1e03d8782823f190c08f4bb981ba227208fc9af023e22723bac64715551d464a789ab12a61dd44c089b3133a11c424383550baa163c3a846cb8a62132c105438b8d960e2a5a1c14d04152b8e0da80d10b0d2b1e25184a90a61272e44e897f066a26ba36dc54109da1b6a1c0c4c9070126a6163820c92cf037444645238a4621424b0c5530525253e32289aa87970f2c2154931833a06844024913a4023882485cf5905523b623edc6370c6a3eca3ebcf391e4a0e2461d478389e608ca3becf8d04191dd64d581a1109d1dc626483788edf05ec5dc44a1892612823b6c9b3113e0cd44c046618c5e198236dc3af0db51986217866106d220f23abc8a308b226a2305c6b10c151d1e3d582f10ec11bb6426819911391b6e36d853081b7036c4d546db89960832250c4950a610f3e314862f0956157c1e7802482a712840a9414d8c6e18a431a8621029919e619383488bef3dac1c28f5a8747163c1b783a30db61b6437786ff23be3d9a2ebc0d1061a0a3a028c05106f9159626f88ec8a3f13cc11743cd8172026c6ac427b80f606520a6d01d03b1036e4d980db113d046622b894e8163010c058827b0aca48c2058c56504f635643a385650bee05341e680b113621e8c3d3811912c2010c1a08981042a0ca44d581a10c8a18a428a83af13163fc46d7899d0dfe284c35985d7134904662b2814d01621e9c3d183cd12c205342b287470162010c2fb89b104f626542b48b43135619140d080e3158e259428f899d06820a0c4c08215087a3f0473385511fe902c63a385650086053413d80b113622d0c44f89ab0332037419b86450fae11644d28775133a040488281190ac219e486b86ed068a452c1da906c81631594021814d04f626c45a1889f132a02c44d547478aca010c2fb814d079a09ec3148515136626c45a1863d06721d1c3ab89ab03421b2422b83af134a262c5098ff113391d5e4d98339136226540a589aa8e8f26cc4d8889f01b626aa39cc403081215442bf472d8802032c076472587122f1a390c3c908751a9e2b48d6e8bf70bc406d45f78aca053413d89528acb0ec41e6c27b00860f343dc826f10710f36392827b00861c84396826f0fd20384021826f0eae46ac3ac90290fde06842b287bd06720f343f182f102950f36314804301c21d5c8d5875920520ce41e687e70ba6115c2b390ee8acb068431e826f067a119482286ff0e021acc389908d0bee1f843f386a70fc615942fd472d92a2010c390862905e21f6a392c27b008614148d5472192aa09bc3f646c98ace191480246a7827a3f5234fc45902521c922fbc4650c8a441a058c64501610a0e279822c829b09ec68480428163068423180b101be2f2471e82470e0205b47eb814c84f709ec141884c8b6b005405190748a3f04042c782f10d4d09ee13d82830a4a26aa13dc0e100860a0c4d686430a5e262413d88eb0a5214b428a862f09b214dc39086ef15c6266c5e88d2a85e70124088411f89b203742b3811e85070a0c42882830a4a213c14180e1008609ec40a82f3107e25f428a858c85e7136429788450a5214b4317890117a20b842da88488507149414189b105060384021864705e647cc28f896705ca17da330c69f085d17de0d086470a3e259c07f809b20f6272c02c8adf0a470374450451f8a5e14a4296862f12021e145e882e100b22c344cf42f3808614948f44283a26e1494179828305c20bac7d34283a26e149414191af12c90a0e17985250f0e026c07085290c52188431781c11202147c3c28059016e0a0c89580f90a260b7c2a986088a3f03842928787226e21ec3d3900085e744dc292804305e60c0447681b722b50a0e17086370c6a0164103912b18aa418a058ce3d02da037c81740878f4e09ec3b540438162010c3c185210a46147c04380e10c42145431786610e5a24a448586c9012a15c414185c912620bd42fb89128e5b038405880430cc21484291851f010e188428a862f0ee217342e484310ae215dc3b787390e5a1db43a381a10c823fc23b8c515010e010c29085230f0602c433080e105ea1dc41418dbe8ee31484291851f0a2a18bc396876d0ee21a0c3b784310eee31c2330c92100860ec405886210c5e20a448d877d0cc217342e485530ade038c49386410fa210d48ab865b21e919863c180b105ea198407f89108cc30b8402184370cc11df602185210a3e03843be4783a0220ec402147818c0e16123b7c7830f0240a23b6c76f0eda40a2828c34702bd4046043826c9ff313248524ff186de3fc424340438086248a7f8d0fb20dd3eee00c837c9b7f242448c891d0d0624425a4c49f094a14c2563c0ff0b223eea4b0c6dd025e04b42c38b2a8163010c05883b11245202e16d82d9021607523c5c321158e0c8a3c4c139045d10de32084368ee7190406e84650fad1dc63b9877120511dfe314862f05121de68f282de8eeb18a41e3844c8e8f1e243c584ae8d3f2d2421640b18fa2249402189230162198628289268163021c02189230a461454058425981f210ba0b7c0af191d053e233814e81b718f406d4043808620a206dc19d2141010e04389210a66356483b81a10c8e4674310862f090e1c0c37780db008615dc1d785c90b8e0bd42188911123a41ac48c4043810e)))) (q (q (q (ReplayFast.packedGroup 6 0x124c24e8512a1433a148508dc296033a6c1c48c1695df2bac5778b00a26f3a6c75883e91a752e460cd833d00fe2e427bfc4ef0a2514f6321853c8187030c0034f699efe0e1c7b45135828a0524698513390d223c419a88dca257191c32089b2a22b2274882c9af08be268a45ac9cd13ae117c45a50f791f223fc22f886e8de3118c3784ea99d5223aa753cebd1d4e0e0c74d453989ba14e287accbb047e393259ec4f3167936fe0cf8dbe929f190c4a748cb8b36232a1c6c5a5071941be28e906e958713cc56149fd8b3a27f2878c5a5241542ee26891e287a704241e950a98bca4172668c341222900fe1b2803e999733446658383199139ee7428e79070639ea852c04d23cd38ce71981df1ba12be62658af8959f151c05e8acea143078c7164fa183423e8284fc00f002e01aa84dc011003201aa818c04d13f538c66e68eb903c638c2812c04b20351be623486bf8df21afa685c3e707e6342a3a1d0310e864092648ccbb03c63242848d0911a7e0fb4699509187e20fbc74f461b8c8e427c30d5049813602e20e9c4cb03a53efe32390490a7505560aa8fbe967b132c59e508d918623244069133119941de26483a50a61418e7428e79071230225e5c06102392f165e2838317953db61c483851ed93c5603b918098b70fb41f08c5a8de31154436415582aa1bc48ec4da7897238a25fecd511abe0f9c6ab4be583ee2fe20f5c1eb17fa2fd45f281ed17d52ff66d381f903be2ff26d3cf15186107ae831820303d607dc6d35063a0c6367c0f78df2a0c707ec0f08e36a037132c0ea4f1583c62fea3a6c74d097612f474f43eb87d60fcc1f48f1487d73c241f58f009f7f3efc60c901b17cd3efe8318fbf1b39418e0fd81e11c65415e60c81f917cd40c681283eb07e63a5a80dc1fb03c62fe2343c4e90d0d40467528c15070e3ae2802c27510713aa64d5827512a13a4e8d8843a981f3a4c60c8c0f07063032749cea9070e0e247494fd99a1a044c6f747ed836a1fb232ac0bd0ca91f962ae87e49f8f12f476146ed92621bb229ec95b09b214f26c5cd8b07ce35e27d3cea51d720e0c74c4f67996e3ae46e68e4b096e3b0a3a1c7431a6d3c2e7408eb90b5a3aea678c38519e122f606f88bc9d8708fc7ec4789a0561e2480b4daf843a04c419f83249a1318a409a8d09064d1ad636f86b5060d334e25f86a0901330cc0578cd28eeb191440447118c8a2e2c38843058e6e0cec3ba42c3858605b418240db8162142406d4a1380ce08323e7cfc504191d460d9824c8d6f0cec3f7411983420462308c73b236105be02281be823305bc3e740db8162144406d8ec30b1a3c2c0cf86350a46046439b8b4f0c222d0c0a586c908ae26543148515134a284c3a8461181b602c4761858d1e16148c31a8119169e191419f85b182c2035c8ab41198c8a067c31482770e6e36bc38187010e661c4c1788567229216c489a8611232a1adc2f98a1302313c2e06d86350a461fac89b858c9d873d9c06d8f0b0b1a18d439b8ec30ee93dae23390569e173c2c7b3c51101613c2e06d858d0c6a1fbc3de8ec386763b0c2914eed8f7a0cd43f04ec385e21dca36dc6db0fbd399e196832f114538f67bf83831eb138968ca89949b7f06643de4d2b85ce25a244dc457113531764ab832f129130ee6a78ec3054e37a25b5c131067e0c8a5a1c32f1301269e28684ae929b1c4c2f947ed9a1200922d9c5670b651f9606a83da8747025432283a28f531fb417887b88db71b6c4b2478380a210ba3bac89f0e8f09dc4434737936609dc4ab46db84ee251a365c6b70fc9148e29187e88d6f253413b899c8a47148c4d546358fda406c4d8458d909e46943dc452384ee2542250c0cb080111f621d8c46850f3c2c7e38f1881b70ec406d41538706354206dc6db00c6016428a80db08fa069414383af13f6054c56390b1109e214442286b7109246c450f843d07f60572143c0db12fa1454143884e88fb036c28a884d10a224c4911884e850f21442c6883e823f18dc31a862f05be065468491ce81b71b6c2768059023e036c5a78523050e47244d8894f0942069403280630c6e18d431782db0d96027423e91291a1204bc3958294850f148c36d811f0162036c5a780591362253c14384a18f5226aa143c9b1040e069403280630c5e0a1c16f824d06860cfc39d83af13f62d24250842f0afe212c14a843b21ee31744ca45238db6018c17d8b4281b702c4288811f169e036c4d8811f8162144436d87370c5202c48e4811f0e8e148c89b89af09b2159c78f84bf0afe0ebc5a4452380b226b4323852315560d0c06b81608e8f047c0d286db0e6e472427686370e8e30ec858847d0d95047e08f82f10db6016405888a1135a0664647851113691cde36d806500c602c41708207023e0bec3ba8737068609347cb82878366069431b862f05be1e0c098828708fa054a39bc6430a2a44dc4d784d90ace16cc5b587368f5303e483d477581620b8408f81a50db6016431489ad0f52191c908852301f22aac1a180d7049a2c6409887828a47191c0d081a500b248440808aab01ae038c4cb87ab136a267c8588a1302b6269c1948a82823f1b6c02c80b10a2a148c288811f1262488a291c9ad0a461dd2684c6370c6a033490b4c719b2a38941538eec9877016417889ad0c8e068424387030cfa03e408b80d713fd) (ReplayFast.packedGroup 6 0x36a237ecc7503ba1bf263acc9503ea31d292bc3491d914956468906f11c538b647688d111c6256c87d906e9b4b3694716525385ca2362928c4bf0b8d493e3e4827711a5493627684ef0c71492e9258d58901f203c13b87b4a4972e3c05887c0891315ac2445249902a09fc3dc5247897e15442c24d499b2634341548d48a48b143c27f84aea44b400425784f11f551226230848891eb0b4491248bd91f623d441088bd10e1490e30e855ea48319242e6523f89da13c482a523d9bfe091466e5191892a464291dc96505ca213a70dce0b1c360fa468652398c9216121e5c599079548de31786210b9948d62b78575095d3f3e429832f1085103613f88e4823b040408e8fcf081948be19d8984877703fc0d0859307760472915c5a505f9432601990c8a453166c16f52178b3210aa8c4c94b04ea26527fbc2691f6a03848da4e3b89e23fda71cc24b222d386668882a31bc9368670c8da103d2383a70cc1f503ba38e26d1cda303ea077471d4da39c3207a46d14ba9894a2ea237ec1e9191909ce37e895304e61faa8a4cabd1b3e07a46f94abd83ea2af289ac52501b53fde048822d00f209a24bdc1ff03e23882473c10111ce25ea3e0c09b04d1159626c85648f6f3fdc3e080610f6d3fde02f805d1019326e2d28c9a9da739d41538d3e9c5b2c2c7084d43988202bc748416789b2059a5d4c2210e452d1615482bb057e350a589cb13054e0ae47694b139ade0a846a64af7838209a2308c6110cb52b7624a84a50b092ab6478827f0fdd15fe7fb857e8d1f1a3c1e24a798286291e73388928d1f291c53c8a7f15ba2ea43038aad007227dc1ab823f069204fc57b868f216529e65568a7916260a845a24ba99c5a2ea2863c3ed14ed29e61ab835915422ea415f90f314f1427614e8b2e9c5b2ab41ab8359057e0aa453c90f31625369e06191e2996311ec84e4bfd878e41b214bc557052d2f9608785a50cb60b7c0e0830097673eb40794ba587c22e7625e8a7682cf191c0b349e793ee279c0f38a8a8dd341141fb86e90e012e562cf830105b92dfe5fa8a1e90170aac6e9422b845608b400e880a96db306c76083891d3d2d9e249849f0b091d0619c8740850b0cbc142427b845601e413d41e183be07846044b6597ca38b2554c647155246ba1f5c3eb17f9202e24e84a5052a202a5a8c7e523612ce69158194961f431c0414b0b9b4a3b741538d7c95d712f425b8f0695b312d46d3426b836609aa559ca1f217643c254dc359020e485c526c59b05b528360578084878b2bac1ad83c5141a2a1c56c8a4d0472242251bc01d001a03b2506ca9b078a0d5c1ad8a0d15b213c4119801d16160d5c1ac828e941b0ca4109824c878b2bac59c8b67141a08d451b8a9b00620d8c348866b0a2228dc5a88357078a0d22506cb3915362dfc5b68a0d06ae0d64879918894ff092c5434a4d93ee094456c485f9f5a2882341c51d0d051cc689a8c69028e32c2355c40708690f5655986ab16ca29340188731097a06e434886c306d60f7c42f8bb307aa2e741f4800490bf0fcc1f38ba514fe217c5ce4afd8712001a398cafd048a2932355c00703ea2bf2244c641172908662bb87b0837b01cc355848b091206f410c46ab83721aac345848d0d360862355cb0f03710b0e41080dd10e10a1617382850b221754161873122910b0e35586b30585488685d80a717e943be232819d21dd487e2cc8426a43b15e42b884ae96770d6c2968638826f04ec09b4a67968e2cec1f78a66a43317842294a0f8a9e154450750db827a17a41914f6b88ce436c7b54137826e009290ac18508a117862f085e5095d2bb65a991f30dae1a4c5768a9ca4171d2c24f9174a4030fb45d150938076424a8fdc1450da60d4e37d846a80ef11dc239807709d20d4a8fac53309c12bb61b18aeca3e711dc23991f28a8f11cc23a8547077d47ce03a8394a30f051423543c188e611d405e83c08def0e5436386f6a16712f48c3441192b642cc2084f838ade15d441e4e5d86b2166c31c4bf580ae2fd272bc5990b91235646a8245046e32aa703cf8303b136968f982bf05523512600ce571cba0e1c6004ced99ca33b41c18cf697e32fc47038da497eb13441be448597e207d42424bf197ea2fbc1c18bf09c630aa460345b78b6e38c2216c5a1085947ce68382ab1bb147c62928fb523cb479413251e98aae0a428f3c015013e075c7da45558ab2155431c459d8b3a18e42ac842e9c130f8c7044e1d87ce38728f2c09f0461478e2a7854d0c7105460cd833d00fe05428efc5df064d43b607480eb1d19400e32084610ad61754876847e966302548014b2f96622cbc0ca51d98b2e165425749a789fa269a8e7c64d207216542b785c8a39b166421885c692f704044bd5109833e44228d7c647229d46960d2815ca14315bc3d84ec586b20bfc7cd89d393a62a4a367c6cf1d893ae6210805506fd1afe2cc842c88db1afc2364c15982a3ae41c48e989ef33de44764e259c4a1f8a719d0a11c6607e40f68d9ca33b133431c4f7991a209dc3e34771a19a09a429787709e6b0f841f68f789c6f45640128e8d009609a255ec1dd03e238da135c1b104d51af620486bd08051a3e3478abc9e473c8c79a83891871465648d91f51329460649291f313613eee2518fbaa123127c0284d3ba1223a6c75f83f31a75456e1f78e96a297)) (q (ReplayFast.packedGroup 6 0xe3e1db840e86d33124629838318c10d9e0d2904886bb0e0c69943558f420d520a9c1531aa50d567208dc3047e32ba1a8c09b15ed0b6628e8ff0850309fc7f44259929a1c0210dc075047e13a410d425580ea00c425e823f09d20dac8cf86ba842b37340dec1bd194a091472541bd846e08fc65b416f831218e20b4c039097a462c45541298252382a0a8c59b05b1053e098831e82573cb41c18f388253384c1c18e20824f12f439a412185760ae46c940ef806206f2049c39d1e2900fe25e81b88047131c0b7401f9b123d646c983e91ee5006e4318e328027004c3d7851100261ebc3bd8bdb003e1e3c01f8797012a14743cf80230eca0674238801b06aa0d9c1b4812908b2120437f86d920de19941b780f90f360ec421787a70b3209c45ef403f875e006a011c01b007e004c3d7801b0046402c3ca4023803e1e3c04a851d00261ebc3cf801b07621e9c28886470ef6085413890af04a9006e3cf87590346007c3c7801b0f4e14647c583b88037004c28287ae80271e7c32080130eca024c872879d08ae006c84085f28037006c3cc801f0f1e0d54049879f0046004c3b290e50f3a115c07781510f5614e43cd83690ac2101c06b8761034218ac1588fde81df1904238907f0e1d006e1ef879f00261d94872879d08ae03bc3d38641012611fc38087130bf20ca400d40ef8a661e7c009876521ca1e7422b80ef0bda004c3b2879f21ca1e7422b81a50c82024c24c84a70a2643e43ca847f065e3f42077c01f0f1e146429987591f16068c7df401380261e7a049c3690baa174a009c02300261eac31e8151003e1e3c1aa836908e2067423290450dfe1c1c38783510ba5008e00f878f0a3214743d383ad0f2d004e049879f0c82004c011879d0a721e6c00f878f06aa1a7c08087608127007c3c7808d012a1d6401fc3af0f2d008e3cf836920da40dc3ca40138f3e067432083690f32004c8368795024e0cd42ea814e80271e643cf8465033a04fc011801306ce0da43ce803f0f3646c43c8876101de03fc06f8d811af20e147f5403f88ca067432089f10dea411200fc01f007e1d941b4809320da1e7409487af0f3e190419d819d08be277406e87608127007c01f87950f5e1d9481b879e810336944ef838309d500fe5ed801f0eca1e7c2558797025211640ce847706ce0da424086ff0e16048428885050ef61e9c28b864716ea135426b803f1e9e2d7c7a38445073e0dbc38686810f36162412c403f82420e3c1c88459033a1204381867d0ea60d9c1b4838907063d8c50b8173012633bc3b081170102288c01f86ba824311641b38f4b1ec20e0c7b74087886a46dc217401f810e144400f40878242007c04d8a710f2a08d4255879708ee1d4c055824f06ba1ebc2ea86cd0f4e145c31f90e50f3a04ac3cf845708fe186c37f87010e0a1bcc1a887130e32112422385f30a6e0e3c2a484b309aa137424886a90501007e09083b1003e12642538512803f04841b383690dbe46c43cd877b09561e5c04d801f0d9a402c83a81c10ed6021c0b446cd876204820b4c7a70a2e1e7c323853b0e4e13741b786cd02d22dd236fc121076204843d38791034a026c05c879f00b2191c3b082e50d391b265a28b128ceb0b3c0eb458f83421b2229cc4310b1d017e29c805f0ce91ac628b83b88b1f1664358415186ce0da42c8858f0f2246c43cd412198b21d643cf81a30a1214143bd87af0c821b7c380871302421d94872879d08ae0542090c46502411b7e36f91510ea9054619c91068243068c32090450e023f5c1b4833d02a22e4471681210f3a1744228414f81ca15ac0a74c5989560eca5efc53d0f552f6e3ce8369237d12ae29784aa8ba71e542e9906d0f391d563ce90e50ec918361b7860d20d512ae1b380a70755006e3cc801b0eaa12ac1b384350afb3d947aa83831ef512ae282836706d212ac2cc8f97085d12ae3aa84ab09320da42be843d0eb73dc47aa83e71ef91d563cf90e508aa1e7200dc7990046004c07783b10eb6006c009875500ce01745ed8c5918920fa45ef4c5987ca0f845eb4bdb86d22f6c62c83ef1889439609990e4a4cb0e1c7a34f99814e3e62931c2bb1bc1359e6b28d6b0882359a930d04d1bfd48869108faaa4bf0eb45fa525da19a438c8e850f7a1ee0aec58950f7a1ee344c1528d00a1ef0a8c15e8de68de31bc487b525ba1c627ec134524f84960d3a864c4bf24490e2e1c5806d207b0ebc5fa438b8716013487189fb04d2026c036438b871601b2807c55507b52af619f903c8acb493c47d438ba4b614248648abd201e01641b6881511de19140d085650715496e85d8abd0762492a92cc413080d452626685a522d54326475900f957a42ec1808862978f04e45e34e3f8c8e13641c54e2d88ca06747ef4da980ea432453b4abd957a0ec41b683af102a3aa40d08e2c9b3719242e485cd0aee10d268dc3af23a133f68a583af1605325664d82f698eb13342cc916a957b42ec02686fd19fa218c64a8c751b45218e55e8863229133f611a8245047644b488b8d9b03d236f264ac02700d531d685d8da10dfa01d405a80b7009a02ac43080850cda1b1463a8c9503ba12f44fb836b07be33f471f83f310be346a64ac04d0dfa31d464a8a7715b233f62e185b6992b16dc80785c31a220fcc7144c7583d207d425a836b0b6e403c2e18cfd07e6) (ReplayFast.packedGroup 6 0x11be00285e6880b00143c943d5800a3eca10bc0051f5907be0028638832b00140ca41ed85c227b40fe9056832700144fa837c831f00140d885fd0c0613ec80e84ae831313c412590590459060625f8a1c822712d451140e78462129414a40c3803a08c2011c58d01c63892003c00b211100161ea818f0c6220dc237800514760014311847b08760602002c0050ada1012002c00501ce0b9441b80e7000e030c0f680050986044c1ef8a6916f21aec34a802305662a8c43089e881cf11bc5918007071227cc1c18192800b11bc0f7883707be298c00380e70186078c00282a71612035c25b847908f6475459680bd14b618c40c781bb05ba154c148830b15ae0d9401a818913e606a4591922d10c21aec3628b270d2a1a4c02291c30372085c004400583de11bc0028a3083df11bc318818f01ce030c0dd82dd14c620dc0f784c307fe28a2073ca6301ce0acc0738a63000a0ad452b40e788de28c40038a63096e20dc1ef846f164648b4362867701ce00120f7c2b314c5039e237883707be11ec23c8145005e039c0f780bd0ff62c22531ca9f000e06244f4886107062a8a0f7c46f053a0aac59b419390c22c9a0c4c1ef0986188c23d843b03de130c531818188de064c0c7818103122cbc55782b51759298e2378837031e18c451dc0c307fe06ec16e8a3a8c4711bc41b86230c62464c2e441ef88de20dc311863103de298c532919b0b9129960f78a63157e06040c7846f032611ec0c4843b213a2c52531cafd16b107be02c80d7000e0ed420280c303de298c2208a6494d30acc54f4a6595fa2d52531c46f018606ec23c820f1039101623788370c4611ec31885c908761012328c6c70dc2194252dca5b14c629941568a6894c70acc15c8b1c94b72a5452d82af153128ee2378193031e06040c48b2f155e28a638e829b1629281e17289628a3700ec076446f800e11bc28d847b140e170c21d4a0781ae20dc2018abf14c511be28d883709860ffc2378b5d07122c6c503486d88ae21b250ec4f10c0e092c289456d957e15b228dc007195a20dc55d8a290a36287400280d70556101c55f8a908a37146c5838a3a8a37001c41b83df245a1b1434983630a3528a65478a29160f0afc0024abb800e32b45838abb16e220dc1ef922d0d8a1a4c1b18a569973136426e887296f312d401b836a906f20dc8ee800708de2c6e4308b788ff74754596426f84de252a3f9c7f308c21fea236c44108d92a160808acc94c72c541538aae8adb15b45428a5b0552298a2b6c56d16360a9c55d4cad896612dc55d4593a3962012207c593081d32ae27c8503095d329627d850b138d327605e83e906e532660da81b3193232ac1548c76992f0afc6a04c8f99360bea3bdcc79195a0aa465e47699d0e370c1548e688e1b1c343bd876882cf0b9c0b34c0797ce440c6034c598a320ee2629cd3f1a5a0aa467f4c31830e05fc0ae4781897e1e02616c133234930ae5b085c693eb01544fa4bdf8f3605725edc1a517a3277c0ae4ba99c0a0aac6eb4b91814a00925bac31506912d9607f8acc96bf26244a889630d06266a44cc887111a22543418898968b18bc31085c8899313248ce401380264892589c01321912b96009923495c7004c9224ad98026439a55bc0131751285e009921c934f004c4d34a13802648622f0c0130bc104de009813693e3004c71b49e7802643b24efc0132159277600991ce938f004c8ec494d802641c2455c0131f051fb600987ec907b004c5e8480b802642c23d7c01315c51eb6009883c8f57004c87e47a780262ada3d0c01322a91e7e00991248f3b004c800479b802642fa3ccc01320711e5e00990288e47004c391479580263fb20b1c01302c5176e00985da8f27004c7d7479180263e8a3c7c0131f49161e0098586804b004c01244af802612ba3c6c80b1b811dee0ed81b1213605523b9c33f01d903c6078834882df061c0b7476b836a06c4914416987c205a237ac6f50ed11d9619490f683c327dc6d341dd83ba07823b1c039216504961e481248e1f12b4387403f807200fa1e5c43107951d864e389e68eb3177422947558972431a3a9c4bd15b11d462ca90a08e6b004c127826b1d190f3e25683ce833b0674647473186761dca092c49f02491cae3208ae48e4f145c7a2470f8b3e1caa366d00d1fc5053e3a88777029e1b32385cc97047a31e20a7c1b50366053c815879306561c2a386c0190362004450946f584d609d43d1414f829e1b34385414f8f5a1c2c11a81b503660cf437a814f0ec51c2e3a8877684d71e340d881b316ee1e3413583b3036206cc39e4707a3be0d1237ac7770f5a0ccc3c9426b814e14bc13546cd83661b3436f86f398fe08ec6d846df846e091464e46cd8366390a354cf3f1c020aa4767463f8c7e17d234fc34302c11a061b790aa8ccb104c866462b88621afa30dc5b90b7e18e22f9c5410a86478a2e9c4bd096a37422a4c62f0c42171a29cc59709a514767c48e9089d31174233846313a1135e3988cb884e709cc7bc440d932a10343f144d5a492213a263c4c7186a0e1c79444c7870a0e0c61f44ab8c8e2b32253ceff1e0e0e1c6154499985a0e0c6184491870a0e24786438f8b260e3a240c3ab076511fe1c18ede889319342e443b78a320eda223c1e116c911161c48e60876f06ec12b439f8b360b721c8c6270c11))) (q (q (ReplayFast.packedGroup 6 0x3843ce86070f620f3c1a281a502ba18e407991cd136d0f3e0318065049e09ac113830b0b0e0f3c4fe84348fdb1fb4069855e9bfb40341d94dbd9bde09146664db986b6096c6a08091032a322600e81108fbf36f411d8c8c837b06f4644823b1b7109f63ef827d12c937ee1f88ce69b63093c135835b09e209745d64439832a10e44db811101a6101a6d3c41d08753636127826b06b608c43c78d0a9b03181c3d84d758c7205640ab8b109a830c44696c07b0121342e188819499ef180430281ee99b70bec66cc5bd0b8a07ba66bd25f0dbd330632d843a993b2fd436f442587d64652175c2eb1099015602a8424990f01e40544c85a1e210ea63fc5870f4201f2602cef71e7216b479d4c038876496421e4c01829e20f41924445980230142228c02980b0e0c1c28c04986f271c2e446df898e1b7c790472599ee1c946724bbd96562c6211cc52d047119d62678674975b362c2894b39a4762c4c13e82e50fbd2c4e3dc827d109d2b3e0dd89f70aae0b4c4f484ae93e3075c4ef879103291bce00b89f0848f10c486642438c4e18742e442398c5e188407080b109da46d457285c88227090c6a082471902044c1c48bbc8227090c11a8239048e32040a786f30226026c6a0835b016e0e0c9308c830716497420d8b130329091e11a8243047213c4379811301362eb46a0824716722b3a5d6c14f1fee09a43108629016214b457286089673090c1238df7022602dc379809b04720d6c0a7823507062eb46fc819507162c4e03d883d012111b60268bf524b5044e0898247048632342368d7494470d6c511446d8486044c1238c8d0de632041c192611906013492e8c852202104c6338c8707d22de46458337067211b2511c4bf162631dc289411384862b3c1218e031bee0e0c6fc804d0de6044c871837b048637ec7018c7f096a498488084131a0a37f405e83e914461aec3288e008227090c7018fdd0486380c02b84d1219a102c0898acf98ca37da089c2431bee090c11c84f1029e2b3c257854524c244048ba8d051bfa044c7f38c9c959f090c25f8e051bee498488091751a0a37f46858acf1f852c4608881948dbf3cc41c48c368bcf3bf415f8d4e84871b7c27886f3162208d469691f11f6a061429285430bce090c1228ce106b6053c6558cd519be33641c483831782335c59c925d0992104c18c8cdb02d23302696cb11076234b2588c6f31b02026c0a7823516223fdc13486210c520384058879d0ade1822588c243048a33846c08245048633541d78bf516210a3614684ae9b17271c23c4d818de634b46a9d0e3076534b6122824319c209141218cd50de634b40e281c1048a090c1c48bc12352152c63682b3198d34b6122824307060e2466b838b178131de3018794946710248ca46df84861b7a379cd2d146635043798d811aa61bce5198c77048e08d411c911719022a1c03c807b016e06541c186f31905362620d837a98ef28cc11a8239222e37dc543807900f602dc0ca83831bf21bce930841b1a3508e63798239048e31da696ca331a8234b46a98d81848e35d65de83891901354e5198bed071237da696ca33046a34b4519823518fe08ec5d48db09a83380c1238c8c9a5b08e41238ba918ed33be1d68378946733bc121824519c2090c12282350dbe445c66a807b00f2005451983830712335c5e08b39016e065420d83af06f533be1218245046a1b7c88b8cd519c20e247e28bc0995b0b1c8be4c6597da0e247014bad870637e45d6926097bf44b488b4bb399aa2f041c48ce0975b13448e94ba99f8a445a5b8c2b71c092d7626181d893bb19342ef8501138e07bc29089dc96b3471c2e584bf138d2d5688b8b3b9f8a084259cd04d24792cb606480248f1b2cb43c6482f834a04c40ae482b85660adc6e94827904e20944158683105d114609b8450966f17842264b2f9d7637341548e70965b0afc7694a3189e228c2593c03123752c8e75d8e81056a373258eccff056a34fa58dcdc91c8e08fc65a436f86de3a9249ac2bf1e7524b62ab8292922b0aec1508ee68897112c0b7490f926a24b4487868312292c5682c83489613373469c82a71ce12c1e39d905923a92bf63d0802507ba04dc03e4af985720aec69f4ad79a920afc1538eea957f31f46f881451a052aee156829b1cd52abe09c8aa3826a0092506c0291419109621290b8953f15ac2308f7c94a329441904a9b834a18c2364c6c91752341254cc5e5242a0eaa51dca3b03e607d46324a9583de00145784a9180a6013c0ca40d581aa15748d94a8f862e0652534caf9244242ea532c03b07a9298e5318a651b1a0fb46ba4a6587c20f8c6be4a639b16365a52dd0bb22fa0bd432d4a5780f6065251dcdd31d8207ec60d4a3184963eda514c19513be0f5250ec3fd248d27d67ec8bf2800b00144fa44c9800a13224f9c00517bd17ce00285f28c37001430d49ed800a47a24f4c0052499278e002900e91eb001447a49b7800a2ce2430c005176509ee002827a852f001414b485f800a2cea41bc00510bd1fee0028a9a8b3b00142ce479b800a26da2aac0050aa91e5600291e28f2700147034729800a397238dc00513c519de00291b88aaf00142ab4639800a446a318c0052251034e00280d28c4700143cd45e7800a42622b6c0050e51098600282608987001480e447b800a1c6a23cc0050f29) (ReplayFast.packedGroup 6 0xc4c26181ef0b3e0762469c3b1020d06460bf81910171219e61685ea8703235c433873111a5042e002837e820f041c1ac8055235647040898235041a084417a82cf07020d1c1d78db317ea0c4c357410780aa46ac8e08113046a083410881bb22fa27dc3578107021645ec2ef830b05f6192426181d9002a001c28f839b16f9042e02a91ab046a4704106917d0d5e041c0854381822608d43008605070136ce058864f03dd2946313830f05bd1a5e261879281c303844ca4381837627dc16782f5016207ba083d19916562b7c0d28fcb093a1e4a070c2711295015602a81071b660384829806c81c301546d9838b020e093c1358113046a2e3c82a8b770c4218a407080b10a5a14a4025847b0f3a29441c08ae502ee1a5c0404db39b66041c02a8235171e38dc5bb4db3820e38dc39e4da58a4a093c135835b1a9313dc32585010c0233c62cf81ee94a30d1c1448a5099d30d6c1328fab009e2f0a671c04f03ad1bce00a86f292e725cc6fa4bc5a1c60df2342c685178a0e2467845b5809616d2665c6490e510e062968cca82170d3c0894107820e1414089823500aa2e3c04d810b068202448968ade821708d40898345044e0c2c083850500aa2e3c28586070c021814278824f04d60d6c67189c703de172412e852f05ee0b7c64d810b0f221dbc1c0803b0101338e11a85050a16044c30386010c0a093c135835b0162492c0f784c30b3e12bc5e18cb1000e323621d854a990710ec3924107822608d41a38313044e0d3c6a084f100aa041c28183b119c632342788113046a0d1c1898d41044e320a671c525049e09ac1ad864d138e07ba646c30100da07f2641c113046a0d3c02a81070a4a140c127826b06b623ac2a181ef0b3e271c40a88ef20d22362083c24f04d60d6c8a58b8f013606947fb80b9152206540eb810713e52f0e26181d693cb3234640468599c633a41c38bc286231a146d9423b990608ec6da40558622015408982350a0a0d1a3f3c3ef14c51e6653183f31eb90c4602a83110e7a071481081850a4a093c135835b0fce192c8ef85570f311f9e02a83110e7a1f9c11a9021009e027c0be818520a6093c135835b022627941a74a07940e21323f3c7e70622015439e81c1038a40840c28525049e09ac1ad821105f6193469583270aae32aa695c62724a2336a3f3c05506221cf40e29021030a1494127826b06b608443f38cdb064e33647c64cdb89de2b5e2f184ae8fcf140c02a431180aa141418846f380161bca3baccb10b4212ba173c59105ce1dd233bc7ef0fce2a0c3f4454b9a922b5c8168e228623044c11a83470622089c1a78d2b19b60154127826b06b6152c7da817d014627922a5c113046a0d1c18982291a56336c02a81c50382070c2a58067007619dc02a8525049e09ac1ad8503195636942b889c70891369639c843b0a8632c233bc525049e09ac1ad867716b225f46de4d8d894a08c220ac415080d32366418383191934ae1d880548fc710f472b8434891312243f147b99a5626d2244c7e90f721fbc0d084889b070f7c8db89e3003d35ee1c483871e863d241f18f4692c70c4c1a342eb92c60bac4d64cdb80aa14141ad8113046a0d1c10681c100aa1494108831319b60714127826b05f619341cd85c70b2a32aa6b8c41703291fd621081948fe71fcc22a84570fe933ae0d087b887d34054531824507d237ec6754cf38aaa101a665c24f04d602c42948c5595ca2d121f4c3e907e633ca5f0cbe107de0fc47844be19e0a0fcc78e4bd987da356a5ebc3f307e23d5259cc4c906f92c4e5898d7b17c20e146c14b1396260e241c18bd896272f5c1c38d708b3f168c2cf84ae9447178409b845293fb093c135852d0a52285c2a4467f8c92093c13585bb10be2b9221cc2071aa510967d09138879f105c2af439b8b7617040f742398ca21aea02ac43900aa0f3c10581c30382071433f8e2d046a093c135823909e2096c51185cb046a019c59c803b073649742098431084910e6127826b046a0f3c11c89fd041607141ad8055247e142c5d6439b84fa0914665427d9bd637cc1c18dec80ab0f3c10581c10376015411a9181162647dc13e4055846a044c127826b079e08e482a8d410416071404d923f144619fc03281c303820d6c4fe86010c0a07bc4be80b7032a015421c8db9068a107408484230736469221cc06501360d6c1138d8d08720a1a4fec235049e09ac1e7823920aa19fc032923f0416070c0e089fd02251c96676824502510f3e33f82070e4a0f3c6a949e580ce003c4f947258cfe081c11a80b104ca044c703830b062609a405187c106b6019c01d87250c0a181c0f782fb22920202392c67f040e08d4058826901461f04033803b16260994278809f02fa46040898c55049e09ac28984bf069e27943cf91948cff08340e1821124660d6c0898da50cfe38dc08982350e4a0d1a71bd00d17ea1aba392cda506b6044c1898cd90e4a0914719cbf31c420e24705467f8c02181433f4da584ba14bc4fd86af97e208dc222467f99b207bc2cc90cd188d13ae2858db082cb36940b2838909d509f613e9209228203fc3f586af0cfe4422716cb3906a9381e71d82649c0b13c425749fd9a82026c1ad834f068e069431882271b1a26dc4ff43cf80c6019404d824f04d60d6c0898235040e0bd48718c550f823fdc5bb862f0c42)) (q (ReplayFast.packedGroup 6 0x92c6a0410982120f2a77fc3b10e1921ee43d870c898706ec2614ee783323daa769c643228904760d0811c91eb0d6447a4ecf865e400a752c3f91581347e67f8d1f047e31a2021c05500853a3632d81cf0eb92e0615c82bb1abd08965c088c4826b04d41124e359eaa3d641f88d769a3334641538e349ce334cc6e382a71cd9399e74f8dc7057e34ca730d14310b5397615d82a51bc5395642682ed11d5393e17688528fbf0b6c8a6879085af1f7c0d882d6862b0c5412647e787ca1f9c7a94e47839e3ed2721d09f049a0c643cd4e378aba483439d41258876049421e494da29a2532716c2f1132d08960a7822506490796068819483bf27dc0ef81e515151e363c68d2e850b23bc46c88dd050a23c26fdcb61248e10d424f8b03085d216642c885293d727ac47b4ded907a36ea146c8ff067621ba112c225051a0c8a6f5ce67245d10ae3c7842a9b7b01942c3878f01a610ba6ddc07b04651e667ae87992066298a6dcc40301a61af24f1c0d313c5096632082589b3f19042e8825984b241125fdc0b7016a06523bac77503dd1d7e06b878c83cf1d7c49341dd83ba370c5f581e71b3d111e5f88b1305721b7a0eec44703ba07cc0f88bfa9b6b271c08985fd03dd36ce54881d49b1310ec21e83fb23613606187879a9aff3e1c73b882b1a6107e609981f895370d3c54d8346848b0afc6974203a1e224720fcc18702de04c412241f79afe07e470181f7187d07e60fc820317d935fe77d8de903f630a2383c707069d35c66f78f1903f630ba5c0cb811249130e4fb84c2821713240854d0b905e0d1a679c3751621337e722838917fd32f60a7815f02c200ec4ef4ca7826e113a4d0cc8b048236ea11ec249047a329a47bcd691d9a0a9c6ff486b91ee21aa4c7c18300fa1e421ecc3d9003d25a61928135125a0c824abce5519be08fc700485b86b21e44012819501a20b7a42cc8f105d225a238dc98f12d226843418956812f1c6c04b485790ae216422b885a99430a4c52f4b118ada2c42648c46308c221d20f6c1ed228d320e00a911698cf167421684ae989300dc63342ef85da0bbc42845a18b42134a0b4ce791cfa3a0c7348e7f02d2370a5d4ccbd1ba608fc7274b99992231e25bfcdc71d3e0aa473648b386ae0652433c79b0aae032443348a380aa32cc6e3823f1c89115622a88b2867b326c21d4333867a224c19988a295af00146c4819495a70c046424a8f832a0c740f74a2796fe326a4ebc359021e2a3c32d499d9d1e302c1c48e88867b0cf41988984931737446e483831b8d254619b833911451c2e02a89510e1609241208daa8e17015438549539b8a3a4415f8d30913708d4543889a92a30154721494780aa39dc65782491b85235627b85010bb633c21aecd3d06ba34d2457c4070879226e02a8ad32242289a10ac055042920e63d08ade8fbf167c16d473380f6413a2d9d13b0e061ccc2d947a3a45610ea392d10b1f6911be1f88c48888708a418583e98b3e0b7a1d0c79519e50c4e03d82308623191431e89d685a709741044097812e1e7a137d067004908de221846508ae22ba083c35703de11bc56b40b18bc60c9a02ac1070162015403641bd9a1609ea02ac0b100aa0ec48e04113938e171a058c0b10a0a08dc089810700aa08d45d481bc846f041c089823500aa2ea411b804d220202c41378503075a2c0c8e8849f082643a421e426f820e044c11a8055175208dc026910101620eb45fa91d1041610c420985c307d209ba08bc4651135044e1d880b081c320fc42488390d062112058c055046a2ebc058810700aa044c11a806301c2045c2e5820b037a0c4c6d9411780aa02c491882d303420384083806300b2044c11a820b03760c4c4fb914b19fa44ac05b80b503b20c4411b91390ff616fc6a0837103121c0c0ca84970cfa03e40878117086a0f746bf43138c0a181c189431181620154089820b046e060418940e18162041c11a811301c21c9463a8d8119f909c64f4851281c302c417a82e100aa48c407082710f45038602a80b105ea0b84918810704e202dc05a80e112a626744b28683075e262a070c0b10b86041c11a811300ca015421880e107421f7c4058341234a422c51088610196235418883ed07ce2e623efc235022601bc1a283e906ae20f46b843a180ca0d3c1a3880b02ba0d5c4304313a07617242cd81d885a7486c4d54271820e016402a827112a20e844a3423b89ea0c4a058c055046a2ebc11d811319421814300810700c6082c0dd89f7016108de3ef8311070608da058c235016207bc08380550416130c0ec82d30cb645246414ca180aa08d48a5810700c608ec10581d9239236d4089424593d217aa11dc1131b721804302823501620bec1ac81ef0b4a327c21d81b3037908de11d8237048a32826dcc2350952452c083811305f636d61a7880b020e0ebc58181a506b21c9405a843b021e065220ac43b082a10f2244c4bf0be61612137c113065209bc2444db3897e0dc2654c4bf2322144a64fc50b09f6167a644c135032a033419348d38f2a443a254c4a90936144a083c05511a608d4083826c96fb005464448d78cb64332188c311046e091464f4313862608b2357c5552025041e10681070a061aba3efc7df046e091465446af820e15042a181bb13ee234c3868055022608d427c83ad17ea1abc88b822d002a) (ReplayFast.packedGroup 6 0xc04729806d016e02d4000838b00aa01640218d592496415413e89d7203e423424f81f505262b9a4ebc9d70c212cde1c58286963f0004180838b05de0a1a37ec0551b421bf46d187531b5104f6164873b23aa04f45fd4ae79aba37cc1538ec6944f204c81b882293830bb492948e1897e27a42fe85128bff124c2c241df839e14e205fc511193e17f402181ee800344b403680bf0076427c03591db01e60134024800111c20ffc4e0862b073e0ebc2ff835b03be3e9457345ffa13e146c05a80b7007601ac02486310bfd270605f803b00d6013400082ef1cf5238605f803b00d601347d345ff8ada16d60ab9118800302fc01d909f01e617fc1ff82e10a3601b405a80b700d6012431883df027e476c84d80d70156394c02c830105ee166c2e2914318d2270442581570c521d341e183af169216d411a8f21173223840008eff0cda2c7a2ffc0bf213e146c03680b5016e00ec03580490c6203cc18082f70b36450c42e873b0801136e2ff8584862b34cc1f08d3681b30d6408790f10cb62fec41d8e37062e29a48d840bf81b202fc03684db062a170c2df85b921360ebc21a8cb5144e181c2fe851109f63dc457282e910be3d8a513d09f12c2289c84d84bf248e2d846fd9137093e47ac4ff8b3700361bc265ac4bf18a643c45fa8f791f7d0c5626d80d9213e0c544b082f7144e2b6674c8d3907de3ada513ce2f1f65099e1338b76862b01b406c83af0629136e26d89e385ee091226dc4db01b202fc03683af048a0d6421a810f17f6278c81891b11c6e1d7a4f1c5c506b2043c5fd859b213e02dc05a8cd9089646c45fa8a271936177c3cd444b8896278a513ce53144e33f226dc0d9017e01b41d784da957b0a4c3af4a27a13e1d7c6c08e4289b7172c17b831589b60d640878fc1144e08e671b8bfa81b302fc036831508623aec2e183f90b7e427c1ef80d912c20ebc11c91d115b239c41c18d35053a39ba06cc5790aee427c1ef80b71ca6314c28983af23a208e475380d910762af4836880705da3b4206ccea7163a2b645268e71030627fc25a836b0706113c40386bb196a34d47508ea301b2194211ccdc31a5e32bc73c8e7d1d0639fc11c91689f4b494c0704f479a7a3b041558e729d770c5405f8431080e2c1c3af4ab39cce22ce1c18d351f4a3aaa18ac06d075e136c7d3806d017e102420183af0aee427c05a8e5319fa0c5455988b2862b2c0c24e83c70b3215dc8b385c10629136e8e88fa6862b02dc05a804d15e211b421084c91e8e065418a8ff2817f02fc21e80bf100612fc2c18553161102fe84f84db017e258417e82ef1f6522ce4b08b08817f136c459806d075e10ec05f8bf515a508e605e8238916701b41d78fa700da02d41808ab2910325842a9887981a203344598290900734e475d82bf1b99136e26d82fd0489136e204806d06b2394c05b80b5075e101c21d8417079206543af873b23fe0c5c41784d7049a1c2c43f88791006220426d872693c33b4c89d42e385da0b8c41f482b8c921722122c82b0489203e407882090cb45c44f088649fa3154c2c24fbfa2be418424f818f16c13ece6e18d2f054e39a27d7cb490f293eb602190551ab13c1e2ef85849c2b037408d4c6986b2385258ecf07006e00cc634482b90562c727d2c2bf1b913e8e15e8dd29f43285c5a24f8b80861bcc6ac4f83834a2af27bdd01f04ce11ec10e8ff29ef33a348d84f738236068482042459b8609147434c6798ce37427b8c5c30c0e370c69782b91ced38560bb8e1505bd0bbe177881505e223ba7b7c6f50086356482a923f06e23dae3a8879d197111e623c8cf7029d385601d8e1507793d962ba84789ec7445c3854f6189ea13cc1cd4c679a7a0afc7604c5386b2166c4f449518b8225423afc75f18a514fe29f8c66806b00e401a4f5d89be221c4d84f419ada380c15f8f409eab221c47649e1a2e227841f78f809ea7192461b46098c921822678c35919e114362868cb899eb33d40a18d8e9107220c44f4ec584423b12174c2e911893bfe01c8efe956701342368ab306f50ba648882e910513d3e8c488e4989300cc6244035806200d46374f4b89ba26527a3c23306ae07bc18e8bfa9e8704c46dd4f39809a2bc2798c6270c3a171a5cacb951e193cb61f08f729e4323ac40a912b155538be472895f05d2211a70ac1a50c4536d675d8e9907da3ada46dd07b0d3a236a65cc6491b6925ee44d8cf70e15241624b851291c338bc74e4871997222ec26f887091bf25ec70a487390e2240c47d903711bd1ad643988fd120a1ad44704f0d8f3a09a2783ccb3005e34ca77fc03318f13bd677a8efb07063bca443c4dd09b223ba441c86904ea221a432cf5f07e23d6a26dc16109ae220444184db10c93b46478811711d538be71781e31b8d099e8af804b22ba026c13346e5a3b61b92762c1cf095d1b3685d84d10d99092602a8dcd196e09247454e53876201b21ecc3df07b135067458ebb057a34e2694cd2905720a846a54d299da20a9c6b64ad99a7a37441538e72956f394c1538d288dab06b436a916492a316ec4f48a1682b705ec0ad418f8a16063a02fc27f00bd004e43d801281df08fc07741e792a2079a54cd15915b1125624a8ab693a7076c76247b380aa1eca391c87b0e45077e0ef89d28623190c18845278a4e2a62655ceff19551d8e02a87628797))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7b4466870d111248dc7ff88c10c7e207c3da8105104219348e387290b32204440d860d075a205a082c1a31ffe48dc2b091af0e061c0438286ef0e261c643098823248215d42bb8ccb0b1216644e388191022206c835840f020a10441c78817076a0db4293881c8c270ce430987b28c7f3ffc91b85610f4a23ac46d89c10c7e1934394463f91e20ce431f48cd9112230440a8fff246e158447588db119a241619c88f091b7332c4e048cd8762068431fc05511da23c44ad870107721c4c309c6130c7d22262e588891ae230bc40988a18f6e23341d88a3f1e3122262e582ee90c70a7c6e0485981363f2a409c0551d01200606883248bcf179c6f447fb856a37123f3c0cd05291e667c38e7688ab13a423084548ecb22844c1833513691bf62b680a88b8f17043ca85c68deb129448246e59366115c4d246c992fe0cbc4d7467b8a4a0ec438684f91956167c0e784d28bff146428b88888b8f17ac1cd45b585920c340ca450d8a1a0aec1508edc8a1b38441528dd889fb13f428645218eca1b2223fcd291c0511ee23d8ce7028e31ba23dc149028635e21f5c6030bfa33c20adc18302b50f661d88d5900861f02133c6330c4a171a11cc359019a43fa110c493207d07967d18cfe82a72054802884e819b03340f2413d9956036629084d280d72e3c7da826c8003036401d822102a601b405b80b501b200ec84f91db00d6146c024863104720e7c00083ff22c616d45fd400181b200ec8ed806b00920e7c000838b027908e6000815301b200ec035804900da02d405b909f0a3618c47298f8b23b644b41ef80ab0dea035c02c82e105ee166c730885d0a221bf4790415381b200ec0a98221a13e03ca0a9c0d9213e146c03680b5016e00ec03580490c62476c177830100022cdc1ff83fb08762b4c85290f30c663b240ab8bfa81cf1e6453183f10fcd03962cd85c681b3039c072843d213e10d403680010716394c11c85c301b208847a7915d003620544e080e302a5088607380e5087a01b411c85c3086a427c06c85bf225a426c000838b04ce0f6410e822107d6006c3e0852d18aa11ec71788eb10b22704767881288f7054c23f88e487d711ec2fe81bb203e132c0f08b6087b3099c1ad85bf00861e543e0861b203e13d42498f0704610a1614780808473039c0728435050a394c00080e71e9e01b41c5808104720bdc8ae85cf003647b41f5423986b2043c11c91b0850b039c072843d213e01b4000838b050a0bdc5a287c1203e127c4eb428586b6039c072843500da00041c5810f23622fec71b808081cb03941428b1f01ce01b4000838b1ca60bdc7ff92370cf6237c1ec87c11e9e11fe071881487b3407c23d8493093e48e2072ce53163e039c000838b050a19ec1ec8f4f1ab203940718883102a237c2db85c10376409483081e10d3e17fa1ecc06d01ce2c7c14280010716394c33d86f5016a0f6407186e508fe2d842ba8f0d0f3a3b147d5447f8aa6154470d82a708fd1b9600086bd80aa20a21ecc0e7050a00041c5867b07b204a4153850f08fe14447e8447f922611fc76c43d980020c7602a891a850b0a1458f82f70b950a16729800100da039c58f838b143e172c2a4854b058e0f643e08f4e827b0bdc43191ed050d039e14286e50aee039c09e80010716394c02c831d22ba3aa4431912b14f2205421889c111b50c7637280e7213e258414285770ae215e4729800100da04f437a80b7016a0e2c1ad82671e1a1e7480f849d0ff610c430d8b11063a17ac61686bd06922b9c61d9133148e07d455f47fb9ca600041c5813d050a01b407386e50dea15e42b8879d04ce0d6c2bb8f6f049641940b082870d7b270435e8801103d1b960738001071602042e7840681cf0a14073857700da394c000813d0b3602d402c86e51d5244ac3fd886305ba205407c89ff084a2c5606e88828ff7394c000838b00da29e42df8d590ac2166c05b80b50ff60d64812861b162a20ec1878e42962b0b6c4ff88830e5623c4727827d03ea2b9a53cc2870cf60acc09446e5800215c42bc83591ca61bd402a8f0d0f3a073c7d58a171d8a13d430d88df1189039e729800100da0a1409e80b70b361b9402c85c9168a18ec073886305ba1f0440a80f903063aa4212907913cb037443440e780da394c000912d06b20e2c0738d5920c2020424f82d117f647fc51340e7827a0a145a2859b00da02d405b87fb225a172c2188d9b0dca3eac073906513ca1cec20349e58dca02dc16d818320f2495a073c9e511ea039a4f2c2db030641e41a78ec88d7b0d240ff81f11a22380c53c89e4827b1af414284310b8601b4000838b05ee0d64040813d080d289e8d0831704992006513880093fb1eb41d546bd9ca60a1417b859b06b200041c58a1f213e086403686f5196a27f48968409162a3d8411990590d792c5612686bd185a2c524fec35913fa41540ef8c68996b000417b83591ca61bd4142806d0086356482a87c1039e31a62048b999ec2285a4ebc293010123667ae8f54850b2e642888001071601b41808b1f08762e644eb82ef1ca60164142915d1d52218c89588150d3a2362142ce530c9e00041c5806d06022c7c21d8b9913ae099c10e8c6910c60a12634d01f1ef6124c24f920721d1054e0a98d5c93af02dc05a83590cb6043c8d889d70aba2fec8ff824c97330bbc58f843b213e) (ReplayFast.packedGroup 6 0x3ac1bb89d70f4e277c012815f223a088c0cb86e480130024139816502c214441d98c5d196a438c29781cd1fc21e942c0843d11b5002612683b302ca3e5438681610a22143c17e80db0756035c27f813f046a0b84634820d02fe1634327863505f6148c62d8cad09a243344698cf1129e1aa48ab823315c617842058559159a2aac3f980710a8a03ec07e805b07be00241528f2280130d941b986e70cda002404481a9035e31ea152c9151bbe0a9470f42fda1c614bc0e187a5087a0cd43eb416582ca0932161cb011d790a363918bf5092647e20b2c70d09e214442878cd502ca271c6168cfd0b8a170c6268273217626740aa8a470ec21eec18c891310d205243bd41658a2233540b28c8502aa0a344ce82c30ac90a3617082130a2233540b28c8502aa0c441d9870d051a0b0c6078c1505fa10ec1ba8c9b05122b8a161c9db05c21f1c407838122ae09dc16143359c660aec1508c510d42229c76c83891dd10c4635a8311133a131c5d9856510e633e43e4431186220a346738334990b42ec64286df188e40d4521416599aa143c288820d19fa193c62d816499fb1b7c1828c0e98b713c483b8c5a985b305418287d682cb193c0dd89f709e208cc6168a47001a005400e86df15e203b4469816499ab144410e8a4719aa0d6c38687d70dbe17142e183b321c614bc26890cd19b22b8c8e6855b00de059267cc1a3015e38fa673d14f10e613647694cd5843a0d6c287851109e21c34523864f0dbe0ecc1d390e30a5e1dc4268877515c6156c5f282fa996b0ecc64290e28ec30d5c3b0913299230d2417d8cdb17220a2419344a189421022642cf9f076631740e949d9992221aa409c81313b11e4e5958792800b03ac0024bef8e4642ea35bc5cf0ebd1a9e10081f517dd008e0378305004638943538634860b0c1435b46318c6208ca637c3df00de42f2634c15f200e36ea58cce971d3e0f8c74d43e5a26e0f948ad4839965620e458c4c5d9f320eca62dc4f1036613448be8cdb19e1313610682f522f931166e38e9d03f63032408d13310de21d482c88108dcb1b2462e8c590dc91e9607587a48b3b16745714c2d858e4612614d0cd1f8245f25fbd01923ae127c5094bf38eda44cc556827f1dd91c8e8068bf50e4642441314be199a62f621e4c3c915c52f668c883e905f52eee0dd89f69723060c18682de907303a407588388e6b1cd47d54b8b87122fda0b7c2c905960c6c0b7819496930d5c5234b378ea6319401f907314ed291e6f58a46963f295c76141d3a17607440e9804f07552b4e38e85cf08052b4619d88f086ef10ec1fd8377085d2afe2ff83b893b70c44320864713b5241648281ee94bb02845c847bb93d241dc0f743918c3e0e4219ac3350f75294e1ba85a094870a5c15d8bf093bb003452e4905898614c23facd7318de086c692478f80fa1e3a357ca4307ce294a225c90513ba3cda20fc44b0c5e107c357444b93d241dc357844b0fe929e66fb8ecb05523caa531d0f31f3a156c893431b832a0c6c3f3447b977628fc23d83891b2a050c67c4a578ea612ec25b8f5e940726bc1dc89b28f8b280c3e28a56947f30f479383891e79240e89e89028fbb3cd451f475b8fba1d6a52bce091c2128fe7a883e31ebd280e7138e1d1c19279e7c08f5b07ce3dd2479cc5b188a0f8c62647dd91e60fb43ee48f39e5a3d62435c86b11e5277679d83ed1e49275e099844e939f22e422d88ac8f9b189c31787748d53244c35447c587da0f8470f43358f9a0cd43e2496992d20a445a489ec92d30c944b48185169218fa4d2c4bf0a2215fa4c7c3751b71260e03a8db69227397471382a11ddd236e46d8905920a0a9493149059dd60a8471148db9e763b341548dfe919b189c31786330ee921e643c82928fbb0f8c7a64797899212ba32cd1ef12a90a5e3ee8f6d1e920e1c7af40c389ea0c6406182968b9b242483789188b93119c43743d1a1520f4425745af9cee30a40578cc6894f19145c586450b5d126661a80af19a90016002819503260284012449180f2295a0decfcb037908a6064879a8413129c248849880d7142403541dd886a2ce4217406b8b92083c02a820907621c34021826d00d60d6c39e8e07031608a44ee839f05d2077432c45c9841223340a8864d0b3617242a9839f031617340bd818306b20ec43868c53097e1e5c2578539075a2b5a466c20f05c6418a214c5970851230e48288c491430dd421a45eb863217aa32cc8c30f6e20344648659119d22261528e6890db017440a42098a120822410ccbb07122efa104c2091042041421d90f11f35208610781dd10da14241d88105190a2082436c05520c51f263e487bb0f9a40dc3e246b78d6e1ef2411cbe11aa22f646af48218f6e423240fc18b131d20760be89e702b9206e42682f1135920662698106902f237419788f09027117c4e7481188ca21b22bdc5730af612ba3fdc15105c51ed661982bf17a51e9607487a685c70b8c8f645938b26214a3ccc2950a4117ae27a85ea8ddf130c6d942dd97ea0b7231fc0cd0525184e1bf877115a118367c387990ff63a4216ed0f106f2280c26682dc8a4f167c08344298b320dfa213cbf3070e384a210c4fb095d10462108a28820b04142088225185e35c44504411820a0bbc409440f9f823e7c2138429099e47aa082c105185e0e3e7e68f18820b)) (q (ReplayFast.packedGroup 6 0x87c103887b079210e40328063016e0d7c2c343c9840e438c3e083b28777003c90243a194ae1d4c70884b31c1d0dde2d083c886bf0074317824d04be216c17d42fd86ae336c66c4023806a008a084c03b144245b4064855e81770b2c18781ee803f001479c801f0a2202ec00285c30876106c25f8001040e443c35084ad17b102ee0848005003e000417e8c750b8a081c3e080ab03b6144411a80b7016a346c1d78413083610c45818fbb093e02ec09f880b0dba2fec12583c5232e0d7c0938165143102ee037811d049a02ec00e82230f310d7e1e286af1fde1f1217ec01f000a042421d84130002019421e804d016e02d41d784071f760d7a10dc6cb0c6a086c2c6418d9b9e049c74d4109800a007c3868001040e144428781090b8610ec20d8be082130014026801f00ce00ec007870d0002081c17081090b8a0bd40c684130862039c1d988a121c62b8c712875f0aae0a861ab828e831b0134033803b001e0db402c80a322d6127c1508abc82130014026801f00ce00ec601401f803e3ce4002401f85fa0014000801f00ca076c0268511046a02d427f83af16063eec8e8822116ce04241ef8587178e06345ed84030692291c1e385c7078a049c54b418d943a146c90b89d7031a171a17ec0050002081c00f87c1000a0004032804d0a2202dc05a83af16063eec8e8849f05fa0bd4133863f06ee1024208840086ef001441b854a85fb001405a80b70002019402682fd08120d7e1af82fa85fb1a3c17e435f86b2043c51442fd85f6193c17e8fc08623382c6728b1f1cb50bf6069841e85bf163436d852301fe44ac86192110fd50a862c686db0a460eec365421b9b7e239a08ec34906ae0c4205dc24d23462a3c8d0402381761a2c34d87f5054e3b5c728821b1985007e002804d00ce003c011800105ea0b84103803b0a2231d47e2850f09fe007c4b085c10e1a0db402c83b3074e438c15082df067e30c42e381ef13ae17841da837516121634291811d0d950b7e17a870d0692069c1ab81ef16ea33cc69542a18e1a05848d191a1034e07bc3ca90591a56263c5b0401f88120ecc871854b0b9e007c71288028047144400283b3074e13fc287870d009a00040338207001e00ec134857f0d1e07cc011864f0f7636042a540238a1e1ce42bf80050002081c1348161004507ce30f87cd2171008e0118d4082cb00cc1b586c50cda1a4c0429183007e260a004c09b10f6081c032806316ee0bec10f885a800b002460782a1049606bc0f98c4d217630542de85c5000a06444f490770f7614443b789e902c90a8600482750a2200145958c0f133a0ebc16186dd17ea0524150815510210a8600482fd181d09d64108cb283e700240028c0f207a06a6106830082cb0bdc52882df10ce0d22004c51102ca092c0048005015608d40d4868517e2111453782a123063b0c333866d03ea07cc34d86c70d8a312c630837722ca45a40d6845b04ea26ca150cbf1097a295c25b85c31ead06a612581af189a3aa41d78c4d02a644ac89c90fb07b90596288800902ca00140d4835f02aa42ec36f8bf114860ae415081f503e62c4c4198c2486bf3aa459586dd11062b444868a3e835305940028b2b06ce06a452387d70dbe17142e180a3239a104c037844f1e8228fc0738f4b07410596288824d02ca313436f835f148505960028367075e05921eec36d17ea055492a43a18de221aa004c3010012092c1d0844517e21a1400281910a2202ac0ed820d03620bec7c681c1038e0b3c0e4850f09fe0ebc5718ec30c9e1014092875312150e8617e830085ff06bc8be40098602144400480db05fe0bf41d043d18b420e3457143a185f600143b78191029e08340e4864f0b3a10ea17fcc4705fb0bf4002400987420bfc00283670136053c170876f165606a400486df0a1e0ebc5fa8b94874300141b382e1165606a400483738dbe0bf681e820c8353419410e908e80131d943b68593139613644f0400585fa00140048c0f0a2206a41afc5c3188d06a65f88297057e03ea004c2fd000a1444004824b046a313485d8273182a170c0aa87c711e221b43a681551832306c5f38bf9181a2ffc6088563035229bc0dc84c506be1a1a002c2fd000a303c1398005181e0bf4288820d01b606ec4fb837287030e0c6104377989e315c1c18c4286e70cd414b864f11a50cd631a8567054900162878004862306545ba81ee800b0c0417e84ff20ee1444004870d041a2fd48be917f09a20b3416783a7095e193c2aa81ef1852336c21e8349074218e40ab815900090bf6004824b1bf90be620084a107b90a9639b87ee851b290c36f41afa01a0a32051c7710146029c1bd4165843a08345238c9c80b7483c180400982ca1c341d981610a22143c27f80d71f2e00244e3805b01f6303c60a83a50b8a170c62682f921760bdc1268cd905be0c6411440fb85c209cc29182f5225616345b286da80b700240b28f9502c2035c27f850f0a220ecc09f870d046a0b841ad8a7118ba438c297877100ae13443d283d10b8e03ec4ce805b058503ee1d990e318ba035c17080fb1fc21034354844b00b6104c53c83e11e4503ee06b82e103b60bd487986a900b62ecc53c8c65097a2cdc1f68d431fdd016e3648fcf2256455c3f9400982ca3e5c288816107661c340048c0f133a305416183a5087a10ec209841901d2) (ReplayFast.packedGroup 6 0xc7c8d68aa2860b3ac41f38ebe85bf1f744f342b1860a0b7c15882ad1c4d18fe02a8d1e8bcf0d642f3458f85e2163a296d1190579077e29681de8b8321ec786452b8c3a170219cc339166913ce2958a5284bf13cc12f4633836a2cb2312c1b31c09182e0d889f08be3019463f45e78c962352221c1b3088517861258bae8baf06d456745c79d1a43c22e0c6291b0111563448455139d16764a0893708be21fa2c9d0590bba437c04840fb81f6125c80c4495892a22dc45f8457116115fe15e8f9d1d9108f611e89a112ad15960c1818b0f1d158e86b91b48ab3112c0a4814718d515161348e07030a405a263d14b0dea004a195c3370656224a250cb9f0316448a19cc32b06722612012c0eb01d2009224ac81308ca11644ea445b85262004148444b9a9e3be40a28cc688733e44784441b903e0b6a20ac0431c0e2eba208c4f10f12422a1eec04304ca2eba1e8c4f121163f2c31f878881a30a4c14880d12011097e12f8fca847b08f44ab43778f3a3eaa1afd113039a18bc4a6431184ee1f8216fce01056a3cfa15ec2bd05be0c445b88d0486230ac41578d12857b179c5c08df5057a340a186c61f11990c167c98ef885e7336c19242df85660ab415a8d6e850b23cc63142238d8e0e5210dce7711123a1a0e9c63505e21632096c0cd051d04860968121208634320b2c12f00f904b66b489351bfd04ae15f8be682531a5c106411f9f3e3e640e9411d9a2a0afc6ce4109955a26ca07dd1d702662fda040cc1b182e0f8c60940239ed2317a010c4610dd100260e187a6800b00140048000803f04ac79240098102001410381db003e144411a80fb004604241258b77075e002401084ad158e443c5b085c305ea17042dd83df03f2469450e921f05e62fec1e281270251002601180fb0a22020408484ff000a092c00485c3101606940318065016a469463f80c50d1e28a2084c1a5061a0012011c5110102047c1a484ff060603ec002820704962ddc03281db003e08d405b80b5023a0ebc5e38109036a12b4135910f16c2170c1ef8fa70252049c68c802304a22ada084c34906ae12fc10381090b0e17042dd8d090a72101208fc14f000a03ec0328081003e144412684f10012170c17a85c10b7602dc05a83af023a086c47b8b49148e087411190db1f5e182c6dc8b60801312fc002820705f62f8488783590b3e05ec00483af0c9e3eba084c4bf1fea08842a68c9081f71c340408005040e007c288805905c203ec084824b023e170c17a8fa718ba0b7a08fc4bf1fea2f84110854d13fe3242084c0050a22007c040820701f60eec12681610212170c17a8fa712c223dc523821d060904262888081003e0bec2c087cb134903ee38684bf22020eec024804714422f842b889fd0765020600280fb040e007c11a828506be092c04082f5021227fc1ac80b5016e02ac1d081db17f6202c099812d036a12b45e4811f0c3e10546c1831102ca33b2084c2f506b204fc05581db02ae2fec08783a108760f440944081850a0d7c19f800501f602dc0318065010206d48798bd08103007c040800501f60bec142835f049602d405b806300ca081c0ed801f046a055c1bb86330c6e18b44fb83c515de14e403e8109004209ac079825107be049c544410995c61e7c0844377846a001400f80fb050a0d7c0ab82fb027e02d405b806301560e8410381db106e26dc1ef84310a92487c7d3812906ee09ac7f781271932094464943d19fde33b21afc285000a03ec19ec0b7061b018c65e4285800a03ec05a80b700ca007c288811d050a0d241ab833d061a020219ec511050a0d241ab824b000a03ec03280b7016a047400f833d01010c36164830d17f50cf60da85d7019a31fa142c511000a03ec03280b7016a04741af814f049a13c46f6828505ea148410dc24d029e086a142c065016e02d408e82fb06b22fec16485208437086c00e91a30199086e2c38223051d047607680c507aa1f6c00e86330c4a04748d140fb8436001400f83bb01f60cf417a8161067e0a1219ec0fb000a086c103801f05f60f447d38161067e10f4203873b06790f4617d835901f600141dd821b06be081c00f851101b6020416583d1067e193c3cd43d19f8a4684144841a81f700141dd821b06be076c00f8511046a035c01d910101e6011c1ef8411076603ec27f8aef1d4e0eac1e88515049a31a40cb8a03087217c41ee8e8888733a7c75583831d8110461dd803b01e6035c02c82e105f610447d3841f87f63a4a208c2a50b1a18d431e8aab0a450f46880833582b2055c2b6421b86be00140ed801f0a22016411a82e121ba086c17a82df0102319c73385cf07061d0c0938dc8843700141af820708220f441258357000a007c288805905c23f1417d821b0c9e0cd431786290efe2e443bc82c9083e471437e811e866b0d5c05d833c84373e9c50f83351c7a086a1e8c41106ae00141af8207003e14447e282fb087209341e8843b071a326c0878a27083e47142b68c87244d107e386841e87a310ec38683d088733e9c19a83051e75107e2958ae288371c342698ae2882300141af851106923f148d0435f800a081c1af824b08172ddc6a9435f800a093410f820721c621ec24a850f06be271c1d9835b00ca1f0403180b7016a161c31487ed0f390f760938df90706380a1e4cf2f1e7a0e0c793435f849a))) (q (q (ReplayFast.packedGroup 6 0x2cbc3f382c9107a2fea1e6c2f510f21d7a17cc2f905ea21e42a542f985f620041a285b50fe501a6055817f097e172c44a80b7016a099c532824500aa01a20bfc17f015612fc281850b079a099c2e5864f075e069424d8497112a02d40c3800102ba057c0ca8065041618e41a389f301e617c482c8227080208ec17c84230d910f36170817f0a060ebc0d280ab097e126c13383cd016a061c7e4819502ba03e406b8fa700aa12ac35e43cd834a004c1e68c1484cf12fc1ac8267150e274c4be82fb10e5061e405800082ff229c3ec850b0bde061c0bf835720a11f660c2817d008e44040ae45ef8a0617bc24b84bf114e0ecc285800107763f1410390e3222e1f6417d82931e62152452f83ab212605823ecc5ef114e00042818207092e126c1d990e3175e3f141dd850b05ea193c3ec817b11622f2414a88a11e72013405d910102c122c6317914907551f664f98131068e1f640bb8160914f140c28584bf0936125c45383b311623e5460a8751024122c6106834720b230544508baf00ae06bc18582270a960094811875b2329229e2818b8f182917be2f784bf0b9601a2450cf99175e3e9a2f7c4bf00aa172c44a8f0b1b6a265c204803b000217bc105416f82de21e244ac211020920060b0880110ed1d3e0dd89f703623d92243c6410342121c381867d02024422340c001020919be0808bca811f023c3a786810cdd224e02a805905c20ec4414865522561fa47b9458b9126191c2c5489391f6190c47e488f87f645b2444cfb70ebd1fee3fd82ee910b00d4624487f84960dc2439c3c5145a2a4c7e38ad490e30af476486dd077921ae0218bac90cf0d3c6bf485b9cf2049c6e14069972e01a2409cf03024e37ba408cdf1024e3c123d2ce791b863a0c743879387da049a341c6831231172674f81271ba516de7888f168b431724435406d80da04120bbcdcd1d3200e43478c15007605dc00085b7007e1a447d3866b009a019c05580b7016a3d9c10b8cb703662e1c2c3444787c245a21e5c1ef059627b21b9c03103710a0e297824b06e60f2c1418a3106821e940f9c24b06e6181c0f980430a5e28c43af41f3849629fc1b981b304de33dc22384f10366445c7e5801503e60eaa223c0a31f310dce1d683708663141c002432b8826168213dd1e7012104a61428d7b05bd01f63b780b9013609ea009c81105ea004c1d883af000a01f41b984eb21ae18242ef84470252204c037832b066210c4341c91d12121a0c4884447888e1f021b9c07d07620014094881303cd04a61b9807d80260ec40028811075e0bd43c984fb0c02142c302885b00fa06940ab812880fb20441d783b1000a1e4c27d86010a16216c17a807d0419216e43d8f6b041a33645fa87da8f270ec4002881105ea452c3c9834e90672fd462347a5946e1e923c9c1a50f25208641484ab8956248a409c1a51656057a39bc61f248519163228736812f1dbc59581a5012e2b7a408c3af041a2fd4408843d1f1a008a408c3af041a2fd400982fb1f1a107c011480f9682248a167c1ef059e2d723c9d0490f251fa63f480dd0d79200e15085209003200449d8cf4900335a466e81451e6d1cde32389428cab015449045db8c2e411a275c14f194a1ec21b2c3650ca9111e1d881c509d64152137c6050c021cda009c26f1352004c10685db22fa111a2edc01310020bec10681c5075e2ef45fa86df0bb6079a137c52100270ec4400820d165646941d78013059e0b1c1a78cf7167a1c1a009c20d075e200459591a5002601f60d883b1069e0bec3028601194a1b22009c3b11002026c3c2887b041a07140e18adf165600f41a782fb068a142c6d8801300fa09ba400c3b100091fd616388788f271e4c10644ab8956248218bc2c9062e06523f9cc9b1919117e49b845f12810cc648c8895066225da3f7c7592296284a3f6c32d122d1fae204840708262c1a3f4c05510ed1e2619587888bd7155c2f581ee8f8b1f1469947dd83ce1f5a3edc043181d1f66696870a8fa713241bf476780861d7a353c6a71889006e0d8801b0ecd1f361d88fac8f972d4432d468583ce1b7a233c46708c6118444245db8a161112233c94108ce21fa179c14f05e511160a785db0c11090636f844504821a1218bc07b062e36343f347c9861a10ba3e2cd3d07122f3a3d2ce390e0d1e6620883708f2f2fc4222823f0d091e3e1048bf1056a0a5a23fcd291c3211fa3c4c917065a21da3bfc6270c3a2382078d06d01e1109e4b8888f08be25b2011c023084e1dfc7104427884e0aa461183871dbd179683682310bca11323bfc2a91dd10f361d883cc8ee3125426f89030ee221c23bcc87d0b391d5e3ab819f0fd11dc622f846511f11d5e37e884c822f045c3ab46a78d4e2b223b6c6f516c1174e2e98dc7096e3a723b2d0f51ba11d8602a89248ea71044385475180862bdc5d747438382438a095c12b18351ade35b84068243236c7ce81208a1b143453c473789f61dd2391c043175e0d6c0f746fd834633aa150c2a112591bc64f4879688431d443d885970a161082374c3ed07c23ad2373c15701d91b968108ce304c91b2e3e987d508ae1f622d1c5a310bd108638684208d9327a448246bf83920bea35ac47108ea11dc4dd45c993b2172447f46af8aca1afa354c50900091a8657289c710bd1a2626181d8826b007409a82328d0f) (ReplayFast.packedGroup 6 0x3d0c36e824b021a3f2c56f410d821a0f7c02c81a5027e03dc05584f1049621fc3998fb71c72065c25891a500e203e406b834d0d7a19548958424821b06f42788435021a04d20dec4f1001a00ec88b8f83046504360d2801501320434318419789e2092c53f81bc826b06cc4ef81a509e204d41258a7f1f9621848d24135834a13c463440f789e206cc25f818101ee00040f081350a9e18940e28ded0dba03dc0008197097e078410381350a9e18940e481c5080a0ebc02c847b0856038223dc4bf0a9e18945b3854f0862443a215cb5f0e36067444c44058a9e3ffc88741e1897e065c1b8889101ed04d607b800109e206cc25f81350c4a07146f684cb039206040dd89f7032e443c30d80b5016e21e436e8a6513d504d60c080f7000206ec4fb84bf032e0dc403281b30aa2153409a821d043e09743ca864f0b7e10ac051833d148e007a09ac54d0aa6127c0c080f7000206ec4fb84bf032e13c41b8806300ca06cc09a8ded03b21e841918bc902f60ebc20286dd0c9e16fc1ea8a4711ed065e0c084bf09e206cc3018197095e154c23d81bb03c20974288879888f703dc25f81b309e2065c2bd84af0aa62b94000806303022244543841118ee026c92d8043087a3e9a0cbc511097e127c30185fd09860c5c07b818109e22a1c7e583d1016e1ff207bc47b01ee060425f8371032e060425f82fb06021e143be879888f70ebc0c084bf01ee0dc430181970bfa2a1c27881b308f631dc0f787750c4a133423e447b80862cf4831820f05dd03de28880f70d5201b4108818116561b742d0806f08f628fc3d8887481ef1aa4036821103022cac25f856109e206cc41c8511075e03dc50b85710b1621bc17182dd17e20ab436f486f80da152475488830e5623c22c5c21d013644cc2e084d10dbd03de036858b07be08d42b0910f05de334c7ea88131f7203da18bc09b0b81065e2bb81b3097e192427885fd0d422b9426188a3138e15bc5438799045e422c7e581ef0992164c3f2801d13ba402c02188ab12c246c46cd831705ea170c0cb815509ae22f455f886e914712fc27888910f3208bc00e912d12c20bd41e84891800a0f4243ecb5d07a114c627685308ee32fd41054363946e18ca01cc03900021dc45f140399a7e35f468984bd007201540ed81b90d2219ac1b180ab18e6344c69f8055164e361a1b1cd7d1a2600e425e8d3f00aa076c0dc868b0d8e0d8c63981271b2e361c03a812108ba0e541ce83b28ee335f41c48d9886c70d8c43e8d8486c735f46398d930ee2344c6cc8d3f00aa0d8c093868d0cae497c1ef87711b32344c25b85331a3a13148bc84e08ee336643b88d1290fb409c6be477183ea34fa30bc29b0f85129e451876507062c6a24dc161093512560c2817d02b9109e32d85d721e103de21d865b00da03dc7cd88110ee22b9a07bc1db041606ec07b8811108231c426c885105ca25d44b7872b112103de24a8807046e136407b84271e8a068430b84a6883312fc02b84d106fe10641be917f036216fc4f484af0a9e154c658852f14b5022e1ff808a846f08dc45a445f90fa117a21cc8b108723c72458c8b11e260f9c78248b19f220f8c78048a786721b7a44fcbaf181d1ef67358e91053e39da10dcf8f04351d1e44f87470f7922865fd8bbb07a1030601980c090e739b469982ab1d3d02c681187e501610c7e0988a63063d1ffe5b3903a8dcf031c37346b187621ac440a472d98660aa460e449189e21244118455780260842204c72d08110f6e0698afc82df155c0b74137826e0f6a3fec31706e11dce064877321e51ac647688eb11c6068435847f996fa12420dfcdb71cb206fc72f83831cc906fe0df903d1c5506fe7328e59194639243b186910d86015401c84b703c602ac1b58fef07be04fc0378d2707de398a07ec0fd037d1fce25f8f7f236a0e6c65447dd80763ea23e1cef11dba0e243e18c268fb3166c41547c38fb2379c3e18ef08fb33bc473a8de7015607d425b8055198a0dcc348866b164e3b923e9c20700011f0e73a81f500aa3b7425b83831dc6424c6a68cc51dca04840a28eee8f7f0f6413647b1867621a23a0c7750fa51a9e51d86a7171638a2325c64b171d07964a98af903c91ba65c78001075e0f645fa87cd1ab2026c56f8685a49e1a12364cf9f0f1d17be0f7861b216a058a2dace2d108d16667bb913a8a972ebc3af45498002418a28bc73302b90c1658c86e906090f461058000869b2dfc3bd8eff161e29da0bfc2dd236104860188acb06e501b60ed800103d9008e1e8806900da05fc28184bf092e0d340039101182a2e3c3c282fb1f3a008c05185990f620d3c090434d80d205fc28184bf069a142c1a781e718de28ca24dc70b09ae21da1e8c50300d22ebc0bf850b069e079c745434d8a1612fc0bf834f03ce254a036c06d02fe01a428184bf092e142c1a68901175e0f421a6c5cb069e079c602834d0afd01b6034806c88471f0c1c58f98869b0ca41a69059092a108c24d88770f7e22ec45f8741116d126e24d87fd0ffe2b6c3fc449b833601fc49c893f15062512211cccf19f60ad464543d1869e18321e6c5170a32256218bc3d104cf0c5c2084069897e01a45a5826700d205fc25f801306020bdc798854919960be61a787dc84cf01a4055817f097e126c24b80b7016a00041338a65040e0be402a83cd05f6)) (q (ReplayFast.packedGroup 6 0xa6c5994405956a2ed42008a6b05522c5a200cab5150210045da8aa1054e2c5a200cab5057e2a021f5c5510e950c16182891a87af103c36643c380aa302a1bbc0551d1d0d361ce8bf4863738d45eb83ef1ef907ee69e8cff03b607ec0008bce817f0d6405f4313807a1782158c3571911006e8e4801a852714442c941358c5a04d2061c61d01850a3617a8000842f1bf43ab41e18c5a14aa01ec3b1007907760eb849f0362124c1bb81d083b346dc0ee41bd86b63daa0c4d14d083505ee281867a817f180c05f41358ab60c6a061c629018504b625f83ea81ef177c1a083c2819f0ec401e824c80fb0694034834302bd01a64058b2a807b033c01e806906e204d403e80f7025a05ec0c4804316450626302860109e21ccc54381b304de33c45be8bfa82f700042e5911701222404185897d0d9d04d603e80f7019e04b401e84f110b22a1c05b912f14ca091402a8800825b00f40348371019e01f407b813509d6000410385630f8204b209aca8709e206cc30086050226000403183af16720bec67880431f4d01a601e807d00d1033e03e803d09e221640678a8701ee06cc05c817b034a2a6c28586010c0a04d41178189001a005400e83af08122ce429f83d70eb60c7460a4135819e13c401e8859017205ec54d850b034a0d140de813504ba110a0dec07d007a03dc54381d8819f033c278803d10b206f4543807d01ee07660f081d90209078600982f6819f00f4278908b10b206f403e80f7019e177c30482fb112906f6067850b007a01f407b84f1017206942b18135045e28dc1248800826b01f413481cf038236c41808104819f00f403e806906e100f603e80f709e2092c28780cf16561dbc1d786a90dba00f416e8a1f05ae2c1c200806f057900f612580cf0d522cac36e807d01ee04d401e806f0802173c7644135965621c2067c24b01ee00040328063000a02dc05a8891197a06ec4fb83d5057901f603e851100fa0784067813501360d6c07b84f10366010c134850b075e04345fa8cf7051901f607b813506b6033c0f081bd000a01f20dec5570dd101f60f08b2b026a412410e824b00fa03dc0de86b9038201b476482bd00de212c1588fd51da107860678135013600040f0821712020a4c0dec24b03790a4e09a800103c2026c0678217120201f407b86f5249e15fa10bc0050fa63fda0f0c0cf026a078412e88910085078627881b303c2142c08641e1800204d404d82690fa6070405b80cf00aa0d6c03e80f7105633dc0de88771fca29940cb41bd826a03dc10e852c819f078406787d3026a02dc04d835b00fa03dc5328244819f07840008063019e04d404d807d01ee1f0492d862f037a085a119c8d91d0907860f08227875e2fd460741e1826a1f04067807d01ee078410bc511068a435a0f0c1350f8218a431780cf01ee142c18b90d70616303c2af8413014507661ad80f70aad033e067824b000a03dc30640cf826a033c1d782c3013611b475340cf826a026c1ad80f7075e033c2368bf50aae055435840cf826a026c1ad80f7036607641138c0f000202dc41e8587037a06540678217080e46da0ecc1d905c213c403e80f706260244006834b10e10766278813501ee076482c831308a6113c31492071c0e090c3e98c0e83b304d41ad807d01ee08dc4038c0f1cf6016400080b7040e1f0431781bd092203e41499211113906f605b809b06b606cc113883d0b0e36f45fd80cf042e1aaa09ac07d09e2084c09a81bd150e452c117908b002a01ec82c83af06fa076417081e100b22fec07c82331d4e08dc40392110b3a0a4c45288b90bfe222c3d986a3212d0a4e90891048467015443b845f1125078654380f70aae356460741d989e206f41178015026a452c1d7837d2116416403d801d0dea01f407b8a370d0a22841e881d9021e43ac21a41bd826a06f4000876f0496001403e80f700da0a4c119839f069a0782119c0f700fa04d41258005037a0b8c036823504660d363d888f085270bbc11a806d04661524568888284673be47798efd0f2637a20f0d0bb0dbd06f6002824b00fa03dc27881bd046628dc15e41bd800a092c03e80f706ae084405a80b714ca0af209ac51109e22a1c117908b002a177c09a81bd0876078414986051f6e196c43e429383c204d428584f1045e44b4845801d002a06cc20883d104cf3e1425781c9052507860de8135087613c4117912d040e0784096c2fb016e04b20f0cfb7191d06f628584f1045e422c07b85df0c12007403e81350a363edc54381b31ea61d9c66c41978ab2112c66781431ab504d607b84f1045e01f451b8135032e2a1c2ab41979ab2091209ac0f72116177c54384f10026356418088890c1104b6278908b08223f2c1ac826711ea0f42086c30d138e10ea03ec10d0a2201f4805908a80fb04b404d810d0a222a1c0d280f709e2065c300873306820654087843b199601f400082f5168904b6086809b0a222a1c0d284f1026a065c3008605068204b417b82e30122145c0068015111e2f0c1ec8168832f043428881a509e244ba09ac09b0a222a1c0d284f103664124897818700ca018c0ca91a51aea218420e843119ee0bec12e83d0821b13c4086813504961ccc04d8adf01360d6c8d28639034a06cc70b8622826b04340d284f1225e026c1ad81a503662b7c10f80010b0e085c898410d89e2) (ReplayFast.packedGroup 6 0x18c45a983539f862e341a986c08c730fcc31bc3f116c518c627b84b903fd13de239847123e647ec5b14353828a0d4a25dc3f303fd111e23984710eaa0fb437c41ffa3e6198c53b41f183fe1aa4223836f03e22c8411a8b5323e612ec36b41f183fe1aa427b8447046a07c41b7462d897200cc1b586bb0d8e47cc5c441f1897200cc1b586bb0d8e47cc594803309720dac35d86c50d8e1a4c8f981f1154d07fe11a84f714721aa45178a4f088e07fc0938a1a89ef0dbc22384f714720f7c5b183f107c629b43168b5689771a4c54e81f1897607c41b9462d819608d45a9807523e61b5c3368a0d0c4728844fc44f7846a0fb41f3840d1746292c5cd8033171a13dc570824b15620aec5a344f788ee01cc78a86d70cda4584506813f0fba282226ec1490181111e1b78a8d0d520ad4574440d87da0fcc53e436f86de1034508436f96de0dbc55c8b93176229548f986c70d762e7422380ad1742482c5d5436f97060dbc5b7440d96de0e245db436f87062eda184c2e3149a0bba0dfc07300ea06fa10dcf4f081a093c03e420f80ba067c38187050cfa19c487042058a0213dc29f41b7800240420ccc03d02c9048e62a84aa817310ac01d80b880fb09ac4a581230332246c03e806f115214444cb85811332159c01c407d8246066448d89970b6a026c1d8899515be0004002807d09b216044cc85671e3d06664cb85b50762265442380551326068410d412387622654423820f123606dc44b806f11520cdc02f834f068a177c4c986470c9206644ad83090e06257c33e859b0e52168c311852911ca2b9409141b79326083c48d83b1132a191c02a884722721c0c34c836f11ca137403082ed036e08121b7c3b1132a211c323805501360dbc82f8b0d0d3a2644465895e86df211c17082e512be232c3a182dd132210d41b78986841f026c4c9820f112e2b7c0d2800100c601942158bd0841f211c1d889950c8e44e4381867d0612257c31188e503820bd4107462380c20bb470a461b8936182e0218fab175d17fe67882a084a3071412842a792e617fc01c82a70f8517fe1548c96833721dc0cd87d0808b011486c45f3808a1fe21edc04507b50cd602283348bdf01142f745eb808a1d022f0c0450fe509be022826e8bb701144354013808a004a1e5c045079505be022816e859f01141674097808a025a2e7c0450bd517060228b988177011405d459d808a1bc22ccc0451a91164e02289688b1701143dd44fd808a13f2114c0450451076602281d881870114061457f808a1bba2b6c0450fcd033602280cc84e30114138455b808a1dfa23cc04508f115660228cf68aaf01144a84555808a2fea244c0450911152602287748a7f011465c4535808a2c42085c045021514ae0228ad68a2f011446944eb808a2ce2266c0450d2d13260228bc2873701141cd44b1808a3362255c0451b1512460228bac88fb0114548447b808a2a52236c0450c15119e0228a2888bf01145324193808a064a22cc0450991115602285f28897011430d4443808a27b221fc04513d110ae02288608847011441b441b808a1e6a207c0450aa910260228794880b011431c40d3808a034a200c0450c450f56022856c878b01141ea41ef808a07ba0cac04503290d6e38784ae86b3115453a84e9139211944e240ad87de02b21abc29b0566352c6a283831a8d0b4e15a8038855f0004607429983161e0a129c19f210d09468f285c0831f01140c742398f3a415211bd09509c1088e0cc90d4843714f426c85da8013003400e8008841f1ae404d887b21a2070411c821f0f82161c169400980122a620f4c4310f95078e26c8598832312fc0d8855319a612bc2fe8603098505060ed800102a902b61f6803880bf017c284805f0a0a34c40218d611ad601541d68d6d18da05846b284b507061de42338a771ac610fc82c86bb17ea1b1c71d91651a45017e0c88d611ad634c402a83b318da05846b2839d00ea078c43b814103d20e5422c845d0faa24f4056805f1a6201540938d0483d3359403a8d3100aa1b5c3368693141a2f5421181db007e34120f1cd651ac20e746b58d31000a353c682807500aa12f40f881ad824200fc093868b08ba088a0c8c0451ac235ac6988055015600f469183af18da05846b280332306199c336869b0d8e1b140d691650eaa0944129843f1ace00e468b855117ea063c6b18237100e0e0c7a2911481fb0ab414c82af1a0103be10d87bc808b27dc02281bb07a203ba022c19105c201141ac8a8b113603f429982fb0d1e170c582891110520afc07f84aa832308d4002853301fb01144fb8401098a0f1425a83591516078c01f868d0cae45cc27040ef808a10041e2838913dd0116107804513ee06ec1ab86370d5238ea022c9f703760d6c02280ef041a1aa43df40ef93ee015407e8a8904a203bc38a869b035a2a92077c9f701fa2a241288059008a03bc20081e900aa13141e284b506b20d6c17d85a709c214cc29a8005104a241c34e865481fb01141ac82fb13ee100426283c50ec61a3432b868b0d2a016402280ef03d212d42d384e10a6614d400286bd0caa484434e80fc808b03bc20089f703d206ec105819115aa28b4549838b04a20112077c2e1041d011607780451649083e4fb81bb07a206464fb81bb06b6083c035819104e510062008a6b162e101455a868f0116)))) (q (q (q (ReplayFast.packedGroup 6 0x42e08590d68123010428888c101321444048811d008200043db8c08823b2e3c810826c8123144401580990e1a13c404885df19a20d04064860d171e010c32585010bfd024602085110056026409f809100e223044ee83df028e1d3465780c11cf10106288802b023a01040b5834102b2055c30286010ab208a40ba8001032a041420e8199012238ec16a85f283330d547d5857f0ff505d60b58341008200ac3028229023a14440c5807906120d5203cc079012105ae08e812b80aa1832020d0d70c5e0474288802b01320d04095816b00820d520b5c4ed0c5e08ac56191f11aa504ae02a90f305c61da208ec0550a2200ac04c811d0c5e1884314812b02b2055c085818b02d6097c00081750c52188431787970a82162a0bad0e323c105ae130857e821700ac0ab81590c521884000819505ee043c0858c0e8257435c08ec50b0602192401582f71996177c114859b0ab21444222811d0a8a1d4a08ec1cf0ea502b604c870d193d010641582ee805704ac02a824500561924180402b82ea04ac02a816b0682144404c802b211636948628091003a00543008559199638ec20d867505de1e32015c1f102ea04ac02a8765000205ac095863f015a0b0402a834100561d7c0cc82bf023a1cec63c8dab17ce06ac2628dcb00e601041b2910c83e305d40958055028206663af82c7048905d6095805513c504ae0b583410a220264386812b171e09b4021864b0c0216642ac8e0719d2133c13d412b8a22026446287b703f60004095416b8a2207940afc099028f14145c7414387ca0c5489b412f8486182204cc1a50132053c7ca815f030e2b7a04cc3af01320d0c065804300aa00f4302860109f6142c82a8cf10a921a0a04cc12f15be027404c8f950c0a18042758c0e825f04bc0d2800100c632f40ab80b5080a0d0c0ca80f9028605ac8e4814682d7035c1d882e11041050e0008063034a32f409780b5080a055c0ca8143028f0664200414383b60ec405581b310f6472430083af1ece2b1c4bd84b11b4d04be8d281610d3e2cac0978001030e1ebc06586070ebd032e02a8776815b01545d4407f9c6a0c6c0568d8e80ef0bd4150403780aa2832019c8d705fd000e238847300ee00cc456803708ee26f400183af0fee01fc49b83ad139a09041098a670a22092c2748afb15c22e3413b86d4800707c403b847308e200cc456803708ee26f41d787f700fe05ac0ba86190c1e0eb44e68281024e090452c847308e200cc03b88ad006e050c0a280030c2a183c0658147168e1c7c30387130bf227420a3c47308e201dc23b89bd0c32183c1d685371399032e0f88037096a07fc5c6407780ee0ec4019803708ee11c41d688a50fe201fc284892880ef00cc0018147046a032c82c83af0e1a12fc2ad87ef089a06142a887ad075605c4199834b00ed05c625f860309f6116425740cb88ee11c40a38033114a215410982350006158430a81710c1e01dc2ad8607089a26fc77380ca828f051c23b8471075e262203bc241006e2cfc02f8a6700ee2d1a109c241006e050c0a48a7c828f11c4490803308e2416428883b31396051c4d590590006158430c86150c1e11c44bf89af0bea1cfc3a286b30e320c1c29d8213201a148a0a3c471113900ce120803703e200cc0018471027e0c2c1d783ad0e1a12fc0b081f306a604cc3f78235201a051c2918af28527440410842418482000c50e836e8483000c1b7855106c240641a9847708e242142ee8759030612fc15586030a2213ec149814f061a12bc2a4859d085a1eb43ee824112510dbe1a98361000646fc226854f16c10d861a9800308ea11c41fe83ff089a113c31381832222266a1a9c47308e2268a185c47708e22622155c3fd0aa21e020f8cb6915da00da0a3d1f31f7a458201bca391492051c0018037142a293c52583e1148a15443a583831479051e0a38037142a000c8c78413147a0e0c527414788ee11cc23a8a4506a61aec36386e1077e123c1c98a40806f000c23b8473028e0f7c51c8037148229241fc8a4507821b8c32f86d10d820e4c245836a828f293c0a38a3d070628e20a3ca49149611d42388a3907de2de435d86e10782291420989c2819711dc23886b5078e26e203bc07508ee11cc37b81468007000c1b781f10616111c51c807714da2d8c8f986d30cbe032c5ab83e30a8d032e1fd80cb01f62d345b483870c4503ee1fd874b08260aac24f84a5092e12b41bc83a5095610ca001c44706160dbc25c800303fe0f7c1f383ed081a2e6c065836116f61d2c209849f095a0dfc07d872e86c30e145108a088007111c185807703e20dbc50a800307da292a001ca4b08ee11cc23a847106a61aec36086530d8e1b8437d83950726151c2348003091a29142f68361055628f2223c30b06de2d6c25c920103fe29221a9d16914350c2e03b81f106de29045a98a73171a11cc238875507da1aec36086e10df6151c2358b85027e0c2c5b9838514021f74316430b888e0fb43aa86bb0dc2151c5c285ed17120aae3a58413093e33bc37a407783e20dbc239847100ee0aac5a983f306a50aae1b781f100ee18c425984bb0c6e18c42598077097613da0a3c47308e2461a03bc47708e611c451c8a4107e63f0c52586bb0d821b1c37d8077072a0e4c2358a2500e2138c0a38231146a0c2c1558a2a8c63293c31c847308e2) (ReplayFast.packedGroup 6 0x23c32c83b10f52041489a8515011a0ec410582110376016412b86a50ce6085c059408f85c20ec4386864d011e129424b8455186d023e2848cab05c2066408289ff011e07241cf408f83320ec438682e10a8200ac3268cab0b2e07e40ae817d02c20eb424e8493186e2d6419483b1042e19342cb81ef16ce281c1a3896308623f4c810868300aa048c070871b0cee023c1728a8312d5066617081990209067e8d4820a83330ec40bcc20b23520842082c50900020b8408282ef076200ac171859b00da112446182171caa12244788a8307f2275c4744177873e0b8a091c84505ca2572080cac512a9023e080819f00ba023a056c50b09f6048a03dc07b005628dc88b407b89e208b42ef9117002a00f40bb80ad028201ec136802b09ae21a203dc17700f600f4303826d048905de88b807b007a2cea03dd117002a00f400684f102f2019c03d8313045a18140bb85df02ea0b3c83b8c0e82f301ec3028177007a13c488b822d0bbe00542a082cf02e901ee278911700f608b42ef832302f205dc01e9117003a125c8d9817482f300f488b801d09e208b42ef807b064600540bb81b304ce05d20bbcbdf222e00f4278807b045a177c015826d05ee0c040d3859b0c9211ec60741758f9e445a0b7c03d20a905ae25e8075035902e603781a5017105960888d0f056e389a042c0ab037e02120afd21f0aa22bd20aac6510cce458208ec42f074e0a62088c2b305a5042e03a812122c2122c8d340f78aea15bc3ce8cca81a321a419688dc813b154c04e857505f60c0406882c901d306d42aa80b5016e20f42b640d19f1a06a204ec09d02f2181c30185fd007a0c9442e83cb0187033c074409d8c0e0ec42a980c30c0617f401e809d0b260b2c0f780d1064a217401e851101d3010c24d40d1807a06142b68b2b18020002061c31701361fd204ec1b50f5a02740b740c1981a049c5f340ad8986075204cc91d12421c444924073849e09ac3ce403185de08ca015c02b0c0e17f430180730a22026438681611f2e02b417b83011996314c2bb867f15ca4634018901b10ba454a056c02b0c0e05840398001097e17f4301851101321c3408283ff0bde277427680ad0d4201b488b870b118902b6015860700e61444177806d128e2312048c18f041501ce01586071f2a0244060862f1f560264015860702c23e540608091015a1444039408984160844025868880e7153431784bf0bfa180c03980890b06463410587290d1102260ed83df0a0a15dc305808880e71c342dd8072818300ac3038091214e17f4301851103de010c060856f0ae6283c038c43d00e10306288802b0bfa180c0f78043087e181c0b08091214e21747cb84bf01321c3425784cb041608348a982fb0b8645bc2bb8a6100e10246015860702c212fc2fe86030a2202643868090815b00ac25f86070bfa180c28880990e1a0584385809189e202442a9871d0c4a04b426585a30f9e147a048c4f10056181c2fe86030a2202643868cd1082208c404881ef0f562772048c4f1097e18bc2a682510c49000e001871681132e5c42d40719d6e25e4745402b8a2200aa018d0a713ba445a015c505005600c404c8071175e091203cc6330fbd00ae04c8071006200ac38680790112422c048860502ae0564300820b0422133423e84c3007602b421f850b223e0d6a048c071013214145d780310c1902260388031005602645aa90a680f302648f0407180e202643c340718a0a01c41a085110056026438686050c02381c0e1850b09f617ac62e4071806200ac04c83b302c2438c0e18292806301e41a080310c0a1804044862f07961d7c03c850506820d0c038802b013210549018bae8113141403c8601013218141a187230ab200c4038870d0766142c0f987ad210a02243af87e5087a08541824089a0b61c84203407980620582039cc9f05f501c628280990056144403882f50e1a2ebc021864909f6142c65285db0ab207bc24f81c50a8a030c06840718a16141432480710b7a10fc015809905ea00c438683b302c207cc80683410ab241dc3d6875f0d6e0a3c1e9843480e30264210404180924402018c099066200ac386813f0a0a142c02083df00e6435c1c88079074200c432480f7088a08a40e581c5082200945d7897b00e21434060877a806300ac03c820700e60104198803101321c347c682fb246610440e3808182ca009203cc0730722435c020850b09f6141404c8331006200ac1348baf00f20bec1068fc5212608bc20f897b02ed01e61c890d7088a083484984d280e70104074850b09f60264018802b068205640ab86050c02065403983d500a60832039c70d220201ca020c50b09f60264018802b0e1a01041a0815902ae18143008405084606548c68073841a0b3426190f305f6044425789c7079e044a020c50b0a0a026419880310056435c8f083ab212608344978609087a0bec124875102ed00c67ca86010c0a142c27d80990e1a47841d4855919e2271c17d402b8a2200ac018815f0002010404c8f9506820bdc08e87b7058e1cec5f38c0d010205540934031808214444608099028e14440158091068201e4020813f1d0639046e18e87195e01cc01880890cda1b143aa8e7881233e54015c5110132051c04880410056144404c82f70602166c08585590602000430485d90bbe212c08ec7b7180d)) (q (ReplayFast.packedGroup 6 0x2e5c460891910ee19c448882530b3605cc04684251212035c2978b9f038212840ad883102a1037632081a1013e046c17088c105ca24443e880dd12b61bfc7ed8901121204cc1d7891882672cc416c81bb0405046e06e87d10342256c381867d0296249439888770c8217b4099891f08ae05fc08d8a8504f2412c48e8911075e0bd416e81e9035105fe06b8196826704cc36e9059068d052e320809f0ace0bc40f180ab01bb248c1d887d08157083c8a7409f80aa027c3e8865500fa02ac2c7845705e2052c02a85fb10ee18f42f69157090e246c06b891d123e05845fe83468157015403e86550bf621dc04f82f10c7a0ca42d887d0813f0ec402a892300fa0bc42b3805503c6248203ec76100c2037402a85ed0caa068432080ab013e0ec403e89231212256c38186eb03460b8417289110b36231c0d2831d174e038c23083f5076a0ebc48c817f05b224720d2c0550762248c06581a112b61c0c33e81a500b2025a0d2c061012e01a40d2907917b6420c2aa41a381ba1954055809f0c82032c0d180dd0bda06fc19c81310caa068402a80ab013e0ec4491895b0dfe1b6438186eb0cfa01f418e8ba701c6118421b83f7023603e41c280450b9906fe32a81a100aa02ac04f83b11246256c3808713037e0c745d38ecf1ffa245c82c891e837f037432a80ab013e190406581a380c201540df80968157190403080cb008601542f680ab2186244417a859b21a62ebc326844918a6082c24481c9142d037602a887701ba0cec03085ed0caa0d3c398805f05c20b940038a371222166c03c812b8076084204cc12b01be018404c91810d7a0bd40ff80ff0caa0b8402a89230c8e41f2095c0df013f01543e8409981be1954170805503f60264082802b10ee1af406e91570fa102662d385ed0c9e037c170809901be018402182fb0ea207045f285a5013e09940f784f5025502662d3865500aa159c3e881a3013105b62318483205e1c0c0b689110d5a44fa06fc04302dd01f603e86bd008608143e081bb076201544919209124901f602a882900fa018402187c1038a415443d80df04261704009421381be084403040df840a0ec432a805901fe44ac8fe407d813602e4127807d0086026c02a821315be21dc06f87c1075e2fd45894213840a03fc1d8805500b20b949098922840b010c030835103ff015448841fb8c86248a0fccbdd1aee0e246c841d5893e125c0ea83e883e7017c61d82b3053a375a0f8c54f089505560518fcb0c2501ee21d8fa680e33e643038603175e01ec0aa856f0ae615447fd91bf00e105567cc860300f62ebc28584fb0e1a1eb4257818f025a14e417d81410b06082c1ef8f9b02a9073e204818e822317f408841bf80b241ec55580f901ba15544058876825f15dc09741ab908e0b944af41a9824206ac0d68e8100aa076c7818def199a3c3c0d48f168357018474041219d0237bc11a88df1e06204c6668f0f1e2e16dc25e812107de06aa0d6c20b071e000461741ab87da052401f8f1b05563bda0d4c16b069a0a1a057c1a9101202bc65f82a918f906a63968bea834f055c0ac81948333173c2f4841a832f342c0b041918ab6180c204817082f70ad430b415586aa216a033c52500ce05520aec82d00bd019e1d8870d00ce13e45ac406780ce19341d8870d0a06155c27c811280cf1424033414780c23052033c52507621c34102864d075a12745ac84930226130424f81470b4e14cc0f3834f0fae007c000828d0de60eec033851b23a20944569802717fa11fc745805502ba1de4700415d83ea12dc11b414789f20ec4386864d16b2140c089815d142e051c7da8e47038a0bda0aec52502ab13e41d8870d040a193428184890225051e0c2881c828b00bc0a2815482570c64118403f9aba35441c4803f17a5044630181ee807f00040ed803e81cb1d7416b403f9aaa340c01f80551a5d00fe63580751ab6354425e803f024e0484345868d07be0f84411819708ba1b1c32b8d57097e181c8b28399158234842468d5d0b4e092c8fa837080c3015407283b1124601544908055118a1af40d0864712b61c0c33e8147022203941d88d59049e01f435e83d90f9a096c000805500c22b7c851887682230154462812b0d7a0444218866f1239051e02a88c082570c0402a806d11890446072800107b20ebc41940e5828e0574095831d171e0444326826d0196010c0bd859b01ca314c50b81df039e028c0d78725219e173a0bdc15d171e0444021802302560c7413680cb02f6127417b8b5882f7193437284f1142e044a0aec11102560c7413684310146000402a815d05d20bdc104415d822204ac18e826d0862028c02a87b700022e3c326804302ba170c0ef88c50d4e140c0a085d7090905760888043171e1934394826d02560c7421880a3048610240bd412b8222015449388c50fa2248432081a308c24114381867d025624445028828825701543e881a300862e3c32687290ba211842b58258822301544628055044a1d8426f8105105216cc490410580aa249a070c0e102221ed2070cbeb14162f32059d0f10392109a047c5090056023c05980e105c22e5c1a3812a81c3038408285430a820ec438682e10416072427c85030a4d048e178898c81c3023c4be40b385c2023c4be80b3020a00ac10581990a2e187c8c8819113fe0b6a059c52505c2) (ReplayFast.packedGroup 6 0x44428b408d8a120184046925f055d02361d685030a1201842a18541000a05040a381a303de141404680010e1a056c0c98e3b063232520adc15b1c7620640518c8306f5068e2de87a2828f14240008146800b0ec4002817e8333156c1cd41938002056a0bfc17f000200f4030814102b623120bfc00100c2089a010c5fd004100660bd801902fe081c623417f80321aa4011817b05ea064c623817f09f63e9c02180cb0a7d05fe37a8f7f0a2605fc22d8fb10672007a0bfc34f19420d1c52f83bb019220ba00cc6a902f60bd4011817f0326102c00c849d094a13bc27d819906fa0ebc1d383dd182a0eec8808ca10c350666026820c8033008c28990770a7e128c00c842908f1064e0d984f1007a0dc43e781bd045d05fe0d884d11ff20bfc278849082f705ec0bf86a90046064c0a084d1217636c45f7419382fe1aa403081b682ff05ec0c9868109fe143c0bf8fa6832705ec03084ff0a1e0004623817f82e605020bdc17b02fe018427f850f03260ebc1398f9902e6438a0c9c3b3000204cc623417f800230520bdc0010d52051a0bbc071074a06420b9d0bb1f3e43342e38fc082db37941c18dda8237046c1c283891dc1056e03e8275002208fc66f41578ad617541978a7a82a716542af400b801600540e6894c82a3001435e82e100b2015401589210c8a1fa45554137907a0ac429a40d3832a034c09b414b87622c540a94133876223b401e81af06da23ac323881522721bfc36c83af24a904be0d38006825b25f40d4412ba392269a075c4bf025a144a01cc2a700720ad4075408d919e2324046880c824308241ab8bf0822b05dc17740218c920082085c3370fd9040e30181ce81ff002c1af40f590f608e2078c1b104cd022e126849a80fb01543b240778a1609ba024c14f0d0d011e000819f00771c3401d80010fa6022c8808015002e012402680471442223c00383df00560cd435480f11f6a13e428191170f920434385843b01b215042d3828d0b8a0bf403b8339075a1474413807d121d03c605c802b0dea076c1d990e3222e1c2c2e484810c52449c14a83391f1103ae14f82b71a0100e601c87c3053a0a9a06fca690281035e003802706c503461a3802b0689031e278878b045902e601a8061175e031c0e080b8818f010c0068a990192151205cc4fb0a1600ac5d78061008600340a780b9077a15140e284910af60bec76440b989f6142c02a802b033621dc5d780610086003406b814f01ea19a48ca80c70a8a405c0dd81c50fda12447f2918102da195204dc3891ce5009e354803b001a004428480270076003411a81ed04ea026c1d9839d017204fc0858e9518220e2475740b98076003411a821103da418c60a82c30a2200342d083df07fe0ad42e4409b8ba600f4042866b0cba0042022c40916c100963b4817b10c6374a008cdc717ce0e246e8400f83de1c940cc873c801b009406f850f007604ac00881fd05de003c06f800b008a003410482ef05ba2bc41d380ab21e242ec5f7816f0e92092c06885af0f8d0116177806b0a86150410482dd219a0dd4213401181be003c2cd80450892471c2838010808b00ec0fe812b01be00340378045007a092c1d98273025e438c10e91331f32091c3eb4045801a04ac02283b3201a09ca022c03b001e166c095876f073e011492085cb143a0f5c6234045801e00ec3b7839f025629a47dc878e801f003c012c6a901bd003e095800e804315d4350400f85ee00ec007806b1f3e0b8c01d820880230ffc244400f81be001401d800b001e075c7cf86c9188e124c24f84cf099604441ff8584801f003c13980df000a00ec0f58011035e47b41044011801e09cc01d80df000a07ac006821d049603442968fb90fad003e005800f013600f40ee8262801f0bdc171800b03a200ec0f5800d035201bc1ef80df019e00ec595805507f603c44088511022e3aa2006c0df00760044006800b004a00ac00780eb0ede2cac05c8367008a001410882e3043607440d6820906f601442098102801f03fc0158011001a002c01280df00760084067876f16560d9c022833f000a0b743c78011001e002c56e883b03aa2d82010c0df000a135406f803b001e008408a81fd04122fc4156829b0f8e1b7c02e833f1076307c08dc3811849045601d878e80430044006800b004a086c01581090ad6135413980df0076003c06b82dd035e028c297821d0cb620ec114884b0aba0b7c21c82850c760e2472a8115004103ae0158011001a002c01280df007603fc17b82e304e6048410481af01d63e7c10e90e30a5a27ec2c081f116c103ae07f827300760044006800b004a0bdc171821b0056037c09082090146104c0ab815901d6438c0c9810396ce10e2075c2f71f3e03aa07fc0df0076001410840eb85c6082206fc10300c200ec108820d01d6037c009808b07fa30a462340eb8076018410682110086004407582fb00b607245d785e7006903ae030803b04220bd410681bb05c2015408180eb10ee035c35e811b05f208640ff8589044603fc162411b80760184108820d020603ac21890cd0236141404cc099175d046e0f3834f0dbd040e081806e820b1af42d3805500fa249a081c02b006b041404f86bc805f221401a8c81005e341a06ed101041902ae21d8120811b190404f85ed01ba0174861914f0156040c0ce870505c2))) (q (q (ReplayFast.packedGroup 6 0x194031800523922d9c51183af06fa00f404d8085016a02dc0af8137013100561d7809d000200148e4803d00c6019405a80b70ae2013c04e8091000212fc01e857101ea0f7c05a80b70762020c00291c90136117c1d78055010a22042b0806300ca076c6538403086216fc2dc805d04e20264024813706521744017801504fa2bac0dc81270d22019c6644015940e0054877871a81330d2452383c901323bd204ec083097e000400291c9007a018c03280b5016e16041109191221e15441d7809b06fa117c39c843b0aca1f22048c08301222d840008005239200f40318065016a02dc1d7809d009f0fe41ed86af009e2c0a04ec0b5016e00041d88083097e00f400291c90136117c0488b6107be0214440806300ca076c2018ca70b7e16e4138823502d2063404cc117140d024600080052392020c0318065016a02dc24f85510a9e15c4228842b075e2f441ac837d1d4d02160008005239200f4032859b103e06242a980e8810702d405b802b08be00f4303808b000200148e480bf010615d42b7803d01ea00042fe80050c920222041c0830ae6000400280908107000405a80b70056117c85a8005097e00f430386032392058c061814680cf19ac01e808480bb0ebc000806306fa013e268800507a100ee013916c805325241888980802b2014172888c802702f40a2400fa1960eca002c0130052140c00786a900560ec438680050a8615041d6803b00ba00541038bf5059e336c0e482fb020a303a00ac05d009e004c01d83ad0a82150c28184f907621c3400a80bb0b3e326c1bd8818802b003c00983b1075a00ec28186a9000a1f3c0548543005201740988303009e00ac27c8541002a1c3429981db05f6271c0f7810710320c3c2f1837b00ce30ac1ef80351c9632dc7568e9904aa3732033c4c105f6169c8bb8431065614ac0ac80e7063a2c744398f47096a0dac86084e080bb013c35480d0809f004c01d802900561aa41d683b1002a140c0028161220208345fa88a702620bcc0e4831e802b004c014850309f2003c354802b07621c340029117045a0eb400a85430a823f143e78bf5059e08ec66d8f9702c2013c0e489dd0c56303c02a86bd013e243a027c6bf0f9d003e02780130a4a1aa4014802b07621c3400285030076003c033805d040e07145fa82fd01a2229a02ec525076209a406e8494801f004c2a1850309f21494014802b07621c34002923305f60174103859f001d01761dd9232809f0eb4009403b802a004c2848005007608340e19117039632ac0e3805700a6013c00b81db0a86150422a82a1081e1e5c5f88129024e2c2c097850c80770014009804d040e0ec4386801709f2140c284805d0106043406c803b05f645dc32680990a82041a04cc0d1051e1482041c0130a0613e41d8870d05f619344e3811308aa04f202ec013000a081c28484f90052140c02683b10e1a00ac17a859f228604f4144838d01a20ce421d801e8053004c28480130a0a017401480130762079c1a785410a86020c1dd851b1005020e00985410762150c22a910f0b860eec28d82a111ed01760098005041a079c1a78cd68053004c2a08543000a0bd428b82e10052015443b88290caa1cc4493402980260ec40f3834f133a43740f24021a0b241741a24019830219e2009c0050052004c1d9820721c61aa40108baf00ba0eec00c803b0b7a171463381e51cce152c0f0858b11650176002802900260ecc10390e30d522ebc010805d087600ec279843d080e45d45598c6680bb001401480130766081c87186a9073a05d45d781db1d3232dc7568eb71b9a08540b5402980261aa404c802880b7179409d844e8053004c35483b300420e7400280291836305c6088bbf013a01d435d86c7072a1104609820d17ce0354718402984ea00a436380130d52016c8a583b3073a01746078c1505860e2475780751e2a0e5c1ca8e4d09c611040aa84131d65017600986a900b6452c1d9839d1d2a3a6c03a8f15072e0e546078c151c8a138c220815508263a5a014c0130d52016c8a583b30042199c35d80c701963a7c60783a7182a474c0148e890576371a014ce9500ea3a6c014834f01a2069c09f90591a76020c02e88570fd621ca065c3891d821d5475e40c799760e24659405b80261aa41d9805b1f32227a04ecc1b182e1d54606405b800a083400983b3074a1aa4010850b0e1a43342688077088a016c00986a907660e9438690cd00ee142c0108099005624bc6568753018e0c8443b810b0a390086009870d02ee1782009c0050042004c01e80b5016e019435480eb078a02740da80cd0b0e17c40c1813901d204d41a286f50c120544045409d8a421c1c068883d01961d7a010c6a901d600f4002855b02b6181c04e83210f12008403280b7016a0f1404587e900bd00860ad86a90c0e053c27d8187033200842e19077188d061e01e815b013a1aa42ad8607064203ac0028789029e13ec30184bf05f61e1467890770dbd056e35485e081d700f4002802b0d5212a404d85e10025026e0318065030e02d419e8bdb080a17c2046c865052e2c4c1f983f124ca0a5c2378b12800b1aa4000808d000a01841d9815b023e064c80684f10e1a14bc07582c700222db46038b7f0552026a0c9c06102b642ec157415b811a0014354814111da0ecc87188c50f8e23ac55488d0828f) (ReplayFast.packedGroup 6 0x36bc00f80a905c601b44f2803e807300e4070c28f0522005c8de405380920382017c00d034e0564029846c805b00bc0168389093201da03cc02d040200ba00ec0270f4e007403c4015802a1b2a024c015009100a600a8028801f00540074047802a011a05cc01501710196032819080e3005403840f9802a3172056c065015903de00a817881eb019407b40eb802a1202020c015008103a600a819a81bf01940b840dd802a354a06cc065155d035e00a874681ab005408440d380ca3d4a068c0651949033e00a8216819b00541dd40cb802a074a063c0150549030e0328a5c817f019418640bd80ca13f205dc01517e502de0328cf0816b019462a40b180ca327a055c015175d02a600a84d4813f0194571409d80ca285a04dc065138d026600a9180812f00548ca4095802a09ca049c0150db5024600a8e24811f00542c6408d802a148a043c0650cc1021600a8634810701943d6408180ca1e7a03fc0650f2101f600a83b280ef00543e3406b802a1f82034c4af00cb005438640638b86082a02fd0f1073e10ea01dc3df248e050a01bc015220100b661a8bed078600dc017802d0d221b0c09386df0fae30f45e08755174a0fbc620805f07d630e201bc02f17da07d4605402d896e00b41b98bc0806b046c76d8ed5070e307a017c02f000a3bea017c035005e017a01ac03505c207dc7018f29097a30fc670837706e61a443358f3300ea00dc747403585c2000400a819e805f0acc701401f8a1200d40178fa700aa0014143850519da023c2be88770ef2052482c834b003d00d601d85090762011c0178005006a017673d835d0566262a01ac505006900ee2848005042200ea022c369008717dc1c492648077018401d403d8bfa130a01dcc0f005f00bc00083ad000a2fd4035402fa4be00ba00dc1f301fa00fc15c82a31ba9004e6f28dd90026144401d80051b8201540308043003605b41058191219a01dc7644013808a08d400987c3096600146ec8de31bba31ec1f6807514ee137435d8dd70d8e092c6d680930079011602e8015008901760098005007101160028dc102f20182009cc7b1bba376400a84bf000a370402a838902da2fa41c58de1008e082c20c8ea51a02378c6ef9015002500f66e0838902da2fa43b8838a807700142848dc100c2082c1d68bf502da376200ac0690076001400a876f00c6011417782e30612045402e876b00ca035c01e8b13029605bc91f81df1f4100f601e8a68808b018c01e8005002a082406f804480cb019401d4069802a0014108817e80bb30541238c0e808b001400a8080807701f421a91b7000a01a401e8015076200ec022876d22961dbc595824308a601fc54d834700ba02c408e407f802a2cac36e807f00de079c0ae4045800a00541d88649105615bc25f85fd022201cc2c587da807714440348005010600ec30e80450485020e03e8069007a001400a83b1168a2d9c92383af0a621dbc0d780868077018c03e8069089605bc21a8005002a01b404190f1217646c401d808d11c9020e002801505c60206099820880c70014031407d800a0054108807c80ff1b741ac823c80fb01a41d8817a80d3001421e81a905de001421e81a9007a25f48688069000a10f40d4801507622d3c2da881b0cb201f403f81a1153e214a03fc519244626d42b58c5080fb01a421e802b00de01fa034c005087a06a401e80150762160425f86070bfa180c85a814f12fa058c17790d10b16311a032c015012d018e00a821080bb065c1a7404f83060b4438340038b5216ac2d68002809321b43e3402f800a082a00ac005007a00040318065016a02dc8e480150856020422f401580024724031806517b6012400a85cb005e10c405a803d048600048e480b7009e1f644158391026e16542cb812b01a1013e0008015048647240278349057900be02480150b961f8c3248435000247240318065016a02dc5e8805d00fa039c017806880fb105c2ae80d280d30c74433402f819e0ec4000806500c6472405b8bd1132a012400a85cb0fc6192402c8349107a01a42aa80f9035600ba034c00123920054121803d107a0c9c2aa82d107a1017600a80388093012400283af076201744d8884f13562d3c83480ab00d2259202ec049000a0ebc01e800100ba434403480ab10361964323851900fa068409182d905e2267a03ec851108a0e8c424406985ba00040318a1f0cb6043c09280e880bb012405b897d00ba2134428883f09b216440b39047108643e4376405d800a01244be80ab0002472401e80650aca25f400080052392018c03280b5016e01642aa846700d200fc5dc86470d3a259a024c3b10092015449183af00fa2d0402e407d80aa246202ec3b10092195402a89230e4e1af2027c03d000202d405b883d056217c2024c3b1007a001402483af009e248c42082dd094d013e1d8803d000a01241d780150002018c03280b7009e017426c807c80bb26b402e80678342214202ec001007a0ebc00283b1009225f486883cd0771013e8e48fe51242434416e8647121214640278835125644e40d0809505b21bfc4998fdb076e43c2027cf0b0a7a36245e886ec80930d544078e84805f211c9088992802b027404184bf000200148e4803d00c601941d780150b0a491c2a7802f0b7e10d42b281d8805f027425f8083002a16142ca854f0002)) (q (ReplayFast.packedGroup 6 0x4003801f0006452c1d38050800300240038003003e0004007864f000a082c00f8ff90046131c005400f800e000c00480050002082c332800f008e22bc00f8ca8801f001410880018012001c001801f000a01f400080dd201a028c29784c7023e169432d800f0cca016c32785ce8023018476882c2801f001c0114001800e001434080070006007c00490bb2296001400091d300c2017c7cd90628013003c0028008801f00d4003801f015500266078fa7008e0172001c00500060844003801f001e00240158013002201f2009c05900aa248c1b680990caa03a471f4011800e007c7cc80aa801f0014001820b001e18340028003003e01f40088f9909f6142c004802b000e18043028089016e0a0c105804f010e01ea008c4fb0a160014001820b219a02fc003802b001e007c03e80110ab200143064011800a082c268806900ae433400f856300a6196c1448344801f142c003801f000a181c0c781030aa601f429780710f3200ca004c003000a1924105850b09f602b401e80d28007001c00f800500fa000c068882b003e15bc2fe80df00e1000e00f800700c213ec285807d005600140018141023e02c415783a502e613442ac8001198201a414487891339000e00f800700fa23b44778061073a001400f8887055e3a1457f8e9d1d7a3abc65d83a500ea019476087550d761b1c1cb84e509ce000a003c01f000e0044288864f00fa00240028013001e403429787430886092c28b80ee8027007c28784ff00fa00240038019000a004c317808320ee082c00b8cc1118e0a2c07886110875005e0028009003e0044009820b09fe41dc0a6804b181d004e00f80070a22193c28780090032145c0098005016610ea009c01f002200240ed80070026005c17588410202019c62c4017846a00143d240138022144400481db000e08d400280130ad2159c3dc885a80270044003800512fa3a1a008c009000e006400f80050a1e14443278011010a036c04680c70876033c05982e70125004600f80070a22193c03e8009000a4034865852f0e86092c22180f70035002e002820b007245f2004c009002e000400f807d0a22403406a824b005a08740054009800e007c0028030800f007c004800700320004287801309fe026c03e8511046a0014017824b201a00ec0088025048a009c01490b68023007c2df8c0f0022162c159801d07fe1f1201dc00520c500be0038235005218347e880111576418a014c00707be01240604013800a07b2004c0190a22007c004807d0052018c0028211005e011c0ed82350076216c738812719fe0a74009402f8b7e143c2a9809f0106072406682a08053007c004807d000a00a401380250c1a032412580ed01861dcc3738159223e01fc0ca4029800a0912006c005008e0912004c4ff000a082c2888019003e00243148b450996158420c809f013a154c01a808d018e0244767872b00522dac06b4009800a082c00c8009048e00d40048019000a082c123801f00fa007c075818502fa0294050808101ae007c0468511018e11940478043033900262888019003e00240068035011a031c0758461008a011c24a8931005e15846cf844a805f00140b28822801b001410585110032007c33290cd09a2015c20c8e57013e1cdc006808f011a031c7c2815700510036002820b17ea24048658211019a0a3a004c019000a082c00f8091038a002404f802f0896003401ac01f01f10036002866517ea06bc0a990cb0496003200cc03f003e05ec0028211000a082c01f92370b96007c00c859b1202072401a809f01d6154c0c58bc88033007c002820b009600dc066803f246e02f47ff85cb12c2006c12582ff01d6061424a8018807f001401f812c80a714bc0a6403f8a1e00fc0368005007e06a400f890101963e9a01fc00505ba00fc1058901039230a475c84ff01c900fe000800509fe30540b990e3002d00e6002820b0166433201ac005041607246148551013d00be2a78242803b153c26d400d857a14b400680ff0c65005e00f8094800f007c003809480172d0c19788dd04fe01aa003c005005e001c00b85710af201cc2258001003e0184054803505c6166c005801d13ea0acc0fc4035805e001c00b85710af201cc22581a8802f005c003801f0152086c0718035007e003485b806f231a03cc01580c516ce29347cf8bc4806b007c10d80a9005e001c17682e301ea0354475807700c2055c08c88dd1b5e21a200bc02f000e014c03685b90b7e112c42f852904ba02d404e80170b7200045b085530312082401a800d053a00e200bc02f000e01b42dc85bf10be112c294809d00a600042648017231a2584090406d8002311a029c01f01b900be00f80dd003e00bc03e403980022c4a017c061201a08740038039043e029c7ff801f00a601e400f821b01aa02a430e85d1000215843ff80e3005e00b40368816805f0ca453d802f1caa00fa03cc24701f1014e030900d043a00e4000801f01760d2401640399ffe18a43138007003e00ac3a785750aee24bc7dc80a91152077c4e0803e800f2d14030800704ca09a410e818b073e0b8c03c90f30071001e0038061168a166c005801d007300040368052800f00e4171806104862d14006800701c201e6000806d015e01da016c0790059001e6d7821d000e1cd406c80c9064d00e612180610072) (ReplayFast.packedGroup 3 0xe007c00180050012000400580610416003400785cb0cca091c0738096801f2fd400f84bf06e24034055400d800a018410590cd003e084402380410b96485c15580b880170024006804d006e0004003801f0006002c25f91b50ab6112c56c800d001231d40f7863b00fa0dc4806800502f6022c0ed820b0376008410a8923031a00543848908801b001c0018001003e002c25f91b50ab6112c60a400b800a09140058009003e01f41d380070006452c00280010b96474c12180fb089a08440f6860d034e0042005c005000200342e540018012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29727 : (runProg 6 (evenMask 217) (s29727,get4 s29727 0) p29727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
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
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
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
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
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
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h36 h44 h76 h82 h88 h90 h96 h100 h102 h104 h112 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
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
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u104 (R u102 Z1953 102) 104) 118)
  have u98 := (R u118 (R u104 (R u102 Z1962 102) 104) 118)
  have u110 := (R u118 (R u104 (R u102 Z1964 102) 104) 118)
  have u70 := (R u118 (R u104 (R u102 Z1966 102) 104) 118)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29727 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4904 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z989,(R Z5999 u101 101),Z989,Z989⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z6783 u98 98),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u118 Z3212 118),(R (R Z7244 u82 82) u110 110),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z264,Z5085,Z264,Z264⟩,⟨(R Z1203 u32 32),(R Z6158 u116 116),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R (R Z6907 u70 70) u82 82) u98 98),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3452,(R (R Z7507 u44 44) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z519 15),Z5310,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z6390 u88 88) u116 116),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u118 Z2790 118),(R Z7040 u82 82),(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3759,(R Z7646 u98 98),Z3759,Z3759⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5660 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,(R Z6592 u116 116),Z1817,Z1817⟩,⟨(R Z3014 u90 90),(R Z7141 u110 110),(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨Z4290,(R (R Z7850 u110 110) u116 116),Z4290,Z4290⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4934 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,(R Z6040 u70 70),Z1053,Z1053⟩,⟨Z2230,Z6809,Z2230,Z2230⟩,⟨(R u127 Z3250 127),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5146 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1293 26),(R Z6198 u82 82),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u113 Z2532 113),(R Z6937 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3525,(R (R Z7531 u88 88) u101 101),Z3525,Z3525⟩⟩,⟨⟨Z618,(R (R (R Z5369 u32 32) u96 96) u112 112),Z618,Z618⟩,⟨Z1495,(R Z6455 u98 98),Z1495,Z1495⟩,⟨(R u127 Z2837 127),Z7070,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3828,(R Z7688 u98 98),Z3828,Z3828⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5742 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2001 u40 40),Z6671,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3061 127),(R (R Z7178 u82 82) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4541 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4988 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1084,(R (R Z6071 u70 70) u101 101),Z1084,Z1084⟩,⟨Z2300,Z6838,Z2300,Z2300⟩,⟨(R u63 Z3267 63),(R Z7399 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z424 1),Z5193,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1341,Z6250,Z1341,Z1341⟩,⟨Z2594,(R Z6960 u70 70),Z2594,Z2594⟩,⟨Z3637,(R (R Z7565 u88 88) u116 116),Z3637,Z3637⟩⟩,⟨⟨Z686,(R Z5414 u112 112),Z686,Z686⟩,⟨Z1536,(R Z6504 u101 101),Z1536,Z1536⟩,⟨(R u118 (R u104 Z2888 104) 118),Z7095,(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩,⟨Z3874,(R Z7731 u116 116),Z3874,Z3874⟩⟩,⟨⟨Z948,Z5838,Z948,Z948⟩,⟨Z2105,(R Z6720 u70 70),Z2105,Z2105⟩,⟨Z3110,(R (R Z7202 u82 82) u88 88),Z3110,Z3110⟩,Z4768⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z5053 u76 76) u112 112),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1174,(R Z6116 u88 88),Z1174,Z1174⟩,⟨Z2360,(R (R Z6878 u110 110) u116 116),Z2360,Z2360⟩,⟨Z3325,(R Z7458 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u26 Z473 26),Z5256,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1394,(R Z6335 u110 110),Z1394,Z1394⟩,⟨Z2669,(R (R Z6989 u70 70) u116 116),Z2669,Z2669⟩,⟨Z3697,(R Z7602 u116 116),Z3697,Z3697⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z5602 u32 32) u96 96),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6554 u98 98) u110 110),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2965,(R Z7118 u98 98),Z2965,Z2965⟩,⟨(R (R (R Z4080 u32 32) u76 76) u96 96),(R (R Z7772 u101 101) u110 110),(R (R (R Z4080 u32 32) u76 76) u96 96),(R (R (R Z4080 u32 32) u76 76) u96 96)⟩⟩,⟨⟨Z973,(R Z5942 u116 116),Z973,Z973⟩,⟨Z2141,(R Z6745 u116 116),Z2141,Z2141⟩,⟨(R u127 Z3162 127),(R (R Z7222 u44 44) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4838 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4917 u76 76) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z6015 u110 110),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R Z2188 u98 98) u110 110),(R Z6794 u88 88),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R Z3226 u110 110),(R (R Z7251 u82 82) u98 98),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z272 u38 38),Z5094,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1274,(R Z6174 u82 82),Z1274,Z1274⟩,⟨(R u49 Z2509 49),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3467,(R (R Z7512 u88 88) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5316 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1473,Z6404,Z1473,Z1473⟩,⟨(R u118 (R u102 Z2795 102) 118),(R Z7044 u82 82),(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩,⟨Z3763,(R Z7651 u98 98),Z3763,Z3763⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5728 u32 32) u96 96) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1834 36),(R (R Z6611 u44 44) u101 101),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z3018,(R Z7158 u44 44),Z3018,Z3018⟩,Z4310⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4941 u32 32) u76 76) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1064,(R (R Z6048 u70 70) u88 88),Z1064,Z1064⟩,⟨Z2237,Z6818,Z2237,Z2237⟩,⟨(R u127 Z3254 127),(R (R Z7291 u82 82) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z349,(R Z5174 u112 112),Z349,Z349⟩,⟨(R u26 Z1297 26),(R (R Z6204 u82 82) u101 101),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2536 113),(R (R Z6943 u70 70) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3546,(R (R Z7536 u88 88) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z622 15),(R Z5393 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,(R Z6463 u101 101),Z1500,Z1500⟩,⟨(R u127 Z2847 127),(R Z7079 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3832,(R (R Z7694 u98 98) u116 116),Z3832,Z3832⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5746 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2013 104),(R Z6686 u44 44),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3075,(R Z7187 u82 82),Z3075,Z3075⟩,(R (R Z4546 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1093,(R (R Z6083 u44 44) u70 70),Z1093,Z1093⟩,⟨Z2319,(R (R Z6844 u98 98) u110 110),Z2319,Z2319⟩,⟨(R u127 Z3291 127),(R (R Z7403 u88 88) u101 101),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5204 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R Z6280 u110 110),Z1370,Z1370⟩,⟨(R u113 Z2632 113),(R (R Z6972 u70 70) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3654,Z7577,Z3654,Z3654⟩⟩,⟨⟨Z691,(R (R Z5443 u32 32) u96 96),Z691,Z691⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6524 u116 116),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2926 49),(R Z7102 u44 44),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3879,(R Z7740 u98 98),Z3879,Z3879⟩⟩,⟨⟨Z952,Z5846,Z952,Z952⟩,⟨Z2112,(R (R Z6727 u70 70) u110 110),Z2112,Z2112⟩,⟨(R Z3119 u116 116),(R (R Z7206 u82 82) u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4780 u112 112)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5062 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1180 u88 88),Z6128,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2369 u38 38),(R (R Z6887 u70 70) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3375,(R Z7489 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z492,(R (R Z5263 u32 32) u96 96),Z492,Z492⟩,⟨Z1402,(R Z6355 u88 88),Z1402,Z1402⟩,⟨(R u49 Z2719 49),(R (R (R Z6998 u70 70) u98 98) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3708,(R (R Z7624 u44 44) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5607 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6559 u98 98) u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u26 Z2981 26),(R Z7123 u44 44),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨(R (R Z4210 u32 32) u96 96),(R Z7790 u44 44),(R (R Z4210 u32 32) u96 96),(R (R Z4210 u32 32) u96 96)⟩⟩,⟨⟨Z977,(R Z5964 u82 82),Z977,Z977⟩,⟨Z2145,(R Z6751 u82 82),Z2145,Z2145⟩,⟨(R u127 Z3166 127),(R Z7227 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R (R Z4855 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4924 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z6027,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R Z2214 u44 44),(R (R Z6798 u88 88) u101 101),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3237 63),(R (R Z7256 u82 82) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z315 15),Z5125,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1283 u90 90),(R Z6184 u82 82),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2524 49),(R (R Z6918 u70 70) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,(R Z7521 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5341 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1481,(R Z6420 u101 101),Z1481,Z1481⟩,⟨(R u118 (R u102 Z2799 102) 118),(R (R Z7050 u82 82) u116 116),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,⟨Z3773,(R Z7673 u44 44),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5732 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1886,(R (R Z6620 u101 101) u116 116),Z1886,Z1886⟩,⟨(R u63 Z3025 63),(R (R Z7164 u44 44) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4947 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1074,(R Z6056 u70 70),Z1074,Z1074⟩,⟨Z2271,(R Z6826 u116 116),Z2271,Z2271⟩,⟨(R u127 Z3258 127),(R (R Z7315 u44 44) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z375 u40 40),Z5185,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1301 26),(R (R Z6219 u82 82) u110 110),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2541,(R (R Z6948 u70 70) u88 88),Z2541,Z2541⟩,⟨Z3579,(R (R Z7553 u88 88) u110 110),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z647 79),(R Z5404 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1508,(R Z6476 u44 44),Z1508,Z1508⟩,⟨Z2855,(R Z7084 u88 88),Z2855,Z2855⟩,⟨Z3858,(R Z7702 u116 116),Z3858,Z3858⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5750 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6699 u110 110),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z3094 u44 44),(R Z7191 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4653⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1130,(R (R Z6092 u70 70) u116 116),Z1130,Z1130⟩,⟨(R Z2344 u110 110),(R Z6851 u44 44),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3317,(R Z7413 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5211 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,Z6292,Z1381,Z1381⟩,⟨(R u113 Z2636 113),(R (R Z6979 u70 70) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3665,(R Z7585 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z695,(R (R (R Z5460 u32 32) u96 96) u112 112),Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6538 u98 98) u101 101),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2946 113),(R Z7108 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3886,(R (R Z7756 u98 98) u116 116),Z3886,Z3886⟩⟩,⟨⟨Z964,(R Z5865 u112 112),Z964,Z964⟩,⟨Z2121,Z6735,Z2121,Z2121⟩,⟨Z3124,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3124,Z3124⟩,(R (R Z4788 u32 32) u96 96)⟩⟩,⟨⟨⟨Z194,Z5070,Z194,Z194⟩,⟨Z1186,Z6136,Z1186,Z1186⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6896 u44 44) u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3395,(R (R Z7496 u44 44) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5267 u32 32) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1410 26),(R Z6368 u88 88),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z7006 u70 70) u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3721,(R Z7631 u116 116),Z3721,Z3721⟩⟩,⟨⟨(R u15 Z734 15),(R Z5649 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1783,(R Z6568 u98 98),Z1783,Z1783⟩,⟨Z2994,(R Z7128 u98 98),Z2994,Z2994⟩,⟨Z4262,(R (R Z7833 u44 44) u110 110),Z4262,Z4262⟩⟩,⟨⟨Z981,Z5980,Z981,Z981⟩,⟨Z2155,(R Z6755 u82 82),Z2155,Z2155⟩,⟨Z3196,(R (R Z7234 u82 82) u110 110),Z3196,Z3196⟩,(R Z4879 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4930 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R (R Z6034 u70 70) u82 82),Z1046,Z1046⟩,⟨Z2223,(R (R Z6803 u88 88) u116 116),Z2223,Z2223⟩,⟨(R u63 Z3244 63),(R (R (R Z7269 u82 82) u101 101) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5142 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1289 26),(R Z6192 u82 82),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u113 Z2528 113),(R Z6933 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3510,(R (R (R Z7526 u44 44) u88 88) u98 98),Z3510,Z3510⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5365 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1491,(R Z6440 u116 116),Z1491,Z1491⟩,⟨(R u63 Z2815 63),(R Z7058 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3808,(R (R Z7679 u44 44) u116 116),Z3808,Z3808⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5737 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1896 u38 38),(R Z6658 u110 110),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3050 127),(R Z7171 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4528 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1078,(R (R Z6063 u70 70) u98 98),Z1078,Z1078⟩,⟨(R (R Z2292 u76 76) u100 100),Z6833,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3263 127),(R (R Z7359 u98 98) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z5189 u112 112),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1305 26),(R Z6231 u82 82),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u49 Z2549 49),(R (R (R Z6955 u70 70) u88 88) u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3620,(R (R (R Z7558 u44 44) u88 88) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z658 79),Z5410,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1518 26),(R Z6494 u98 98),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R Z2882 u40 40) u54 54),(R (R Z7090 u44 44) u88 88),(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩,⟨Z3863,(R (R Z7724 u44 44) u116 116),Z3863,Z3863⟩⟩,⟨⟨Z887,(R Z5819 u112 112),Z887,Z887⟩,⟨Z2095,(R Z6708 u116 116),Z2095,Z2095⟩,⟨Z3100,(R (R Z7197 u44 44) u82 82),Z3100,Z3100⟩,(R (R (R Z4740 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5038 u76 76) u112 112),Z141,Z141⟩,⟨Z1155,(R Z6103 u82 82),Z1155,Z1155⟩,⟨Z2352,(R Z6870 u110 110),Z2352,Z2352⟩,⟨Z3321,(R (R Z7445 u98 98) u101 101),Z3321,Z3321⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z5236 u32 32) u96 96),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1389,(R Z6310 u98 98),Z1389,Z1389⟩,⟨(R u36 Z2664 36),(R (R Z6984 u70 70) u101 101),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3680,(R (R Z7592 u44 44) u98 98),Z3680,Z3680⟩⟩,⟨⟨Z709,Z5486,Z709,Z709⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6548 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2955 113),(R Z7113 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R (R Z4008 u32 32) u96 96),(R (R Z7762 u44 44) u98 98),(R (R Z4008 u32 32) u96 96),(R (R Z4008 u32 32) u96 96)⟩⟩,⟨⟨Z969,(R Z5871 u112 112),Z969,Z969⟩,⟨Z2133,Z6739,Z2133,Z2133⟩,⟨(R u127 Z3151 127),(R (R Z7217 u82 82) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4798⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5080,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1194,(R Z6150 u44 44),Z1194,Z1194⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6903 u70 70) u82 82) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3432,(R (R Z7502 u88 88) u98 98),Z3432,Z3432⟩⟩,⟨⟨Z512,(R Z5303 u112 112),Z512,Z512⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z6384 u44 44) u88 88),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u118 (R u102 Z2782 102) 118),(R (R (R Z7031 u70 70) u110 110) u116 116),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,⟨Z3745,(R Z7639 u110 110),Z3745,Z3745⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5656 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1812 u100 100),(R Z6584 u44 44),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z3005,(R (R Z7133 u98 98) u110 110),Z3005,Z3005⟩,⟨(R (R Z4271 u32 32) u96 96),(R Z7841 u116 116),(R (R Z4271 u32 32) u96 96),(R (R Z4271 u32 32) u96 96)⟩⟩,⟨⟨Z985,(R Z5991 u98 98),Z985,Z985⟩,⟨Z2165,(R Z6765 u88 88),Z2165,Z2165⟩,⟨(R Z3201 u54 54),(R Z7239 u82 82),(R Z3201 u54 54),(R Z3201 u54 54)⟩,Z4896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4905 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z990,(R Z6000 u101 101),Z990,Z990⟩,⟨(R (R Z2184 u98 98) u110 110),Z6784,(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,⟨(R u118 Z3214 118),(R (R Z7245 u82 82) u116 116),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R Z269 u38 38),Z5086,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1235,(R Z6160 u116 116),Z1235,Z1235⟩,⟨(R Z2477 u44 44),(R (R Z6908 u70 70) u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3458,(R (R Z7508 u88 88) u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z525 15),Z5311,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1447,(R (R Z6392 u88 88) u116 116),Z1447,Z1447⟩,⟨(R u118 (R u102 Z2791 102) 118),(R Z7041 u82 82),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,⟨Z3760,(R (R Z7647 u44 44) u98 98),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5661 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1821 36),Z6599,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z3015 u90 90),(R Z7142 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4936 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1057,(R Z6042 u70 70),Z1057,Z1057⟩,⟨Z2231,(R Z6813 u44 44),Z2231,Z2231⟩,⟨(R u127 Z3251 127),(R (R Z7286 u44 44) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5147 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1294 26),(R Z6200 u82 82),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u113 Z2533 113),(R (R Z6938 u70 70) u101 101),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3536,(R Z7533 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5370 u32 32) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1496,(R Z6456 u98 98),Z1496,Z1496⟩,⟨(R u127 Z2840 127),Z7071,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3829,(R Z7691 u98 98),Z3829,Z3829⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5743 u32 32) u96 96) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2002 u40 40),(R (R Z6675 u44 44) u110 110),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3062 127),(R (R Z7180 u82 82) u101 101),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4542 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1087,(R Z6078 u70 70),Z1087,Z1087⟩,⟨Z2301,(R (R Z6840 u98 98) u101 101),Z2301,Z2301⟩,⟨(R u63 Z3269 63),(R Z7400 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z426 1),Z5195,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,(R Z6256 u98 98),Z1364,Z1364⟩,⟨(R u49 Z2597 49),(R (R Z6961 u70 70) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3639,Z7567,Z3639,Z3639⟩⟩,⟨⟨Z688,Z5415,Z688,Z688⟩,⟨Z1546,Z6512,Z1546,Z1546⟩,⟨(R u118 (R u104 Z2899 104) 118),Z7096,(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩,⟨Z3875,(R Z7735 u98 98),Z3875,Z3875⟩⟩,⟨⟨Z949,(R Z5839 u112 112),Z949,Z949⟩,⟨Z2107,(R (R Z6721 u70 70) u98 98),Z2107,Z2107⟩,⟨Z3113,(R (R Z7203 u82 82) u88 88),Z3113,Z3113⟩,Z4769⟩⟩,⟨⟨⟨Z173,(R Z5054 u76 76),Z173,Z173⟩,⟨(R Z1176 u88 88),Z6120,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2361,(R Z6880 u110 110),Z2361,Z2361⟩,⟨Z3326,(R (R Z7464 u101 101) u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z5260 u32 32) u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1396 26),(R Z6340 u116 116),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2700,(R (R Z6992 u70 70) u98 98),Z2700,Z2700⟩,⟨Z3701,Z7604,Z3701,Z3701⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R (R Z5604 u32 32) u96 96) u112 112),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6555 u98 98) u110 110),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u26 Z2972 26),Z7119,(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨(R (R Z4146 u32 32) u96 96),(R Z7783 u110 110),(R (R Z4146 u32 32) u96 96),(R (R Z4146 u32 32) u96 96)⟩⟩,⟨⟨Z974,(R Z5956 u70 70),Z974,Z974⟩,⟨Z2142,Z6747,Z2142,Z2142⟩,⟨(R u127 Z3163 127),(R (R Z7223 u82 82) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4852 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4920 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z6016 u110 110),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2189,(R Z6795 u88 88),Z2189,Z2189⟩,⟨(R u63 Z3233 63),(R (R (R Z7252 u44 44) u82 82) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z273 u38 38),(R Z5098 u112 112),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1277,(R (R Z6178 u82 82) u88 88),Z1277,Z1277⟩,⟨(R u49 Z2510 49),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3488,(R (R Z7517 u44 44) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z555 79),(R Z5323 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,(R Z6410 u98 98),Z1478,Z1478⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z7047 u82 82),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,⟨Z3764,(R Z7655 u44 44),Z3764,Z3764⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5729 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R Z6612 u44 44) u101 101),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u63 Z3019 63),(R Z7159 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4312⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4944 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,(R Z6051 u70 70),Z1070,Z1070⟩,⟨Z2238,(R Z6819 u98 98),Z2238,Z2238⟩,⟨(R u127 Z3255 127),(R Z7299 u101 101),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z353,Z5177,Z353,Z353⟩,⟨(R u26 Z1298 26),(R Z6212 u82 82),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2537 113),(R Z6945 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3572,(R Z7538 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z634 15),Z5395,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1505 26),(R Z6464 u101 101),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u127 Z2849 127),Z7081,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3847,(R Z7696 u98 98),Z3847,Z3847⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5747 u32 32) u96 96) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2029 u101 101),(R Z6687 u44 44),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z3084,(R (R Z7188 u82 82) u88 88),Z3084,Z3084⟩,(R (R Z4548 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u118 Z1111 118),(R (R Z6087 u70 70) u110 110),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2340,(R (R Z6845 u98 98) u116 116),Z2340,Z2340⟩,⟨(R u127 Z3292 127),(R (R Z7406 u44 44) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z441 65),Z5205,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,(R Z6282 u116 116),Z1371,Z1371⟩,⟨(R u113 Z2633 113),(R Z6973 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3656,(R Z7578 u98 98),Z3656,Z3656⟩⟩,⟨⟨Z692,(R (R Z5457 u32 32) u96 96),Z692,Z692⟩,⟨(R Z1550 u96 96),(R Z6534 u98 98),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2932 49),(R Z7104 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3880,(R (R (R Z7744 u98 98) u101 101) u110 110),Z3880,Z3880⟩⟩,⟨⟨Z953,(R Z5849 u112 112),Z953,Z953⟩,⟨Z2113,(R (R Z6728 u70 70) u116 116),Z2113,Z2113⟩,⟨(R Z3121 u116 116),(R (R Z7209 u82 82) u88 88),(R Z3121 u116 116),(R Z3121 u116 116)⟩,Z4781⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5066,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1181,(R Z6130 u98 98),Z1181,Z1181⟩,⟨(R Z2370 u38 38),(R Z6889 u70 70),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3378,(R Z7490 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z503,(R (R (R Z5264 u32 32) u96 96) u112 112),Z503,Z503⟩,⟨Z1404,(R (R Z6362 u88 88) u98 98),Z1404,Z1404⟩,⟨(R Z2724 u54 54),(R (R Z7000 u70 70) u98 98),(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3710,(R Z7626 u44 44),Z3710,Z3710⟩⟩,⟨⟨(R u15 Z730 15),Z5638,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1737 u38 38),(R (R Z6560 u98 98) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u26 Z2984 26),(R Z7124 u110 110),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨(R (R Z4212 u32 32) u96 96),(R (R Z7791 u110 110) u116 116),(R (R Z4212 u32 32) u96 96),(R (R Z4212 u32 32) u96 96)⟩⟩,⟨⟨Z978,Z5968,Z978,Z978⟩,⟨Z2146,(R Z6752 u82 82),Z2146,Z2146⟩,⟨Z3175,(R (R Z7228 u82 82) u98 98),Z3175,Z3175⟩,(R (R Z4856 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4925 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z6028,Z1023,Z1023⟩,⟨Z2217,(R Z6800 u88 88),Z2217,Z2217⟩,⟨(R u63 Z3238 63),(R (R Z7260 u44 44) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z5127 u32 32) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1285 u90 90),(R Z6186 u82 82),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2525 113),(R (R Z6922 u70 70) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3496,(R (R Z7522 u88 88) u98 98),Z3496,Z3496⟩⟩,⟨⟨Z579,(R Z5348 u112 112),Z579,Z579⟩,⟨Z1482,(R Z6430 u44 44),Z1482,Z1482⟩,⟨(R u118 Z2801 118),(R Z7052 u82 82),(R u118 Z2801 118),(R u118 Z2801 118)⟩,⟨Z3774,(R Z7674 u110 110),Z3774,Z3774⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5734 u32 32) u96 96) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1892 u38 38),(R Z6627 u101 101),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3037 63),(R Z7166 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4470 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4948 u76 76) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1075,(R Z6058 u70 70),Z1075,Z1075⟩,⟨(R (R Z2289 u100 100) u112 112),Z6828,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u127 Z3259 127),(R (R Z7317 u88 88) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z378 u40 40),Z5186,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u26 Z1302 26),(R (R Z6220 u82 82) u110 110),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u49 Z2543 49),(R (R (R Z6949 u70 70) u88 88) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3589,(R (R Z7554 u88 88) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z648 79),Z5406,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1509,(R Z6482 u116 116),Z1509,Z1509⟩,⟨Z2859,(R (R Z7085 u88 88) u98 98),Z2859,Z2859⟩,⟨Z3860,(R (R Z7709 u101 101) u116 116),Z3860,Z3860⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5751 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z6700 u110 110),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R Z3095 u44 44),(R (R Z7192 u82 82) u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4657 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1133,(R Z6098 u70 70),Z1133,Z1133⟩,⟨(R (R Z2345 u101 101) u110 110),(R Z6852 u110 110),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨Z3318,(R Z7420 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z450 65),(R Z5218 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R Z6294 u88 88),Z1382,Z1382⟩,⟨(R Z2645 u116 116),(R Z6981 u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3666,Z7587,Z3666,Z3666⟩⟩,⟨⟨Z696,(R (R Z5461 u32 32) u96 96),Z696,Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6539 u98 98) u101 101),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2947 113),Z7109,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨(R (R Z3930 u32 32) u96 96),(R Z7758 u98 98),(R (R Z3930 u32 32) u96 96),(R (R Z3930 u32 32) u96 96)⟩⟩,⟨⟨Z965,Z5867,Z965,Z965⟩,⟨Z2125,Z6736,Z2125,Z2125⟩,⟨(R u63 Z3127 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4794⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5071,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1188,(R Z6139 u101 101),Z1188,Z1188⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6900 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,(R (R Z7498 u88 88) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5294 u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1414,(R (R Z6371 u88 88) u101 101),Z1414,Z1414⟩,⟨(R u113 Z2739 113),(R Z7026 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3733,(R Z7633 u98 98),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z735 15),Z5650,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1791,(R Z6571 u101 101),Z1791,Z1791⟩,⟨Z2997,(R (R Z7129 u98 98) u101 101),Z2997,Z2997⟩,⟨Z4264,(R Z7836 u44 44),Z4264,Z4264⟩⟩,⟨⟨Z982,Z5984,Z982,Z982⟩,⟨Z2156,(R (R Z6759 u44 44) u82 82),Z2156,Z2156⟩,⟨(R Z3198 u54 54),(R (R Z7235 u82 82) u116 116),(R Z3198 u54 54),(R Z3198 u54 54)⟩,Z4884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4931 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1048,(R (R Z6035 u70 70) u82 82),Z1048,Z1048⟩,⟨Z2224,(R Z6805 u88 88),Z2224,Z2224⟩,⟨(R u63 Z3247 63),(R (R Z7278 u44 44) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5143 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1290 26),(R (R Z6194 u82 82) u98 98),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u113 Z2529 113),(R Z6934 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3517,(R (R (R Z7527 u88 88) u98 98) u110 110),Z3517,Z3517⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z5366 u32 32) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1492,Z6448,Z1492,Z1492⟩,⟨(R u63 Z2820 63),(R Z7065 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3823,(R Z7681 u44 44),Z3823,Z3823⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5739 u32 32) u96 96) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1897,(R Z6659 u110 110),Z1897,Z1897⟩,⟨(R u127 Z3051 127),(R Z7173 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4532 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4961 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R (R Z6064 u70 70) u98 98),Z1079,Z1079⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6834 u44 44),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3264,(R (R Z7374 u101 101) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z406,Z5190,Z406,Z406⟩,⟨(R u26 Z1306 26),(R Z6232 u82 82),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u49 Z2550 49),(R (R (R Z6956 u70 70) u88 88) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3632,(R (R Z7560 u44 44) u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z659 79),Z5411,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1519 26),(R Z6495 u98 98),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R (R Z2883 u40 40) u54 54),(R (R Z7091 u88 88) u110 110),(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩,⟨Z3866,(R Z7726 u44 44),Z3866,Z3866⟩⟩,⟨⟨Z917,(R Z5824 u112 112),Z917,Z917⟩,⟨Z2096,(R Z6713 u70 70),Z2096,Z2096⟩,⟨Z3101,(R (R Z7198 u82 82) u110 110),Z3101,Z3101⟩,Z4751⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z5041 u76 76),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1167,(R Z6104 u82 82),Z1167,Z1167⟩,⟨Z2354,Z6873,Z2354,Z2354⟩,⟨Z3322,(R (R Z7448 u44 44) u98 98),Z3322,Z3322⟩⟩,⟨⟨(R u26 Z465 26),Z5241,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1390,(R Z6312 u98 98),Z1390,Z1390⟩,⟨Z2665,(R Z6986 u70 70),Z2665,Z2665⟩,⟨Z3683,(R (R Z7594 u98 98) u116 116),Z3683,Z3683⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z5587 u32 32) u96 96),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6551 u44 44) u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2956 113),(R Z7114 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4052 u76 76),(R (R (R Z7763 u98 98) u110 110) u116 116),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩,⟨⟨Z970,Z5872,Z970,Z970⟩,⟨Z2134,Z6742,Z2134,Z2134⟩,⟨(R u127 Z3152 127),(R Z7218 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4802 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5081,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1195,(R Z6152 u44 44),Z1195,Z1195⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6904 u70 70) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3433,(R Z7503 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z513 15),(R Z5307 u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z6387 u88 88) u110 110),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u118 (R u102 Z2787 102) 118),(R (R Z7033 u70 70) u110 110),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,⟨Z3746,(R Z7640 u116 116),Z3746,Z3746⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5657 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1813 u100 100),(R Z6587 u110 110),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z3008,(R (R Z7134 u98 98) u116 116),Z3008,Z3008⟩,⟨(R (R Z4272 u32 32) u96 96),(R (R (R Z7843 u44 44) u110 110) u116 116),(R (R Z4272 u32 32) u96 96),(R (R Z4272 u32 32) u96 96)⟩⟩,⟨⟨Z986,(R Z5992 u98 98),Z986,Z986⟩,⟨Z2166,Z6767,Z2166,Z2166⟩,⟨(R Z3203 u54 54),(R (R Z7240 u82 82) u101 101),(R Z3203 u54 54),(R Z3203 u54 54)⟩,Z4897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z996,Z6008,Z996,Z996⟩,⟨(R Z2185 u110 110),(R Z6790 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u118 Z3218 118),(R Z7247 u82 82),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R Z270 u38 38),Z5087,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u26 Z1236 26),Z6168,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2478 u40 40),(R (R (R Z6909 u70 70) u82 82) u101 101),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3460,(R (R Z7509 u88 88) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z531 15),Z5312,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,(R Z6398 u88 88),Z1470,Z1470⟩,⟨(R u118 (R u102 Z2793 102) 118),(R Z7042 u82 82),(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,⟨Z3761,(R (R Z7648 u98 98) u110 110),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5662 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1822 36),(R Z6607 u101 101),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z3016 u90 90),Z7144,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4298 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4937 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1058,(R Z6043 u70 70),Z1058,Z1058⟩,⟨Z2235,(R Z6815 u116 116),Z2235,Z2235⟩,⟨(R u127 Z3252 127),(R (R (R Z7287 u82 82) u110 110) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z5168 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1295 26),(R (R Z6202 u82 82) u101 101),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u113 Z2534 113),(R (R Z6941 u44 44) u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3542,(R (R Z7534 u44 44) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5371 u32 32) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1497,Z6458,Z1497,Z1497⟩,⟨(R u127 Z2841 127),(R Z7072 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3830,(R (R Z7692 u44 44) u98 98),Z3830,Z3830⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5744 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2009 104),(R (R Z6676 u44 44) u110 110),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3063 127),(R (R Z7183 u44 44) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4543 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1088,(R Z6079 u70 70),Z1088,Z1088⟩,⟨Z2312,(R Z6842 u98 98),Z2312,Z2312⟩,⟨(R u63 Z3270 63),(R (R Z7401 u88 88) u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5197 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,(R Z6262 u101 101),Z1366,Z1366⟩,⟨(R u49 Z2598 49),(R Z6970 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3641,(R Z7573 u44 44),Z3641,Z3641⟩⟩,⟨⟨Z689,Z5417,Z689,Z689⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6514 u44 44),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2912,(R Z7097 u98 98),Z2912,Z2912⟩,⟨Z3877,(R (R Z7736 u44 44) u98 98),Z3877,Z3877⟩⟩,⟨⟨Z950,(R Z5843 u112 112),Z950,Z950⟩,⟨Z2108,(R Z6722 u70 70),Z2108,Z2108⟩,⟨Z3116,(R (R Z7204 u82 82) u88 88),Z3116,Z3116⟩,Z4772⟩⟩,⟨⟨⟨Z179,Z5057,Z179,Z179⟩,⟨(R Z1177 u88 88),Z6124,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2364,(R Z6882 u116 116),Z2364,Z2364⟩,⟨Z3327,(R (R Z7465 u101 101) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z5261 u32 32) u96 96),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1397 26),Z6348,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2712 49),(R (R (R Z6996 u44 44) u70 70) u98 98),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3703,(R Z7611 u101 101),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5605 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6556 u98 98) u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2977,(R Z7120 u101 101),Z2977,Z2977⟩,⟨(R (R Z4148 u32 32) u96 96),(R (R Z7787 u44 44) u110 110),(R (R Z4148 u32 32) u96 96),(R (R Z4148 u32 32) u96 96)⟩⟩,⟨⟨Z975,Z5960,Z975,Z975⟩,⟨Z2143,(R Z6748 u82 82),Z2143,Z2143⟩,⟨(R u127 Z3164 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4853 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4921 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z6018 u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R Z2211 u44 44),(R (R Z6796 u88 88) u98 98),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3234 63),(R (R (R Z7253 u82 82) u98 98) u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5116 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,(R (R Z6179 u82 82) u88 88),Z1280,Z1280⟩,⟨(R u49 Z2514 49),(R (R (R Z6914 u70 70) u82 82) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3489,(R (R Z7518 u88 88) u110 110),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z556 79),Z5324,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,(R Z6412 u98 98),Z1479,Z1479⟩,⟨(R u118 Z2797 118),(R (R Z7048 u44 44) u82 82),(R u118 Z2797 118),(R u118 Z2797 118)⟩,⟨Z3765,(R Z7657 u116 116),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5730 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R Z6615 u101 101) u110 110),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u63 Z3023 63),Z7162,(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R Z4326 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4945 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1071,(R Z6054 u70 70),Z1071,Z1071⟩,⟨Z2240,Z6820,Z2240,Z2240⟩,⟨(R u127 Z3256 127),(R Z7308 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z356,(R Z5183 u112 112),Z356,Z356⟩,⟨(R u26 Z1299 26),(R (R Z6214 u44 44) u82 82),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u113 Z2538 113),(R (R Z6946 u70 70) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3575,(R (R (R Z7541 u44 44) u88 88) u101 101),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z645 79),Z5396,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1506 26),Z6472,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u127 Z2850 127),(R Z7082 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3848,(R Z7700 u44 44),Z3848,Z3848⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5748 u32 32) u96 96) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6688 u44 44),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z3086,(R Z7189 u82 82),Z3086,Z3086⟩,(R (R Z4550 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z5008 u32 32) u76 76) u96 96) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z6088 u70 70) u110 110),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z6847 u98 98),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨(R u127 Z3295 127),(R (R Z7408 u88 88) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z446 65),Z5206,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R Z6284 u116 116),Z1375,Z1375⟩,⟨(R u113 Z2634 113),(R (R Z6977 u44 44) u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3658,(R Z7583 u44 44),Z3658,Z3658⟩⟩,⟨⟨Z693,(R (R Z5458 u32 32) u96 96),Z693,Z693⟩,⟨(R Z1551 u90 90),(R Z6535 u98 98),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2940 113),Z7106,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3881,(R (R Z7754 u44 44) u98 98),Z3881,Z3881⟩⟩,⟨⟨Z960,(R Z5863 u112 112),Z960,Z960⟩,⟨Z2115,(R Z6731 u82 82),Z2115,Z2115⟩,⟨(R Z3122 u116 116),(R (R (R Z7210 u44 44) u82 82) u88 88),(R Z3122 u116 116),(R Z3122 u116 116)⟩,Z4783⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5068,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1183,(R Z6131 u98 98),Z1183,Z1183⟩,⟨(R Z2373 u38 38),(R Z6890 u70 70),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3380,(R (R Z7491 u88 88) u98 98),Z3380,Z3380⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5265 u32 32) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1408 26),(R (R Z6363 u88 88) u98 98),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z7004 u44 44) u70 70),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3716,(R (R Z7627 u110 110) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z731 15),(R Z5643 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R Z6566 u98 98),Z1765,Z1765⟩,⟨Z2986,(R Z7125 u116 116),Z2986,Z2986⟩,⟨Z4254,(R Z7795 u116 116),Z4254,Z4254⟩⟩,⟨⟨Z979,Z5972,Z979,Z979⟩,⟨Z2153,(R Z6753 u82 82),Z2153,Z2153⟩,⟨Z3177,(R Z7229 u82 82),Z3177,Z3177⟩,(R (R Z4857 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,(R Z6031 u70 70),Z1025,Z1025⟩,⟨Z2218,(R (R Z6801 u44 44) u88 88),Z2218,Z2218⟩,⟨(R u63 Z3239 63),(R (R Z7262 u82 82) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5140 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1286 u90 90),(R Z6188 u82 82),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2526 113),(R (R Z6929 u70 70) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3498,(R (R (R Z7523 u88 88) u98 98) u101 101),Z3498,Z3498⟩⟩,⟨⟨Z582,Z5351,Z582,Z582⟩,⟨Z1483,(R Z6432 u44 44),Z1483,Z1483⟩,⟨Z2806,(R Z7054 u88 88),Z2806,Z2806⟩,⟨Z3793,Z7677,Z3793,Z3793⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5735 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1893 u38 38),(R Z6628 u101 101),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3045 127),(R (R Z7167 u110 110) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4472 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4950 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R Z6059 u70 70),Z1076,Z1076⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6829 u98 98),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3260 127),(R Z7322 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z5187 u112 112),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u26 Z1303 26),(R (R Z6222 u82 82) u116 116),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u49 Z2544 49),(R (R Z6950 u70 70) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3596,(R Z7556 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z656 79),Z5407,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,(R Z6484 u116 116),Z1510,Z1510⟩,⟨Z2877,(R Z7086 u88 88),Z2877,Z2877⟩,⟨Z3861,(R Z7720 u116 116),Z3861,Z3861⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5752 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2083,(R Z6706 u116 116),Z2083,Z2083⟩,⟨(R Z3096 u44 44),(R Z7193 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5032 u76 76) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1153,(R Z6099 u70 70),Z1153,Z1153⟩,⟨Z2349,Z6855,Z2349,Z2349⟩,⟨Z3319,(R Z7440 u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z452 65),Z5219,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1387,Z6302,Z1387,Z1387⟩,⟨(R u36 Z2653 36),(R (R Z6982 u70 70) u98 98),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3668,(R Z7588 u98 98),Z3668,Z3668⟩⟩,⟨⟨Z697,(R (R Z5462 u32 32) u96 96),Z697,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6540 u98 98) u101 101),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2952 113),(R Z7110 u101 101),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3980,(R (R (R Z7759 u44 44) u98 98) u110 110),Z3980,Z3980⟩⟩,⟨⟨Z966,Z5868,Z966,Z966⟩,⟨Z2130,Z6737,Z2130,Z2130⟩,⟨(R u63 Z3128 63),(R Z7215 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4795 u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5072,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1189,(R Z6140 u101 101),Z1189,Z1189⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6901 u70 70) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3399,(R Z7500 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R Z510 u90 90),Z5295,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1429,(R Z6380 u88 88),Z1429,Z1429⟩,⟨(R u113 Z2744 113),(R (R (R Z7027 u44 44) u70 70) u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3735,Z7634,Z3735,Z3735⟩⟩,⟨⟨(R u15 Z739 15),Z5652,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1808,(R Z6572 u101 101),Z1808,Z1808⟩,⟨Z3002,(R Z7131 u98 98),Z3002,Z3002⟩,⟨(R (R Z4269 u32 32) u96 96),(R (R Z7837 u110 110) u116 116),(R (R Z4269 u32 32) u96 96),(R (R Z4269 u32 32) u96 96)⟩⟩,⟨⟨Z983,Z5988,Z983,Z983⟩,⟨(R Z2159 u44 44),(R (R Z6761 u82 82) u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3199 u54 54),(R Z7237 u82 82),(R Z3199 u54 54),(R Z3199 u54 54)⟩,Z4888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4932 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1051,(R (R Z6036 u70 70) u82 82),Z1051,Z1051⟩,⟨Z2225,Z6806,Z2225,Z2225⟩,⟨(R u127 Z3248 127),(R (R Z7279 u82 82) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5144 u32 32) u96 96) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1291 26),(R (R Z6195 u82 82) u98 98),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u113 Z2530 113),(R Z6935 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3519,(R (R (R Z7528 u88 88) u98 98) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5367 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1493,Z6452,Z1493,Z1493⟩,⟨(R u63 Z2826 63),Z7067,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3826,(R Z7684 u110 110),Z3826,Z3826⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5740 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,(R Z6660 u110 110),Z1977,Z1977⟩,⟨(R u127 Z3056 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4536 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),(R (R Z4962 u76 76) u112 112),(R (R (R Z87 u70 70) u82 82) u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨Z1081,(R Z6067 u70 70),Z1081,Z1081⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6835 u110 110),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3265 63),(R (R Z7389 u44 44) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z415 1),Z5191,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1307 26),Z6242,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u49 Z2551 49),(R (R Z6958 u70 70) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3633,(R (R (R Z7561 u88 88) u110 110) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z660 79),(R Z5412 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1520,(R Z6496 u98 98),Z1520,Z1520⟩,⟨(R Z2884 u40 40),(R (R Z7092 u88 88) u116 116),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3868,(R (R Z7727 u110 110) u116 116),Z3868,Z3868⟩⟩,⟨⟨Z940,(R Z5828 u112 112),Z940,Z940⟩,⟨Z2102,(R (R Z6714 u70 70) u82 82),Z2102,Z2102⟩,⟨Z3107,(R (R Z7199 u82 82) u116 116),Z3107,Z3107⟩,(R (R Z4757 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z5047 u76 76) u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1168,Z6106,Z1168,Z1168⟩,⟨Z2355,(R (R Z6875 u44 44) u116 116),Z2355,Z2355⟩,⟨Z3323,(R (R Z7450 u98 98) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z5247 u32 32) u96 96),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1392,(R Z6330 u44 44),Z1392,Z1392⟩,⟨(R u36 Z2666 36),(R (R Z6987 u44 44) u70 70),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3684,(R Z7596 u98 98),Z3684,Z3684⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z5600 u32 32) u96 96),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1659,(R (R Z6552 u44 44) u98 98),Z1659,Z1659⟩,⟨(R u113 Z2958 113),(R Z7115 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z4058 u76 76),(R (R Z7765 u98 98) u110 110),(R Z4058 u76 76),(R Z4058 u76 76)⟩⟩,⟨⟨Z971,(R Z5886 u82 82),Z971,Z971⟩,⟨Z2135,(R Z6743 u44 44),Z2135,Z2135⟩,⟨(R u127 Z3153 127),(R (R Z7219 u82 82) u101 101),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4810⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u101 101),Z5083,(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,⟨Z1198,(R Z6155 u110 110),Z1198,Z1198⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6905 u70 70) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3434,(R (R Z7504 u88 88) u101 101),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z517 15),(R Z5308 u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z6388 u88 88) u110 110),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u118 Z2788 118),(R Z7037 u82 82),(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3756,Z7642,Z3756,Z3756⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5658 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1814 u100 100),(R Z6588 u110 110),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z3012,(R Z7136 u98 98),Z3012,Z3012⟩,⟨Z4282,(R (R Z7845 u44 44) u110 110),Z4282,Z4282⟩⟩,⟨⟨Z987,Z5994,Z987,Z987⟩,⟨Z2172,(R Z6776 u116 116),Z2172,Z2172⟩,⟨(R u118 Z3208 118),(R Z7242 u82 82),(R u118 Z3208 118),(R u118 Z3208 118)⟩,(R Z4899 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4916 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1004,(R Z6012 u44 44),Z1004,Z1004⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z6793 u88 88),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u118 Z3221 118),(R (R Z7248 u82 82) u98 98),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z5091 u32 32) u96 96),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1273,(R Z6170 u82 82),Z1273,Z1273⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6911 u70 70) u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3465,(R Z7511 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z550 79),Z5314,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,(R Z6400 u88 88),Z1471,Z1471⟩,⟨(R u118 Z2794 118),(R (R Z7043 u82 82) u98 98),(R u118 Z2794 118),(R u118 Z2794 118)⟩,⟨Z3762,(R (R Z7649 u98 98) u116 116),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5725 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1828 36),(R Z6608 u101 101),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z3017 u90 90),(R Z7151 u101 101),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z4300 u112 112)⟩⟩,⟨⟨⟨Z35,(R Z4939 u76 76),Z35,Z35⟩,⟨Z1063,(R (R Z6046 u70 70) u88 88),Z1063,Z1063⟩,⟨Z2236,Z6817,Z2236,Z2236⟩,⟨(R u127 Z3253 127),(R (R Z7289 u82 82) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z346 79),Z5173,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1296 26),(R (R Z6203 u82 82) u101 101),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2535 113),(R (R Z6942 u70 70) u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3545,(R (R Z7535 u88 88) u110 110),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5372 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,Z6460,Z1499,Z1499⟩,⟨(R u127 Z2846 127),(R Z7074 u101 101),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3831,(R (R Z7693 u98 98) u110 110),Z3831,Z3831⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z5745 u32 32) u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u104 Z2010 104),(R (R Z6680 u44 44) u116 116),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3071,(R (R Z7185 u82 82) u116 116),Z3071,Z3071⟩,(R (R Z4544 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1090,(R (R Z6082 u44 44) u70 70),Z1090,Z1090⟩,⟨Z2318,(R (R Z6843 u44 44) u98 98),Z2318,Z2318⟩,⟨(R u63 Z3272 63),(R Z7402 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z437 65),Z5203,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,(R Z6264 u101 101),Z1369,Z1369⟩,⟨(R u49 Z2610 49),(R Z6971 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3642,(R Z7575 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z690,(R (R Z5432 u32 32) u96 96),Z690,Z690⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6519 u110 110),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2920 49),Z7098,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3878,(R (R Z7737 u98 98) u110 110),Z3878,Z3878⟩⟩,⟨⟨Z951,Z5844,Z951,Z951⟩,⟨Z2110,(R (R Z6726 u44 44) u70 70),Z2110,Z2110⟩,⟨(R Z3118 u116 116),(R (R (R Z7205 u82 82) u88 88) u98 98),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R (R Z4773 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5058,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),Z6127,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2367,(R (R Z6884 u70 70) u82 82),Z2367,Z2367⟩,⟨Z3372,(R Z7482 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z481,(R (R Z5262 u32 32) u96 96),Z481,Z481⟩,⟨(R u26 Z1398 26),(R Z6354 u88 88),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2717 49),(R (R (R Z6997 u70 70) u98 98) u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3706,Z7622,Z3706,Z3706⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5606 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6558 u98 98) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u26 Z2978 26),Z7122,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z4190,(R (R Z7788 u44 44) u116 116),Z4190,Z4190⟩⟩,⟨⟨Z976,(R Z5962 u82 82),Z976,Z976⟩,⟨Z2144,(R (R Z6750 u82 82) u88 88),Z2144,Z2144⟩,⟨(R u127 Z3165 127),(R Z7226 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4854 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4922 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z6020 u116 116),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z2212 u44 44),(R Z6797 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3235 63),(R (R (R Z7254 u82 82) u98 98) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z5123 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1282 u90 90),(R (R Z6180 u82 82) u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2518 49),(R (R Z6916 u70 70) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3491,(R (R Z7519 u88 88) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z557 79),Z5326,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,Z6414,Z1480,Z1480⟩,⟨(R u118 (R u102 Z2798 102) 118),(R (R Z7049 u82 82) u110 110),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,⟨Z3767,(R (R Z7662 u44 44) u101 101),Z3767,Z3767⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5731 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,(R (R Z6616 u101 101) u110 110),Z1885,Z1885⟩,⟨(R u63 Z3024 63),(R (R Z7163 u44 44) u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4328 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4946 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,(R Z6055 u70 70),Z1072,Z1072⟩,⟨Z2241,(R Z6824 u44 44),Z2241,Z2241⟩,⟨(R u127 Z3257 127),(R (R Z7310 u88 88) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z365,Z5184,Z365,Z365⟩,⟨(R u26 Z1300 26),(R (R Z6216 u44 44) u82 82),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u113 Z2540 113),(R (R Z6947 u70 70) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3578,(R (R (R Z7543 u88 88) u101 101) u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z646 79),Z5398,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1507 26),(R Z6474 u44 44),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u127 Z2852 127),(R Z7083 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3854,(R Z7701 u110 110),Z3854,Z3854⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5749 u32 32) u96 96) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z6692 u110 110) u116 116),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z3092 u44 44),(R Z7190 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R (R Z4552 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,(R (R Z6091 u70 70) u116 116),Z1129,Z1129⟩,⟨(R (R Z2343 u101 101) u110 110),(R Z6848 u101 101),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7410 u88 88),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z447 65),Z5207,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,Z6290,Z1376,Z1376⟩,⟨(R u113 Z2635 113),(R (R Z6978 u70 70) u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3661,(R Z7584 u110 110),Z3661,Z3661⟩⟩,⟨⟨Z694,(R (R Z5459 u32 32) u96 96),Z694,Z694⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6536 u98 98),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2943 113),Z7107,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3885,(R (R Z7755 u98 98) u110 110),Z3885,Z3885⟩⟩,⟨⟨Z961,(R Z5864 u112 112),Z961,Z961⟩,⟨Z2119,(R Z6734 u88 88),Z2119,Z2119⟩,⟨(R Z3123 u116 116),(R (R (R Z7211 u82 82) u88 88) u110 110),(R Z3123 u116 116),(R Z3123 u116 116)⟩,Z4784⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5069 u112 112),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1185,(R Z6132 u98 98),Z1185,Z1185⟩,⟨Z2401,(R (R Z6891 u70 70) u98 98),Z2401,Z2401⟩,⟨Z3392,(R Z7492 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5266 u32 32) u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u26 Z1409 26),(R Z6366 u88 88),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z7005 u70 70) u110 110),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3719,(R Z7629 u110 110),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z732 15),(R Z5648 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1770 36),(R Z6567 u98 98),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2992,Z7127,Z2992,Z2992⟩,⟨Z4256,(R (R (R Z7812 u101 101) u110 110) u116 116),Z4256,Z4256⟩⟩,⟨⟨Z980,(R Z5974 u88 88),Z980,Z980⟩,⟨Z2154,(R (R Z6754 u82 82) u98 98),Z2154,Z2154⟩,⟨Z3189,(R (R Z7233 u44 44) u82 82),Z3189,Z3189⟩,(R (R Z4858 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4929 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1026,(R Z6032 u70 70),Z1026,Z1026⟩,⟨Z2219,(R (R Z6802 u88 88) u110 110),Z2219,Z2219⟩,⟨(R u63 Z3241 63),(R Z7264 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5141 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1287,(R Z6190 u82 82),Z1287,Z1287⟩,⟨(R u113 Z2527 113),(R (R Z6932 u70 70) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3500,(R (R Z7525 u88 88) u98 98),Z3500,Z3500⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z5352 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1490,(R Z6438 u116 116),Z1490,Z1490⟩,⟨(R u63 Z2814 63),Z7057,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3794,(R (R Z7678 u44 44) u110 110),Z3794,Z3794⟩⟩,⟨⟨Z758,(R (R Z5736 u32 32) u96 96),Z758,Z758⟩,⟨(R Z1894 u38 38),(R Z6656 u44 44),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3049 127),(R Z7169 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4524 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4951 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R (R Z6062 u70 70) u98 98),Z1077,Z1077⟩,⟨(R (R Z2291 u76 76) u112 112),Z6830,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u127 Z3261 127),(R Z7340 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u104 Z397 104),(R Z5188 u112 112),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u26 Z1304 26),(R (R Z6224 u82 82) u116 116),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u49 Z2545 49),(R (R (R Z6954 u44 44) u70 70) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3613,(R (R (R Z7557 u44 44) u88 88) u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z657 79),(R Z5408 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1517 26),Z6492,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z7089 u88 88),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,⟨Z3862,(R (R Z7723 u44 44) u110 110),Z3862,Z3862⟩⟩,⟨⟨(R u26 Z875 26),Z5818,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2084,(R Z6707 u116 116),Z2084,Z2084⟩,⟨(R Z3097 u44 44),(R (R Z7194 u82 82) u101 101),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4735 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5037 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,(R Z6100 u70 70),Z1154,Z1154⟩,⟨Z2351,(R (R Z6860 u101 101) u116 116),Z2351,Z2351⟩,⟨Z3320,(R Z7444 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z459,Z5221,Z459,Z459⟩,⟨Z1388,Z6304,Z1388,Z1388⟩,⟨(R u36 Z2659 36),(R Z6983 u70 70),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3670,(R (R Z7589 u98 98) u101 101),Z3670,Z3670⟩⟩,⟨⟨Z703,(R (R Z5463 u32 32) u96 96),Z703,Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6547 u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2953 113),Z7112,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R (R Z4006 u32 32) u96 96),(R (R (R Z7760 u44 44) u98 98) u116 116),(R (R Z4006 u32 32) u96 96),(R (R Z4006 u32 32) u96 96)⟩⟩,⟨⟨Z967,(R Z5870 u112 112),Z967,Z967⟩,⟨Z2131,(R Z6738 u98 98),Z2131,Z2131⟩,⟨(R u63 Z3140 63),(R Z7216 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4796⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5077 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1192,Z6148,Z1192,Z1192⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6902 u70 70) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,(R Z7501 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5297,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z6382 u44 44) u88 88),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u118 Z2781 118),(R (R (R Z7028 u44 44) u70 70) u116 116),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3742,(R Z7638 u44 44),Z3742,Z3742⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5655 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1809,Z6580,Z1809,Z1809⟩,⟨Z3003,(R (R Z7132 u44 44) u98 98),Z3003,Z3003⟩,⟨(R (R Z4270 u32 32) u96 96),(R Z7839 u110 110),(R (R Z4270 u32 32) u96 96),(R (R Z4270 u32 32) u96 96)⟩⟩,⟨⟨Z984,(R Z5990 u98 98),Z984,Z984⟩,⟨(R Z2162 u44 44),(R Z6763 u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3200,(R (R Z7238 u82 82) u98 98),Z3200,Z3200⟩,(R Z4894 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4933 u76 76) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1052,(R Z6038 u70 70),Z1052,Z1052⟩,⟨Z2229,(R Z6808 u98 98),Z2229,Z2229⟩,⟨(R u127 Z3249 127),(R Z7282 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5145 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1292 26),(R (R Z6196 u82 82) u98 98),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u113 Z2531 113),(R (R Z6936 u70 70) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3524,(R (R Z7530 u88 88) u98 98),Z3524,Z3524⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5368 u32 32) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1494,(R Z6454 u98 98),Z1494,Z1494⟩,⟨(R u127 Z2834 127),(R Z7068 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3827,(R Z7686 u116 116),Z3827,Z3827⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5741 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1990,(R Z6664 u116 116),Z1990,Z1990⟩,⟨(R u127 Z3057 127),(R Z7176 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R (R Z4540 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4980 u32 32) u76 76) u96 96),Z88,Z88⟩,⟨Z1082,(R Z6068 u70 70),Z1082,Z1082⟩,⟨Z2295,(R Z6836 u116 116),Z2295,Z2295⟩,⟨(R u63 Z3266 63),(R Z7396 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z421 1),Z5192,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1308 26),Z6246,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6959 u70 70),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3635,(R (R Z7563 u88 88) u110 110),Z3635,Z3635⟩⟩,⟨⟨Z671,(R Z5413 u112 112),Z671,Z671⟩,⟨Z1534,(R Z6503 u101 101),Z1534,Z1534⟩,⟨(R (R Z2885 u40 40) u54 54),(R Z7094 u88 88),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩,⟨Z3873,(R Z7729 u110 110),Z3873,Z3873⟩⟩,⟨⟨Z941,(R Z5834 u112 112),Z941,Z941⟩,⟨Z2104,(R (R Z6717 u70 70) u88 88),Z2104,Z2104⟩,⟨Z3109,(R Z7201 u82 82),Z3109,Z3109⟩,Z4766⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5050 u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1171,Z6112,Z1171,Z1171⟩,⟨Z2358,(R Z6877 u44 44),Z2358,Z2358⟩,⟨Z3324,(R Z7453 u101 101),Z3324,Z3324⟩⟩,⟨⟨Z472,Z5255,Z472,Z472⟩,⟨Z1393,(R Z6332 u44 44),Z1393,Z1393⟩,⟨(R u36 Z2667 36),(R (R Z6988 u70 70) u110 110),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3686,(R Z7600 u44 44),Z3686,Z3686⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z5601 u32 32) u96 96),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6553 u98 98) u110 110),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2961,Z7117,Z2961,Z2961⟩,⟨(R Z4060 u76 76),(R (R Z7767 u98 98) u116 116),(R Z4060 u76 76),(R Z4060 u76 76)⟩⟩,⟨⟨Z972,Z5902,Z972,Z972⟩,⟨Z2136,(R Z6744 u110 110),Z2136,Z2136⟩,⟨(R u127 Z3154 127),(R Z7221 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨Z261,(R Z5084 u112 112),Z261,Z261⟩,⟨Z1201,(R Z6156 u110 110),Z1201,Z1201⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6906 u70 70) u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3437,(R Z7506 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z518 15),(R Z5309 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z6389 u88 88) u116 116),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u118 (R u102 Z2789 102) 118),(R (R Z7039 u82 82) u88 88),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,⟨Z3758,(R Z7643 u98 98),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5659 u32 32) u96 96) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1815 u100 100),(R Z6590 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z3013 u90 90),(R Z7140 u44 44),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z4284,(R (R Z7847 u44 44) u116 116),Z4284,Z4284⟩⟩,⟨⟨Z988,Z5996,Z988,Z988⟩,⟨Z2178,(R Z6779 u88 88),Z2178,Z2178⟩,⟨Z3210,(R (R Z7243 u44 44) u82 82),Z3210,Z3210⟩,Z4903⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29727 ok29727)
