import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s28760 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 945866977925742652) (lf 57349)) (node (lf 58827831894059) (lf 136347495432216) (lf 58827831894059) (lf 58827831894059)) (node (lf 22281027652) (lf 14497079391) (lf 22281027652) (lf 22281027652)) (node (lf 112434676557187077582258228) (lf 1099000918181838922) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1138699) (lf 1597464) (lf 1138699) (lf 1138699)) (node (lf 8929061900174174208146) (lf 123156980039726) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 136904298930391) (lf 1004413777510744084) (lf 136904298930391) (lf 136904298930391)) (node (lf 8255332443) (lf 118756383096840) (lf 8255332443) (lf 8255332443))) (node (node (lf 83417800140907063963435012) (lf 1080966176089964602) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 131955757547606) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990891) (lf 105014501408806) (lf 1990891) (lf 1990891)) (node (lf 1157563659344281824) (lf 9002902902068126203924) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 778255) (lf 1135006070465789968) (lf 778255) (lf 778255)) (node (lf 11806492703664705568800) (lf 900818887158333492) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15772246187) (lf 108858027065404) (lf 15772246187) (lf 15772246187)) (node (lf 3309875) (lf 972888581327110182) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1597575) (lf 3309933) (lf 118760812396612) (lf 1597575)) (node (lf 1417261) (lf 10469507100) (lf 1417261) (lf 1417261)) (node (lf 15034073288) (lf 1004403881100640264) (lf 15034073288) (lf 15034073288)) (node (lf 1135043461982748852) (lf 134155385634932) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 94568470102148) (lf 12080930868) (lf 94568470102148) (lf 94568470102148)) (node (lf 31339638464533) (lf 102266795671606) (lf 31339638464533) (lf 31339638464533)) (node (lf 16846119115) (lf 860280998322323492) (lf 16846119115) (lf 16846119115)) (node (lf 70926889492541) (lf 118756383490056) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 5838921751) (lf 1008919579315667022) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 9297969755648862617644) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 105014769844266) (lf 6778560549) (lf 6778560549)) (node (lf 3457291) (lf 6789167521225479897124) (lf 3457291) (lf 3457291))) (node (node (lf 2214830105) (lf 810733698323546136) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821732469624815622) (lf 1116992771199598646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194343) (lf 108864469516356) (lf 16175194343) (lf 16175194343)) (node (lf 3473729) (lf 97861098766386) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1220741) (lf 3375481) (lf 9003056051943247773766) (lf 1220741)) (node (lf 11745452199) (lf 6863008536317934354460) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020456222074355730) (lf 1044940126038065160) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 738665109706276872) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 14631067738) (lf 13892706439) (lf 13892706439)) (node (lf 828761849185206420) (lf 131953878499386) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 778331) (lf 1004418176631062564) (lf 778331) (lf 778331)) (node (lf 909407) (lf 7453250299084138692628) (lf 909407) (lf 909407))) (node (node (lf 6107144219) (lf 94560952975376) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 9150593961442522431532) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781959) (lf 1004418177570586674) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 828752498637864996) (lf 3375389) (lf 3375389))) (node (node (lf 1351843) (lf 16107044888) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 1117012562409111616) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194345) (lf 14966161476) (lf 16175194345) (lf 16175194345)) (node (lf 3195211) (lf 1044936275599523896) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 13355901063) (lf 13355901063)) (node (lf 32439284441139) (lf 100067101294636) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748167) (lf 860285395295158292) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283577) (lf 7748434226463977652232) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10403094675) (lf 963877534318641198) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669491) (lf 123158724870216) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272225) (lf 105014501015590) (lf 15101272225) (lf 15101272225)) (node (lf 8658067577) (lf 828743702544842772) (lf 8658067577) (lf 8658067577))) (node (node (lf 1279055281669775386) (lf 13422362640) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 95509714830349899919687724) (lf 819754092523339828) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 136904835899593) (lf 909828286174543928) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211559) (lf 8560199067492894195748) (lf 3211559) (lf 3211559))) (node (node (lf 8412526040113556504708) (lf 981883680853491736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7181393995) (lf 1008926169741606996) (lf 7181393995) (lf 7181393995)) (node (lf 16443662547) (lf 108858899685446) (lf 16443662547) (lf 16443662547)) (node (lf 3342675) (lf 972892980581646392) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 548869) (lf 3195235) (lf 1044950569250865212) (lf 548869)) (node (lf 90068884532266470469812234) (lf 1117005965339246616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893198023) (lf 666607518017028104) (lf 13893198023) (lf 13893198023)) (node (lf 139104933028083) (lf 1044950575089516626) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033517067) (lf 119859854393368) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579237) (lf 100067638165556) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159866687688) (lf 118760074805268) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980599027) (lf 118756383162376) (lf 16980599027) (lf 16980599027))) (node (node (lf 83418980840616371656237060) (lf 109964249595968) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737953542169) (lf 131956025983066) (lf 35737953542169) (lf 35737953542169)) (node (lf 1597603) (lf 860285396771553322) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 9002920916466635718676) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 981886979388424208) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 8043708256622689763380) (lf 680003) (lf 680003)) (node (lf 8389533805) (lf 122609103093820) (lf 8389533805) (lf 8389533805)) (node (lf 3506487) (lf 972878685990748202) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335443) (lf 3408241) (lf 1044950569250865220) (lf 1335443)) (node (lf 59927477723173) (lf 123155772080156) (lf 59927477723173) (lf 59927477723173)) (node (lf 16107962568) (lf 74773166587912) (lf 16107962568) (lf 16107962568)) (node (lf 8121147447) (lf 1099005865245966440) (lf 8121147447) (lf 8121147447))) (node (node (lf 11544002692) (lf 12483584058) (lf 11544002692) (lf 11544002692)) (node (lf 64325524299813) (lf 12214501430) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956382669815962) (lf 1004403882979688484) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619388) (lf 6789140490831622602772) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14429642887) (lf 1135020366734786638) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 900814488306450476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134155989721252) (lf 860288695843356722) (lf 134155989721252) (lf 134155989721252)) (node (lf 3490065) (lf 6789203550022498926628) (lf 3490065) (lf 3490065))) (node (node (lf 2214797329) (lf 11543085080) (lf 2214797329) (lf 2214797329)) (node (lf 113812943986823) (lf 900822184887844922) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943791) (lf 122609103093828) (lf 16040943791) (lf 16040943791)) (node (lf 3178821) (lf 1044932977064706098) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 3506553) (lf 9002956974950468698186) (lf 1543577607)) (node (lf 16040452263) (lf 837755298235498524) (lf 16040452263) (lf 16040452263)) (node (lf 1089988771729391762) (lf 122604674187272) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872528070710259515496) (lf 8560027915313891016712) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 149534722342920) (lf 15033983072) (lf 149534722342920) (lf 149534722342920)) (node (lf 1098977826827436180) (lf 13825065024) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827035) (lf 1044940127917113380) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 801722102096216084) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 5637341200) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860077) (lf 6715425586424339398702) (lf 68723570860077) (lf 68723570860077)) (node (lf 1908841) (lf 1044940128856637490) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 1044925280483246116) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 94562295316504) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 1117024657037197376) (lf 15638012103) (lf 15638012103)) (node (lf 17248952553) (lf 909835989198389318) (lf 17248952553) (lf 17248952553)) (node (lf 3342667) (lf 945857082321043512) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13745036271623) (lf 1597456) (lf 13745036271623) (lf 13745036271623)) (node (lf 92487031319406406334308386) (lf 11543412780) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 119311441649815) (lf 828743701672427540) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956185305) (lf 828737102790721544) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161207443) (lf 878304193998700596) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 13825114190) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 122606687125542) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 909808493555843092) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286299) (lf 16107044880) (lf 1286299) (lf 1286299)) (node (lf 532543) (lf 9297978767246163886132) (lf 532543) (lf 532543)) (node (lf 1080992019110461640) (lf 118759604609080) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244331) (lf 1098997067341004836) (lf 3244331) (lf 3244331))) (node (node (lf 10846928735012479320070) (lf 1135006070465789976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 9298167937122211463254) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315731) (lf 1004418179181199434) (lf 16846315731) (lf 16846315731)) (node (lf 3424599) (lf 1098997068683182136) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 134154915053628) (lf 1106053)) (node (lf 129205167038635) (lf 1008926169741606936) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893165199) (lf 1004392885984198664) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028021) (lf 122609640243282) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1400971) (lf 13087506460) (lf 1400971) (lf 1400971)) (node (lf 33538661834773) (lf 113261777895476) (lf 33538661834773) (lf 33538661834773)) (node (lf 136354476007624) (lf 1044916484390510612) (lf 136354476007624) (lf 136354476007624)) (node (lf 16846315739) (lf 7748524298456525225992) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771907383428) (lf 927851487487967304) (lf 85771907383428) (lf 85771907383428)) (node (lf 11511056563710617616408) (lf 138553498501216) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 7852597349) (lf 105014769516586) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 1044916484659019796) (lf 3318163) (lf 3318163))) (node (node (lf 1564827) (lf 136347495432208) (lf 1564827) (lf 1564827)) (node (lf 5704851525) (lf 9298122882434240004148) (lf 5704851525) (lf 5704851525)) (node (lf 110016824881924623630630956) (lf 14967046204) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3178813) (lf 891806189405896746) (lf 3178813) (lf 3178813)))) (node (node (node (lf 2483101701) (lf 3539313) (lf 127550597431364) (lf 2483101701)) (node (lf 11611234469) (lf 6715425576528734748700) (lf 11611234469) (lf 11611234469)) (node (lf 50033483997203) (lf 1004411577682149384) (lf 50033483997203) (lf 50033483997203)) (node (lf 16712130775) (lf 6789068426640514777096) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 548928) (lf 3154255887) (lf 3154255887)) (node (lf 101716973740181) (lf 136351656640566) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980385949) (lf 90166329376804) (lf 16980385949) (lf 16980385949)) (node (lf 17249050869) (lf 972867689397911572) (lf 17249050869) (lf 17249050869))) (node (node (lf 31337759285257) (lf 1008926176385433690) (lf 31337759285257) (lf 31337759285257)) (node (lf 855786745484361882) (lf 1135001672419377196) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047274535) (lf 105015306387506) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 8560090981101837107236) (lf 3293461) (lf 3293461))) (node (node (lf 6509830161) (lf 12482723864) (lf 6509830161) (lf 6509830161)) (node (lf 118211393151111) (lf 1116994970223018042) (lf 118211393151111) (lf 118211393151111)) (node (lf 8855513644349823500462) (lf 14497079364) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342661) (lf 9002920932959310135346) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 9003056054142271029322) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 1008892084880932892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 738671709124853780) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710125199416) (lf 6789167505832317108232) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1204243) (lf 16912769148) (lf 1204243) (lf 1204243)) (node (lf 31339772796951) (lf 15033172032) (lf 31339772796951) (lf 31339772796951)) (node (lf 193522637217886) (lf 1098983323445657636) (lf 193522637217886) (lf 193522637217886)) (node (lf 2056431) (lf 9002812830075578630164) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 810733698323546128) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311925) (lf 837765192497971246) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282196226605860044900) (lf 1099000916571226162) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522847) (lf 118758262210596) (lf 3522847) (lf 3522847))) (node (node (lf 10773348927598900822020) (lf 1135001672419213336) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14564270217) (lf 1135017065582329928) (lf 14564270217) (lf 14564270217)) (node (lf 7852679251) (lf 945864779774967878) (lf 7852679251) (lf 7852679251)) (node (lf 3359055) (lf 1098979471933341752) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9740205138888510980100) (lf 109964249595920) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100617462112403) (lf 136350985551916) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116164759) (lf 105013293121556) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812360888) (lf 972878683709046792) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7748434236364146507923) (lf 927848737836482614) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 138552290541646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925349) (lf 1004413778718703654) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 1098959680723976212) (lf 8657969217) (lf 8657969217))) (node (node (lf 1286293) (lf 1008900880973791248) (lf 1286293) (lf 1286293)) (node (lf 1564859) (lf 9297996781644673400884) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 105015709368376) (lf 1925227) (lf 1925227)) (node (lf 3391789) (lf 765703203366191142) (lf 3391789) (lf 3391789))) (node (node (lf 127005875364007) (lf 1008906378532012056) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982089117834) (lf 9298276037806919712880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528306159701) (lf 1044946171204288575) (lf 66528306159701) (lf 66528306159701)) (node (lf 3440987) (lf 115454224400444) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 118760543928388) (lf 1597573)) (node (lf 6862972516324592599178) (lf 95667980976156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16174932169) (lf 860280996443275272) (lf 16174932169) (lf 16174932169)) (node (lf 9298276040563618513076) (lf 127557845188703) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13624369291) (lf 11544059948) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412501) (lf 123157382692916) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825607806998102042) (lf 1098983322371915796) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846119099) (lf 972888579313844232) (lf 16846119099) (lf 16846119099))) (node (node (lf 98966516703364) (lf 113262784577614) (lf 98966516703364) (lf 98966516703364)) (node (lf 136351858475188) (lf 6715425585324827770924) (lf 136351858475188) (lf 136351858475188)) (node (lf 7315693637) (lf 909832139498405930) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 747687702123823140) (lf 3211529) (lf 3211529))) (node (node (lf 1826967) (lf 136347495596048) (lf 1826967) (lf 1826967)) (node (lf 47834058006599) (lf 9150422830154240180278) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584211023) (lf 14966161468) (lf 7584211023) (lf 7584211023)) (node (lf 3350935) (lf 118758665191466) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3277173) (lf 945864780647383110) (lf 4630814725)) (node (lf 61026049810471) (lf 810733700471226396) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222141603906) (lf 945830694914506760) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 8559955857719852957704) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 13826023502) (lf 5301985295) (lf 5301985295)) (node (lf 134702322573461) (lf 113262180548666) (lf 134702322573461) (lf 134702322573461)) (node (lf 138553499271324) (lf 909832139095752740) (lf 138553499271324) (lf 138553499271324)) (node (lf 1056879) (lf 747678906030800916) (lf 1056879) (lf 1056879))) (node (node (lf 10330428900450345598984) (lf 1117024662070427760) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227823600260169882) (lf 9298059827641410191404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257863) (lf 1004411580500721714) (lf 15638257863) (lf 15638257863)) (node (lf 3473689) (lf 7305739405685070168100) (lf 3473689) (lf 3473689))) (node (node (lf 303139) (lf 688152) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 1117005965339246656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657386792662171752) (lf 127550328922180) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3260743) (lf 1098976173398786098) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 127557845221480) (lf 13355786375)) (node (lf 16107552940) (lf 1008892084881096732) (lf 16107552940) (lf 16107552940)) (node (lf 1761367) (lf 1004393986301149204) (lf 1761367) (lf 1761367)) (node (lf 136905775456473) (lf 8560054936911655288840) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3422773267) (lf 1008913530458210348) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730989123407855638) (lf 113263120072776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585337444088922144) (lf 860285396503117862) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023647) (lf 7453313349478921994260) (lf 2023647) (lf 2023647))) (node (node (lf 33537051025429) (lf 12080021520) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810925) (lf 95663149285422) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282196226605860028488) (lf 101161445654584) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3260709) (lf 972886382169604132) (lf 3260709) (lf 3260709))) (node (node (lf 810742502000967812) (lf 98960341893144) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663051) (lf 1117005965339295822) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 122610043633734) (lf 7718199347) (lf 7718199347)) (node (lf 3195219) (lf 891813888537444408) (lf 3195219) (lf 3195219)))) (node (node (node (lf 109960357789828) (lf 123158389325840) (lf 109960357789828) (lf 109960357789828)) (node (lf 102816619585683) (lf 102266258800686) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571222) (lf 891794096455729172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854496202495295672) (lf 74771354583048) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 29139004497941) (lf 927843788759089210) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 16107044948) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 118758396649510) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 81371108769812) (lf 17249050849) (lf 17249050849))) (node (node (lf 221207) (lf 837768490630152208) (lf 221207) (lf 221207)) (node (lf 11806208975238779568160) (lf 1008905279020466228) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943819) (lf 12818350140) (lf 16040943819) (lf 16040943819)) (node (lf 3162419) (lf 91266713354278) (lf 3162419) (lf 3162419))) (node (node (lf 1035923583015338118) (lf 5637668888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315480645) (lf 105014501302310) (lf 7315480645) (lf 7315480645)) (node (lf 66528305913909) (lf 111063493083210) (lf 66528305913909) (lf 66528305913909)) (node (lf 3375457) (lf 134148203774012) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 118760812396604) (lf 90117)) (node (lf 90067113590792198824411146) (lf 109956800512024) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 127556167467103) (lf 1695823) (lf 1695823)) (node (lf 112434528969722038816768052) (lf 118761350226002) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 2885804043) (lf 107214061027352) (lf 2885804043) (lf 2885804043)) (node (lf 8929061901273685835922) (lf 131953073193006) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136903762043081) (lf 945860935041040404) (lf 136903762043081) (lf 136903762043081)) (node (lf 8255332411) (lf 1044909887320457224) (lf 8255332411) (lf 8255332411))) (node (node (lf 83418980840616371656237074) (lf 1080971125435793466) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737953558553) (lf 136353804124246) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925315) (lf 122606687453222) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 972888580119150612) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614215221262) (lf 100059853537296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 8265042163909842763828) (lf 565315) (lf 565315)) (node (lf 1126030764498567338) (lf 122608834625596) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3326259) (lf 8560199068592405823526) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1204363) (lf 3342701) (lf 1044946171204288580) (lf 1204363)) (node (lf 33538124898341) (lf 109961632350236) (lf 33538124898341) (lf 33538124898341)) (node (lf 16107815112) (lf 105012487749640) (lf 16107815112) (lf 16107815112)) (node (lf 2023543) (lf 127556167499880) (lf 2023543) (lf 2023543))) (node (node (lf 10470113412) (lf 13087703092) (lf 10470113412) (lf 10470113412)) (node (lf 64325255864357) (lf 12214337590) (lf 64325255864357) (lf 64325255864357)) (node (lf 14698504347) (lf 860285396368900132) (lf 14698504347) (lf 14698504347)) (node (lf 68727329366077) (lf 1044909887589253128) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159251) (lf 1080977171206242382) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 837764092986343468) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443580645) (lf 93465736896554) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 765702101170208804) (lf 3375377) (lf 3375377))) (node (node (lf 2214830097) (lf 85766202163224) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 8265069186607118663734) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194319) (lf 108858027065412) (lf 16175194319) (lf 16175194319)) (node (lf 3506497) (lf 118759201669170) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1351813) (lf 3408249) (lf 972892981789605962) (lf 1351813)) (node (lf 11745452175) (lf 9150404801462079504412) (lf 11745452175) (lf 11745452175)) (node (lf 120410953375891) (lf 1044909887320743944) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440295481) (lf 738665110243147784) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13892968591) (lf 14631329882) (lf 13892968591) (lf 13892968591)) (node (lf 1098979476296319140) (lf 136351925076026) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 778327) (lf 118760074936356) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 9002776801278559600660) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644179) (lf 98959536357392) (lf 3959644179) (lf 3959644179)) (node (lf 33539064504365) (lf 9298167914032467279916) (lf 33539064504365) (lf 33539064504365)) (node (lf 16577781927) (lf 118760075051058) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 9002839860469435924516) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 16643981336) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 1080987063388209216) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194345) (lf 134153237332036) (lf 16175194345) (lf 16175194345)) (node (lf 3244363) (lf 101162318004280) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 13356032135) (lf 13356032135)) (node (lf 63225878470707) (lf 102266124582956) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804250415315) (lf 801722103908155412) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641238745) (lf 972875385174114312) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013707411) (lf 981891932828155950) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 131954818023496) (lf 101717107859607) (lf 101717107859607)) (node (lf 843877) (lf 122606687060006) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 9002839851673342902292) (lf 8658067569) (lf 8658067569))) (node (node (lf 1279055281669775380) (lf 688144) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 95509714816837451367415836) (lf 819754093865517108) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 136905372803273) (lf 945860937456959544) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309863) (lf 972892979239469092) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 1008905279020367896) (lf 1368103) (lf 1368103)) (node (lf 6107521035) (lf 1135030259721961556) (lf 6107521035) (lf 6107521035)) (node (lf 16443662515) (lf 122608834936902) (lf 16443662515) (lf 16443662515)) (node (lf 3424597) (lf 9002956965054864048184) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155655) (lf 3228003) (lf 1098993765584617532) (lf 155655)) (node (lf 90068884532267569981440010) (lf 123151745450008) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 1004384089891045384) (lf 16040714443) (lf 16040714443)) (node (lf 136905641320629) (lf 1044950569250971730) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9814001136677396004875) (lf 123158389325848) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 31339638579221) (lf 102266661453876) (lf 31339638579221) (lf 31339638579221)) (node (lf 136354476007638) (lf 118757188689940) (lf 136354476007638) (lf 136354476007638)) (node (lf 16980599019) (lf 1044909887320522760) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516339626131) (lf 113260637044800) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023605) (lf 136354072559706) (lf 66524816023605) (lf 66524816023605)) (node (lf 8929278100447367282850) (lf 860288695306485802) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3252619) (lf 972892978165727252) (lf 3252619) (lf 3252619))) (node (node (lf 1826977) (lf 1135009369000722448) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 1008905279020630068) (lf 1630403) (lf 1630403)) (node (lf 68727060930605) (lf 115461539381308) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277113) (lf 828755797172748330) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 127557845188676) (lf 7158066364012550996100)) (node (lf 1351139264859291684) (lf 131951865233436) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1728595) (lf 122604673859592) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 134153237332076) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 13087752250) (lf 1171471) (lf 1171471)) (node (lf 64325524299797) (lf 117659958689846) (lf 64325524299797) (lf 64325524299797)) (node (lf 16980386011) (lf 105014366797860) (lf 16980386011) (lf 16980386011)) (node (lf 14020102025499227553852) (lf 738671706776043540) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14429905047) (lf 131954482479188) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 927836086473326636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892455) (lf 1004403883919212594) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 801730897652367396) (lf 3522833) (lf 3522833))) (node (node (lf 4362346521) (lf 11677319192) (lf 4362346521) (lf 4362346521)) (node (lf 127008023060679) (lf 102260219052090) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911055) (lf 115461539381316) (lf 16040911055) (lf 16040911055)) (node (lf 3195205) (lf 1098976173398458418) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 3539321) (lf 1044953874362597450) (lf 2617319431)) (node (lf 16040452239) (lf 9297996768450533867548) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970752647314) (lf 1098983321566609416) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259515448) (lf 738665112927502344) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 149535729000462) (lf 16107724912) (lf 149535729000462) (lf 149535729000462)) (node (lf 1098979476296204436) (lf 688192) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827031) (lf 1044925280483532836) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 7748434233061047418900) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 123151744958480) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 810743596075876398) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642343) (lf 105015306715186) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359007) (lf 1098968476816998436) (lf 3359007) (lf 3359007))) (node (node (lf 10773132750418740527108) (lf 927836086473162776) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490512009) (lf 1135043453861691456) (lf 13490512009) (lf 13490512009)) (node (lf 1974505) (lf 909835982755938374) (lf 1974505) (lf 1974505)) (node (lf 3391821) (lf 118759604387896) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13745036271621) (lf 107214061027344) (lf 13745036271621) (lf 13745036271621)) (node (lf 92487031301390908245950482) (lf 117659287601196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804250415255) (lf 1004403881905946644) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956054201) (lf 7305739390291907379208) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013756563) (lf 900827139937992756) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 123159127523406) (lf 135801968418983) (lf 135801968418983)) (node (lf 942187) (lf 891817740720455718) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 118757188403220) (lf 8658034785) (lf 8658034785))) (node (node (lf 10805813397) (lf 16643981328) (lf 10805813397) (lf 10805813397)) (node (lf 516155) (lf 837768491032854580) (lf 516155) (lf 516155)) (node (lf 1117020816129425608) (lf 122610043519032) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260715) (lf 1044925280752042020) (lf 3260715) (lf 3260715))) (node (node (lf 10847144907794593103878) (lf 837769590141796376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314800843) (lf 9150593986731289870426) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315699) (lf 118760813355082) (lf 16846315699) (lf 16846315699)) (node (lf 3490135) (lf 1044936275868319800) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 127550597431356) (lf 1138821)) (node (lf 129204227498123) (lf 1117015860944044056) (lf 129204227498123) (lf 129204227498123)) (node (lf 16040714383) (lf 860278797419986952) (lf 16040714383) (lf 16040714383)) (node (lf 136905641205941) (lf 1098993770618060882) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1663115) (lf 878301993364799516) (lf 1663115) (lf 1663115)) (node (lf 64325524299827) (lf 12080283700) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 105013293449236) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 972886380290555912) (lf 16846315707) (lf 16846315707))) (node (node (lf 98966516703378) (lf 963880284506996808) (lf 98966516703378) (lf 98966516703378)) (node (lf 136901614297269) (lf 136355548954736) (lf 136901614297269) (lf 136901614297269)) (node (lf 7047258181) (lf 93464864260138) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 9003056024455457079316) (lf 3326211) (lf 3326211))) (node (node (lf 1826971) (lf 138546787123216) (lf 1826971) (lf 1826971)) (node (lf 6778691653) (lf 9298239976024551850036) (lf 6778691653) (lf 6778691653)) (node (lf 1957999) (lf 127556167467068) (lf 1957999) (lf 1957999)) (node (lf 3277117) (lf 1044928579018194986) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630585349) (lf 3424627) (lf 1099005860212703300) (lf 4630585349)) (node (lf 1417381) (lf 6862999529118679597084) (lf 1417381) (lf 1417381)) (node (lf 63227623530515) (lf 909832137216704520) (lf 63227623530515) (lf 63227623530515)) (node (lf 16712130743) (lf 666607515668217864) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 1597504) (lf 5301739535) (lf 5301739535)) (node (lf 134702591025331) (lf 138550679928886) (lf 134702591025331) (lf 134702591025331)) (node (lf 16913268954) (lf 122606552907812) (lf 16913268954) (lf 16913268954)) (node (lf 140754468946164) (lf 8560027921910960783380) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10330320810210796666888) (lf 1080983770423492698) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1126004372998078634) (lf 900814489111822380) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6912794663) (lf 97862910771250) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 9002812838871671652388) (lf 3326229) (lf 3326229))) (node (node (lf 6510092321) (lf 524312) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489772093634) (lf 109956800512064) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1974385) (lf 14496292932) (lf 1974385) (lf 1974385)) (node (lf 3162439) (lf 9002956961756329164850) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 118761349546066) (lf 9597689991)) (node (lf 16174669997) (lf 1116978477548437532) (lf 16174669997) (lf 16174669997)) (node (lf 64327135158293) (lf 1004392886789505044) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554793) (lf 765686707470549000) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1812111379) (lf 16913031292) (lf 1812111379) (lf 1812111379)) (node (lf 31339772698647) (lf 16107044928) (lf 31339772698647) (lf 31339772698647)) (node (lf 193520556818464) (lf 1098968476817285156) (lf 193520556818464) (lf 193520556818464)) (node (lf 2056415) (lf 828743699323617300) (lf 2056415) (lf 2056415))) (node (node (lf 14698373275) (lf 85766202163216) (lf 14698373275) (lf 14698373275)) (node (lf 35738221912093) (lf 837765193840148526) (lf 35738221912093) (lf 35738221912093)) (node (lf 13282160193960349040712) (lf 105015708975160) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178789) (lf 1044925280483311652) (lf 3178789) (lf 3178789))) (node (node (lf 88255274414894044026257412) (lf 927837185984806936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15638012041) (lf 8265105225299742343240) (lf 15638012041) (lf 15638012041)) (node (lf 7852679219) (lf 1004418178912763974) (lf 7852679219) (lf 7852679219)) (node (lf 3408207) (lf 7453376419664914595896) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9740205143286557491204) (lf 113260637044752) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 133602945179827) (lf 138550008840236) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804116066455) (lf 81370236354580) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812229816) (lf 8560117987306438590472) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1220629) (lf 981891933365026870) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 14362001492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990885) (lf 945860936248999974) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 891794094777991188) (lf 8657838145) (lf 8657838145))) (node (node (lf 270359) (lf 1116987273641295888) (lf 270359) (lf 270359)) (node (lf 1564855) (lf 900818886352961588) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 101162318291000) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 828753594928267302) (lf 3359023) (lf 3359023))) (node (node (lf 127005875298439) (lf 1116992771199516696) (lf 127005875298439) (lf 127005875298439)) (node (lf 1053955576127045770) (lf 105012488036360) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727329415253) (lf 1044946177043005514) (lf 68727329415253) (lf 68727329415253)) (node (lf 3490139) (lf 14496071740) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 1044943972181000260) (lf 1138823)) (node (lf 8633859947400709554314) (lf 98966515908636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16175079631) (lf 860285394489851912) (lf 16175079631) (lf 16175079631)) (node (lf 1135043461982863540) (lf 14497079404) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 13624500363) (lf 13087637548) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286629) (lf 131953475846196) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569931) (lf 1099000914557960212) (lf 14698569931) (lf 14698569931)) (node (lf 9298289549712696230074) (lf 8560199052099731406856) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 963883583041880142) (lf 1237015) (lf 1237015)) (node (lf 136351858475188) (lf 6862999537914772619308) (lf 136351858475188) (lf 136351858475188)) (node (lf 7315693605) (lf 945860936517435434) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 747687702660694052) (lf 3260681) (lf 3260681))) (node (node (lf 1564815) (lf 138546787287056) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768226848834) (lf 9297996782744185028662) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584210991) (lf 134153237332028) (lf 7584210991) (lf 7584210991)) (node (lf 3375425) (lf 828760191998033970) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122437) (lf 3309941) (lf 1044953874094161990) (lf 1122437)) (node (lf 11142112669538808283150) (lf 8264952078723155656732) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102157552558725185994768402) (lf 1004418174752014344) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 9002677715489687502856) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 1597524) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025317) (lf 12482936890) (lf 134702591025317) (lf 134702591025317)) (node (lf 16913219740) (lf 909817291058266148) (lf 16913219740) (lf 16913219740)) (node (lf 1056863) (lf 972868788909555732) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345582600) (lf 1135039058432458864) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35738222026805) (lf 8265069181109560524844) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638257831) (lf 909832140035276850) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 7453313358275015016484) (lf 3490073) (lf 3490073))) (node (node (lf 319523) (lf 14362001432) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 119852807913536) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657395039200723052) (lf 127558314950724) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293511) (lf 101159633649720) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 1099005860212736104) (lf 11208351879)) (node (lf 1966254) (lf 1080949679992766492) (lf 1966254) (lf 1966254)) (node (lf 12617996332616565440534) (lf 860280997248581652) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775325369) (lf 765686710691774472) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5570453523) (lf 878301994572759086) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 13422461000) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843417) (lf 1004400584578973734) (lf 1843417) (lf 1843417)) (node (lf 2023615) (lf 7748461254658811691028) (lf 2023615) (lf 2023615))) (node (node (lf 33537319477269) (lf 12214255632) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570810909) (lf 8265069182209072152622) (lf 68723570810909) (lf 68723570810909)) (node (lf 136905372803303) (lf 122607895085112) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309861) (lf 8560181053094384680996) (lf 3309861) (lf 3309861))) (node (node (lf 1026919682631049378) (lf 927840484519739416) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 6107553867) (lf 8265105228598277226574) (lf 6107553867) (lf 6107553867)) (node (lf 111830139851395719213236274) (lf 1044943978019749958) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3227987) (lf 9002902921859335503928) (lf 3227987) (lf 3227987)))) (node (node (node (lf 109960357789828) (lf 131952334995472) (lf 109960357789828) (lf 109960357789828)) (node (lf 6863008549520194945170) (lf 11677466670) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061472918) (lf 1004411578487455764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 891787497708158984) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 927848738104918074) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 16643981396) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 122610043371558) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 1098959680724041748) (lf 17249018097) (lf 17249018097))) (node (node (lf 221199) (lf 98960341893136) (lf 221199) (lf 221199)) (node (lf 11806492703664705601592) (lf 1080962874132135988) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943787) (lf 6375899196) (lf 16040943787) (lf 16040943787)) (node (lf 3195187) (lf 118758396428326) (lf 3195187) (lf 3195187))) (node (node (lf 1035927981061849222) (lf 119852807749656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 182526178574404) (lf 105014769737770) (lf 182526178574404) (lf 182526178574404)) (node (lf 68727329169461) (lf 111057922941002) (lf 68727329169461) (lf 68727329169461)) (node (lf 3408225) (lf 118760543928380) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 1044946171204288572) (lf 155653)) (node (lf 90068884532267570048622626) (lf 113255335444504) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12322920488879339945998) (lf 12818677855) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 112434676543674628493180980) (lf 118761349439570) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5033287691) (lf 107214866432024) (lf 5033287691) (lf 5033287691)) (node (lf 1482805) (lf 136351119769646) (lf 1482805) (lf 1482805)) (node (lf 136904298930377) (lf 945837291984273428) (lf 136904298930377) (lf 136904298930377)) (node (lf 8255266907) (lf 74774038937608) (lf 8255266907) (lf 8255266907))) (node (node (lf 83418980840614172431630340) (lf 1116999922454822970) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524816023607) (lf 138552827412566) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990851) (lf 1098983323579875366) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 8560199058696801173524) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 1116992771199516688) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 8855337974269622157364) (lf 581699) (lf 581699)) (node (lf 7584194667) (lf 111063492804668) (lf 7584194667) (lf 7584194667)) (node (lf 3359031) (lf 118758396756006) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3285391) (lf 1098989367538040900) (lf 1335435)) (node (lf 59926403964965) (lf 113260167282716) (lf 59926403964965) (lf 59926403964965)) (node (lf 16107962574) (lf 122604673794056) (lf 16107962574) (lf 16107962574)) (node (lf 8121147495) (lf 127550597431391) (lf 8121147495) (lf 8121147495))) (node (node (lf 11543855236) (lf 12215148598) (lf 11543855236) (lf 11543855236)) (node (lf 64325255864341) (lf 109963377180726) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855819) (lf 1004400584444756004) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619436) (lf 9003056017858387312648) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14429642899) (lf 1080977173353726030) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487963) (lf 837764094328520748) (lf 33539064487963) (lf 33539064487963)) (node (lf 15638241445) (lf 1098983323848310826) (lf 15638241445) (lf 15638241445)) (node (lf 3440913) (lf 972870989006585892) (lf 3440913) (lf 3440913))) (node (node (lf 4362346525) (lf 1008892084880637976) (lf 4362346525) (lf 4362346525)) (node (lf 118211393167559) (lf 8265123229802647207990) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194287) (lf 122608834625604) (lf 16175194287) (lf 16175194287)) (node (lf 3522881) (lf 1044932977064640562) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 8560235117180634153034) (lf 11074183301)) (node (lf 16040452267) (lf 837755296893321244) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970954113218) (lf 105012488142856) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077753) (lf 7305649318299359805448) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 927837190347636870) (lf 15033720928) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1098979476296319124) (lf 138550948364346) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778319) (lf 118758262431780) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 6789203541226405904404) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 100059182202896) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 9150666019036560490540) (lf 33539064504349) (lf 33539064504349)) (node (lf 15503777959) (lf 118759201955890) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 90164517371940) (lf 3473693) (lf 3473693))) (node (node (lf 1400995) (lf 16912449560) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 1117015860944044096) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974511) (lf 134148203995204) (lf 1974511) (lf 1974511)) (node (lf 3260747) (lf 1098979471933276216) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 63225878437907) (lf 11543248940) (lf 63225878437907) (lf 63225878437907)) (node (lf 119311441748119) (lf 1004400583371014164) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641238713) (lf 9002812823478508863496) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161191059) (lf 1008913530592428078) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 136352864600136) (lf 135802102669479) (lf 135802102669479)) (node (lf 876645) (lf 105014501081126) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 81368424349716) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361557) (lf 14630469648) (lf 10537361557) (lf 10537361557)) (node (lf 95509714830349899516968988) (lf 8264961099116549947444) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9150666052579048063176) (lf 1004418177973239864) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162411) (lf 1044953871812460580) (lf 3162411) (lf 3162411))) (node (node (lf 30239724199943) (lf 1080962874132037656) (lf 30239724199943) (lf 30239724199943)) (node (lf 7181262859) (lf 8265123247394833252438) (lf 7181262859) (lf 7181262859)) (node (lf 16577880275) (lf 1099000917913403462) (lf 16577880275) (lf 16577880275)) (node (lf 3359063) (lf 1044953873154637880) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155659) (lf 3260771) (lf 127557845188668) (lf 155659)) (node (lf 102816082665643) (lf 136347495596056) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893197967) (lf 860277697908342792) (lf 13893197967) (lf 13893197967)) (node (lf 139104664576181) (lf 115461539594322) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1171595) (lf 131954482479128) (lf 1171595) (lf 1171595)) (node (lf 64325255864371) (lf 12080119860) (lf 64325255864371) (lf 64325255864371)) (node (lf 136354006221000) (lf 122610043224084) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980599003) (lf 74774039003144) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516339626117) (lf 5637693504) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279119897) (lf 131956428636256) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876069) (lf 105014769451050) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 118757188796436) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 5637668880) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 1080962874132299828) (lf 1663171) (lf 1663171)) (node (lf 7584194605) (lf 122609640030268) (lf 7584194605) (lf 7584194605)) (node (lf 3359035) (lf 118758664798250) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3482023) (lf 14496399428) (lf 1089541)) (node (lf 11611234469) (lf 136349911810076) (lf 11611234469) (lf 11611234469)) (node (lf 50033618231379) (lf 891817738707189768) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 134148204101727) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973579) (lf 524323) (lf 1140973579) (lf 1140973579)) (node (lf 64324987297813) (lf 123157516910646) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101288605) (lf 122606552842276) (lf 15101288605) (lf 15101288605)) (node (lf 14020102025498824900668) (lf 738671707312914452) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 963870385950048390) (lf 1008923977362178134) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109995) (lf 1008900880973955116) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986815079) (lf 105015306321970) (lf 7986815079) (lf 7986815079)) (node (lf 3522835) (lf 801730898189238308) (lf 3522835) (lf 3522835))) (node (node (lf 6509830169) (lf 12080021528) (lf 6509830169) (lf 6509830169)) (node (lf 118210990497927) (lf 1135009369000771642) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911023) (lf 115455096930372) (lf 16040911023) (lf 16040911023)) (node (lf 3260741) (lf 9002902918560800620594) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 118760812675146) (lf 4764803079)) (node (lf 131403384971431) (lf 900805692213428252) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 1099000913752653832) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872496543863466164280) (lf 6789149491433807593480) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1224996691971784712) (lf 16644333688) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1499191) (lf 14362001472) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 105014367191076) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 972875385979420692) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 136347495104528) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977645) (lf 8264952088618760306734) (lf 35738221977645) (lf 35738221977645)) (node (lf 66528037642341) (lf 122607492759602) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473695) (lf 891802890871013412) (lf 3473695) (lf 3473695))) (node (node (lf 10773348927599370608674) (lf 1008900880973791256) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 128107668906183) (lf 927851480038883400) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105585) (lf 1004413780866187334) (lf 2105585) (lf 2105585)) (node (lf 3457357) (lf 1044936275599589432) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133315338245) (lf 107214597963792) (lf 40133315338245) (lf 40133315338245)) (node (lf 92487031319405306755432466) (lf 123156845821996) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116164807) (lf 105013293056020) (lf 135804116164807) (lf 135804116164807)) (node (lf 136904835801273) (lf 7453313342881852227592) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161240211) (lf 878304194132918326) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418967) (lf 131955220676686) (lf 135801968418967) (lf 135801968418967)) (node (lf 106994141370981130044981282) (lf 1004411579695415334) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 1044916484390223892) (lf 8658034753) (lf 8658034753))) (node (node (lf 10805813397) (lf 16912449552) (lf 10805813397) (lf 10805813397)) (node (lf 516151) (lf 7379535397975390371892) (lf 516151) (lf 516151)) (node (lf 1117024664621465800) (lf 1044940129259290680) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3309867) (lf 1098968476817391652) (lf 3309867) (lf 3309867))) (node (node (lf 10847144912192639614982) (lf 100059853537304) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206509461643) (lf 9150666047623862812768) (lf 129206509461643) (lf 129206509461643)) (node (lf 16309182643) (lf 118760812568650) (lf 16309182643) (lf 16309182643)) (node (lf 3359067) (lf 9003056044246666379320) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1099005860212703292) (lf 1204357)) (node (lf 129205167055019) (lf 1117024657037197336) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 747672311309844488) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664461493) (lf 1098993765584724050) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11476787339) (lf 900827138327379996) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 117659824472116) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696389844703002650) (lf 81371108990996) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16846250203) (lf 891787500258377736) (lf 16846250203) (lf 16846250203))) (node (node (lf 98966046916740) (lf 1008916280780783688) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416630964) (lf 138554572243056) (lf 12416630964) (lf 12416630964)) (node (lf 7047258149) (lf 122606955561002) (lf 7047258149) (lf 7047258149)) (node (lf 3482023) (lf 1098959680724369428) (lf 3482023) (lf 3482023))) (node (node (lf 1237135) (lf 109956800512016) (lf 1237135) (lf 1237135)) (node (lf 97926681115941660810297348) (lf 837769590544482358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584211051) (lf 12818677820) (lf 7584211051) (lf 7584211051)) (node (lf 3309885) (lf 8560181056392919564330) (lf 3309885) (lf 3309885)))) (node (node (node (lf 2483200005) (lf 3178869) (lf 134148204101700) (lf 2483200005)) (node (lf 1433647) (lf 810733699129049116) (lf 1433647) (lf 1433647)) (node (lf 63227757748243) (lf 909801897895477256) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880279) (lf 666607516205088776) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154239499) (lf 13423370312) (lf 3154239499) (lf 3154239499)) (node (lf 99517816152213) (lf 12482773050) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034171548) (lf 891817740586237988) (lf 15034171548) (lf 15034171548)) (node (lf 1056891) (lf 738671709997269012) (lf 1056891) (lf 1056891))) (node (node (lf 10330428900450345598996) (lf 1080987068958376032) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126004372998078618) (lf 8265042159511796252716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040927463) (lf 122607492431922) (lf 16040927463) (lf 16040927463)) (node (lf 3375385) (lf 828752495416639524) (lf 3375385) (lf 3375385))) (node (node (lf 15100813469) (lf 13422362648) (lf 15100813469) (lf 15100813469)) (node (lf 7896134315035445444742) (lf 1135017065582231616) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856946281) (lf 14967046212) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211591) (lf 1098997068280528946) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 3441021) (lf 1098997070428012626) (lf 10134560903)) (node (lf 1425580) (lf 1134992876326354972) (lf 1425580) (lf 1425580)) (node (lf 64327135043605) (lf 860278798225293332) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554777) (lf 765686708007419912) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3422724115) (lf 927836092177694764) (lf 3422724115) (lf 3422724115)) (node (lf 30239992635415) (lf 16643981376) (lf 30239992635415) (lf 30239992635415)) (node (lf 1585337444088922144) (lf 1099000915631702052) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056383) (lf 828743699860488212) (lf 2056383) (lf 2056383))) (node (node (lf 8043618171440365453450) (lf 85767544340496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311917) (lf 9150422825756193669166) (lf 68723839311917) (lf 68723839311917)) (node (lf 13282196222757368004680) (lf 122607895019576) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195173) (lf 90167201792036) (lf 3195173) (lf 3195173))) (node (node (lf 99517413499013) (lf 819754091852234776) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906121) (lf 8265123239698251857992) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986896947) (lf 118760544919622) (lf 7986896947) (lf 7986896947)) (node (lf 3490127) (lf 972886383511781432) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9195012228) (lf 117660831105040) (lf 9195012228) (lf 9195012228)) (node (lf 102816485367955) (lf 98967723868206) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798002144061571270) (lf 122605479165972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9187586568371679461560) (lf 828737105475076104) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15944596496403) (lf 1008913531129298998) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925142) (lf 14630469716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876163) (lf 1004418176765280294) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 118757188468756) (lf 17249050873) (lf 17249050873))) (node (node (lf 270351) (lf 810743593928343568) (lf 270351) (lf 270351)) (node (lf 1564847) (lf 927840484519837748) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 1098983324787834936) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 972878685722312742) (lf 3457327) (lf 3457327))) (node (node (lf 819750800901554310) (lf 102258876825624) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053962173196812426) (lf 105013293342740) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727597867093) (lf 1044946171204460618) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539291) (lf 127550328700988) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 108858899480644) (lf 1204359)) (node (lf 8633913990596238000266) (lf 100066027552796) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16175079625) (lf 801715506838388744) (lf 16175079625) (lf 16175079625)) (node (lf 1117027414004498612) (lf 14496399455) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11611119755) (lf 11678277678) (lf 11611119755) (lf 11611119755)) (node (lf 33538930286613) (lf 136351522422836) (lf 33538930286613) (lf 33538930286613)) (node (lf 16846119123) (lf 860278799299035172) (lf 16846119123) (lf 16846119123)) (node (lf 2072701) (lf 972892977360420872) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 981897979403911246) (lf 3691192343) (lf 3691192343)) (node (lf 16644513974) (lf 810742495222071340) (lf 16644513974) (lf 16644513974)) (node (lf 7852564549) (lf 118760074985514) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 972868789983297572) (lf 3293449) (lf 3293449))) (node (node (lf 1826959) (lf 1008926169741606928) (lf 1826959) (lf 1826959)) (node (lf 98530627489893313900199942) (lf 100061195796534) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449731119) (lf 134148203995196) (lf 7449731119) (lf 7449731119)) (node (lf 3408193) (lf 972878686527619122) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3342709) (lf 118760544239686) (lf 10000343173)) (node (lf 11142328850567594852366) (lf 8855247889082935050268) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438002440724053245970) (lf 118756383383560) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 6272631650169745866760) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 14362632278) (lf 13892706443) (lf 13892706443)) (node (lf 134702591025301) (lf 119859250413626) (lf 134702591025301) (lf 134702591025301)) (node (lf 16913268892) (lf 945860936114782244) (lf 16913268892) (lf 16913268892)) (node (lf 1007727) (lf 9002758786880050085908) (lf 1007727) (lf 1007727))) (node (node (lf 1946378251) (lf 85763786211344) (lf 1946378251) (lf 1946378251)) (node (lf 35738222026797) (lf 9150512896649229615148) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040911047) (lf 1004413779524010034) (lf 16040911047) (lf 16040911047)) (node (lf 3522841) (lf 7748461263454904713252) (lf 3522841) (lf 3522841))) (node (node (lf 352291) (lf 14630469656) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 136347495596096) (lf 1646665) (lf 1646665)) (node (lf 1657395039200723048) (lf 12818677828) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342663) (lf 909828284765143096) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 1966252) (lf 1116978477548601372) (lf 1966252) (lf 1966252)) (node (lf 12618104422856248672278) (lf 765693306889125908) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956283625) (lf 6789203534629336137736) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 82814444134824463330082835) (lf 878304193596047406) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107957927) (lf 117661166649416) (lf 101717107957927) (lf 101717107957927)) (node (lf 2105569) (lf 860288695038050342) (lf 2105569) (lf 2105569)) (node (lf 1958079) (lf 972878684514353172) (lf 1958079) (lf 1958079))) (node (node (lf 1279039888305635348) (lf 12482723856) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 68723570745373) (lf 9150512897748741242926) (lf 68723570745373) (lf 68723570745373)) (node (lf 136904835915977) (lf 1004411580903374904) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326245) (lf 7748542328248197529636) (lf 3326245) (lf 3326245))) (node (node (lf 1026915284114751620) (lf 98961684070424) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7181295691) (lf 9150593980134220103758) (lf 7181295691) (lf 7181295691)) (node (lf 16577896691) (lf 1044943972181205062) (lf 16577896691) (lf 16577896691)) (node (lf 3277139) (lf 972888582535069752) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13422895238) (lf 131954482479120) (lf 13422895238) (lf 13422895238)) (node (lf 8929061901273753084066) (lf 109962840309806) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798001593970114710) (lf 909832138022010900) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 909801896486076424) (lf 8389615707) (lf 8389615707))) (node (node (lf 46732801155093) (lf 963877535123947578) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558581) (lf 16912449620) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892547) (lf 1044940128051331110) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 972886381095862292) (lf 17249018081) (lf 17249018081))) (node (node (lf 516123) (lf 98961684070416) (lf 516123) (lf 516123)) (node (lf 96718788228421268288241696) (lf 1116991671687970868) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250187) (lf 14965833788) (lf 16846250187) (lf 16846250187)) (node (lf 3227955) (lf 1044926379994939430) (lf 3227955) (lf 3227955))) (node (node (lf 8486322024707295297670) (lf 123151745286168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 22280749124) (lf 12818571332) (lf 22280749124) (lf 22280749124)) (node (lf 112434676557187077582389332) (lf 1098989372571549770) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3440993) (lf 1044943972181000252) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3162467) (lf 118761349333052) (lf 286725)) (node (lf 90068884478223274941366282) (lf 1008919572671741976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322920488879339913230) (lf 860268901815189512) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 112434676557187076642734132) (lf 122610043732050) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 2885902347) (lf 113262784528408) (lf 2885902347) (lf 2885902347)) (node (lf 33538930286643) (lf 138550143057966) (lf 33538930286643) (lf 33538930286643)) (node (lf 1117015867454570696) (lf 1004418175557320724) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8255135803) (lf 1098953083654209544) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980840616371454885892) (lf 1135014320964337722) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279136281) (lf 123159932829786) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990819) (lf 1099000915765919782) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 909808495837659156) (lf 3195139) (lf 3195139))) (node (node (lf 1319063) (lf 102258876825616) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 9298059832039456702516) (lf 614467) (lf 614467)) (node (lf 7584194661) (lf 111057050353724) (lf 7584194661) (lf 7584194661)) (node (lf 3424567) (lf 828755793951522858) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3375473) (lf 118761349333060) (lf 1597579)) (node (lf 59927477723179) (lf 10469670940) (lf 59927477723179) (lf 59927477723179)) (node (lf 131956429406408) (lf 105012487815176) (lf 131956429406408) (lf 131956429406408)) (node (lf 8121147479) (lf 127558314983528) (lf 8121147479) (lf 8121147479))) (node (node (lf 11544002698) (lf 13087719478) (lf 11544002698) (lf 11544002698)) (node (lf 33538661720085) (lf 113261912113206) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003407855771) (lf 860288694903832612) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658419772) (lf 6567779561946705330196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159239) (lf 1117005968225271886) (lf 12282159239) (lf 12282159239)) (node (lf 33539064422427) (lf 9297996777246626889772) (lf 33539064422427) (lf 33539064422427)) (node (lf 16443547813) (lf 1099000916034355242) (lf 16443547813) (lf 16443547813)) (node (lf 3457297) (lf 8560054952304818077732) (lf 3457297) (lf 3457297))) (node (node (lf 6509830173) (lf 1116978477548142616) (lf 6509830173) (lf 6509830173)) (node (lf 127007486189767) (lf 9150593966940080570422) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943823) (lf 111057050353732) (lf 16040943823) (lf 16040943823)) (node (lf 3547567) (lf 1098976173398392882) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3449251) (lf 945866979670638666) (lf 1105927)) (node (lf 11745419407) (lf 7379535384781250838556) (lf 11745419407) (lf 11745419407)) (node (lf 981902380672499858) (lf 74774039224328) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 70926621024313) (lf 972867688592605192) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1224996691971784712) (lf 15033172035) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9002839869819446395028) (lf 13422362688) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843423) (lf 122610043355172) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 801722101559345172) (lf 2105591) (lf 2105591))) (node (node (lf 85232590957988797898440714) (lf 4295163920) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860085) (lf 9298276000423524368428) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076870068535266164902) (lf 122610043469874) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 118758262145060) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 810742494416699416) (lf 1466531) (lf 1466531)) (node (lf 14564270279) (lf 1135030259721961536) (lf 14564270279) (lf 14564270279)) (node (lf 17248952553) (lf 134155384815684) (lf 17248952553) (lf 17248952553)) (node (lf 3293515) (lf 891813885987291192) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122313) (lf 1335312) (lf 1122313) (lf 1122313)) (node (lf 92484965266054652776169490) (lf 109962706092076) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804250415303) (lf 860288693830090772) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641107641) (lf 828737102253850632) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013723795) (lf 1080971124630487086) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 138551887888456) (lf 135802102669463) (lf 135802102669463)) (node (lf 942181) (lf 91265841004582) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 891794094777925652) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361557) (lf 15033171984) (lf 10537361557) (lf 10537361557)) (node (lf 1564735) (lf 9150404814656219037748) (lf 1564735) (lf 1564735)) (node (lf 1117024664621465828) (lf 118760075100216) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195179) (lf 118758262538276) (lf 3195179) (lf 3195179))) (node (node (lf 56628540203047) (lf 1116991671687872536) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829174300683) (lf 8855446079352376918102) (lf 58829174300683) (lf 58829174300683)) (node (lf 16577880243) (lf 945866978798223434) (lf 16577880243) (lf 16577880243)) (node (lf 3408215) (lf 118759604715576) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 14496399420) (lf 77978150488493595035746308)) (node (lf 129204361732267) (lf 138546787287064) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 738665112055087112) (lf 16040714439) (lf 16040714439)) (node (lf 139104933028069) (lf 115455969452114) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269899) (lf 10940022812) (lf 1269899) (lf 1269899)) (node (lf 33538661834789) (lf 109963242962996) (lf 33538661834789) (lf 33538661834789)) (node (lf 1117015867454570696) (lf 1044940126843371540) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980598971) (lf 1098953083654275080) (lf 16980598971) (lf 16980598971))) (node (node (lf 810733704834072708) (lf 131952334995520) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023577) (lf 136354475212896) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315726437) (lf 122606955495466) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 1098997066267262996) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 123151745286160) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 1135006070466052148) (lf 1728707) (lf 1728707)) (node (lf 8389500973) (lf 14497079356) (lf 8389500973) (lf 8389500973)) (node (lf 3522875) (lf 1044928579018129450) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3506545) (lf 134154915053636) (lf 1409359877)) (node (lf 1417387) (lf 138548935098396) (lf 1417387) (lf 1417387)) (node (lf 63228026200147) (lf 891787499385962504) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130791) (lf 134155384815724) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973575) (lf 1335360) (lf 1140973575) (lf 1140973575)) (node (lf 101716973740197) (lf 131953610063926) (lf 101716973740197) (lf 101716973740197)) (node (lf 16980336797) (lf 105014366863396) (lf 16980336797) (lf 16980336797)) (node (lf 16980599029) (lf 7453223277486374420500) (lf 16980599029) (lf 16980599029))) (node (node (lf 13745439023113) (lf 1080981571400237142) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260109979) (lf 1116987273641459756) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274567) (lf 122607492366386) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 972875387053162532) (lf 3277077) (lf 3277077))) (node (node (lf 4362346513) (lf 12214255640) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 900822185693216826) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040714415) (lf 122609640030276) (lf 16040714415) (lf 16040714415)) (node (lf 3293509) (lf 8560199075189475590194) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 1098997069891141706) (lf 2617368583)) (node (lf 131403384938639) (lf 85767544635420) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158341) (lf 860277698713649172) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259417144) (lf 972868788104249352) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 149535729000456) (lf 16644595832) (lf 149535729000456) (lf 149535729000456)) (node (lf 31339772796967) (lf 14630469696) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843297) (lf 90167202013220) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 8560090972305744085012) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 10469212176) (lf 14698127515) (lf 14698127515)) (node (lf 35738221977629) (lf 6863008546213539004462) (lf 35738221977629) (lf 35738221977629)) (node (lf 66528037642313) (lf 1098983324385181746) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 909817289648930852) (lf 3490079) (lf 3490079))) (node (node (lf 10773348923200854310916) (lf 1116987273641295896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638143177) (lf 1008916274136907848) (lf 15638143177) (lf 15638143177)) (node (lf 1990771) (lf 945864786217418822) (lf 1990771) (lf 1990771)) (node (lf 3539277) (lf 101162318069816) (lf 3539277) (lf 3539277)))) (node (node (node (lf 40133852274697) (lf 107214866432016) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816619602099) (lf 131952938975276) (lf 102816619602099) (lf 102816619602099)) (node (lf 118211661586583) (lf 122605479100436) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360920) (lf 7748461248061741924360) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14161436819) (lf 927841589735833654) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 136353267253326) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892581) (lf 909832139229970470) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 81371108704276) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319069) (lf 94562295316496) (lf 1319069) (lf 1319069)) (node (lf 516143) (lf 837768492375031860) (lf 516143) (lf 516143)) (node (lf 1117024664621449416) (lf 1044936275599810616) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326251) (lf 765703200144965670) (lf 3326251) (lf 3326251))) (node (node (lf 100617059360903) (lf 963870381587218456) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173398212802) (lf 9298276029010826690656) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2007157) (lf 122610043666506) (lf 2007157) (lf 2007157)) (node (lf 3391835) (lf 108856349327420) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 945864778902454340) (lf 1335429)) (node (lf 129204361715851) (lf 94568469331996) (lf 129204361715851) (lf 129204361715851)) (node (lf 15101190345) (lf 1004393985495842824) (lf 15101190345) (lf 15101190345)) (node (lf 1135043461982863588) (lf 1099000918718709842) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624270987) (lf 963877533110681628) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 119858847760436) (lf 64324987412517) (lf 64324987412517)) (node (lf 12765696389844702937114) (lf 122605479493652) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16846250171) (lf 9002902895471056437256) (lf 16846250171) (lf 16846250171))) (node (node (lf 810733704834072708) (lf 1135017070347386952) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136351858475188) (lf 138555109113976) (lf 136351858475188) (lf 136351858475188)) (node (lf 7852630117) (lf 891817740988891178) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 6272640672762163413028) (lf 3178761) (lf 3178761))) (node (node (lf 1564823) (lf 113255335444496) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 837769591886659638) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 7248535612) (lf 7584211047) (lf 7584211047)) (node (lf 3326269) (lf 7748542331546732412970) (lf 3326269) (lf 3326269)))) (node (node (node (lf 4630683653) (lf 3228021) (lf 8560199086184591867974) (lf 4630683653)) (node (lf 25841409253391) (lf 7379508363183486566428) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026183699) (lf 945860934235734024) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880247) (lf 7305577260705321746440) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154239495) (lf 13825761358) (lf 3154239495) (lf 3154239495)) (node (lf 134702322573477) (lf 109963645616186) (lf 134702322573477) (lf 134702322573477)) (node (lf 138553499271324) (lf 1004411579561197604) (lf 138553499271324) (lf 138553499271324)) (node (lf 1056887) (lf 9002749779680795328532) (lf 1056887) (lf 1056887))) (node (node (lf 10330428896601853558792) (lf 1117015865977405536) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004372998013082) (lf 8855337969871575646252) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16577798375) (lf 891817741525762098) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 828752495953510436) (lf 3424537) (lf 3424537))) (node (node (lf 15033704604) (lf 13825064984) (lf 15033704604) (lf 15033704604)) (node (lf 8486430125394151096454) (lf 113255335444544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13577380161132323242088) (lf 127556167467076) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227975) (lf 9003056040948131495986) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 1098993765584830546) (lf 11208302727)) (node (lf 16107552940) (lf 900805693018800156) (lf 16107552940) (lf 16107552940)) (node (lf 1531287650685304852) (lf 747678908379611156) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 136905775554745) (lf 7305676339897124077576) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570207763) (lf 1008900885470511148) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258023) (lf 16912449600) (lf 65424633258023) (lf 65424633258023)) (node (lf 1585337444088922144) (lf 860280998456541222) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023663) (lf 7305739396888977145876) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 11543085072) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 927837185984954414) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605860044872) (lf 105015709040696) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227941) (lf 1098968476817063972) (lf 3227941) (lf 3227941))) (node (node (lf 125906229502117) (lf 837768490630152216) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044953874296258696) (lf 9298239987019668127816) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8255332403) (lf 118760544133190) (lf 8255332403) (lf 8255332403)) (node (lf 3162451) (lf 8560181064089500958776) (lf 3162451) (lf 3162451)))) (node (node (node (lf 109960357789828) (lf 119859854393360) (lf 109960357789828) (lf 109960357789828)) (node (lf 133603213615283) (lf 100067235512366) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191327264458147414166) (lf 891817739512496148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302006923448) (lf 9002839845076273135624) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 46730922074131) (lf 1080971125167358006) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651826838) (lf 15033172052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876131) (lf 118760074952742) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 1044916484390289428) (lf 17249050865) (lf 17249050865))) (node (node (lf 778273) (lf 819754091852234768) (lf 778273) (lf 778273)) (node (lf 70922862567481) (lf 98961684168756) (lf 70922862567481) (lf 70922862567481)) (node (lf 7181262891) (lf 1099000916973879352) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 118758396362790) (lf 3506479) (lf 3506479))) (node (node (lf 1035927981531652258) (lf 113254932676632) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058124478159274122) (lf 105014367084580) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867061) (lf 1044957722653294666) (lf 68727597867061) (lf 68727597867061)) (node (lf 3318163) (lf 7248314428) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3260781) (lf 1098987168514752580) (lf 1335431)) (node (lf 8633913991695749628042) (lf 102265050841116) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131956429406408) (lf 860288693024784392) (lf 131956429406408) (lf 131956429406408)) (node (lf 1135041812513980596) (lf 14967046252) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11611119749) (lf 13087653934) (lf 11611119749) (lf 11611119749)) (node (lf 64325524332597) (lf 138550545711156) (lf 64325524332597) (lf 64325524332597)) (node (lf 14698569883) (lf 1004393987374891044) (lf 14698569883) (lf 14698569883)) (node (lf 68727732019261) (lf 1044953869933412360) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5838675991) (lf 981897981551394894) (lf 5838675991) (lf 5838675991)) (node (lf 16644513972) (lf 7379508371979579588652) (lf 16644513972) (lf 16644513972)) (node (lf 7852564517) (lf 1044940128319766570) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 747687705345048612) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627507527822) (lf 10469212184) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217785703672605851654) (lf 1008906378532094006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194347) (lf 134155384815676) (lf 16175194347) (lf 16175194347)) (node (lf 3440961) (lf 9002839868166017318962) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 1044943972449714246) (lf 11074084997)) (node (lf 11142328850567594819598) (lf 9297969746852769595420) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020455122562727954) (lf 122610043125768) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 6789140484234552836104) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222791) (lf 14362894422) (lf 11745222791) (lf 11745222791)) (node (lf 134702322458773) (lf 123157785346106) (lf 134702322458773) (lf 134702322458773)) (node (lf 794719) (lf 945846088077295652) (lf 794719) (lf 794719)) (node (lf 974959) (lf 765693304540315668) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 196624) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 8265123224305089069100) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911015) (lf 945860937054306354) (lf 16040911015) (lf 16040911015)) (node (lf 3277083) (lf 972878685588095012) (lf 3277083) (lf 3277083))) (node (node (lf 417827) (lf 15033171992) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 138546787287104) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657395039200706664) (lf 7248535620) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3162443) (lf 118759604322360) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 98967589650476) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 1004396185324437524) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956283609) (lf 801715504489578504) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10134659219) (lf 107214061338670) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 119860189937736) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843361) (lf 1004403883113906214) (lf 1843361) (lf 1843361)) (node (lf 9445859000902036996286) (lf 8560117993903508357140) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478020867438799962132) (lf 524304) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 95507501207548606221221916) (lf 6863008549512073887796) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 136905372803301) (lf 909832140437930040) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 972888581192892452) (lf 3162407) (lf 3162407))) (node (node (lf 1026919682161262724) (lf 963869282075574296) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302214667) (lf 1008923970718318676) (lf 5302214667) (lf 5302214667)) (node (lf 16846332147) (lf 108864469827654) (lf 16846332147) (lf 16846332147)) (node (lf 3293523) (lf 8560199078488010473528) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13422895236) (lf 1335320) (lf 13422895236) (lf 13422895236)) (node (lf 8929043885775664726162) (lf 113261375242286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709622509769) (lf 909808494965243924) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389615675) (lf 945830694041911304) (lf 8389615675) (lf 8389615675))) (node (node (lf 46732801187861) (lf 1008913531397734458) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813337) (lf 123159664394326) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892515) (lf 1044926379995160614) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 8560181044298291658772) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 1008905279020367888) (lf 188431) (lf 188431)) (node (lf 11806492703664705601568) (lf 1135006070465888308) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250155) (lf 108864469516348) (lf 16846250155) (lf 16846250155)) (node (lf 3277107) (lf 972886382303821862) (lf 3277107) (lf 3277107))) (node (node (lf 1400875) (lf 131948912050200) (lf 1400875) (lf 1400875)) (node (lf 22281027658) (lf 14967046207) (lf 22281027658) (lf 22281027658)) (node (lf 112434676557187077582389300) (lf 1098989367538212938) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3473761) (lf 108858899480636) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p28760 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c367df87590e1a20e40e78fe50a463fa47e58fe70a4a3cfc28684f509e20fe48578fdd0ebe0fd485c849b0ba23f823b2c03b01451cd679f90991fd11c460dc87530f52204c0e883950bf2155233cc68f0dbd19d633c86c70ce9073e3888e711f961cd40e787651fb91cd60198fca839f42cc27a84f1039e0e147ea840907e5073e0e78fca8e0b1f9442e8734839f073c7f490b30e2239c41e2908f0f521c143d984f509e242a23afc455089e3b747f080e50ebd423e28684f509e20e54227909b07e93d5e85187a88ecb0fe47f347118e223f9a3afc4f509e6113c7ab47118e2242bc7e54711839e3fa43af87651e7e423c3888fcaa11f13dc27a82ad052e3b747ce803d01c600aa388c03b21861d6c38887af0eca3cfc01c83830ebe073c7f4850d09ee13d4015908f1dba11541ca90c5877a01da847c0d10eb61c443d787530e0a1f5c1c181cf1fd2143407180e51f3a3f842e9844f087a0e5422c908ea1871d9479f8039037214340e850bd8076029285dc1b90552088c0e9508f89ea13bc1de83bf07723f523b2c75f007e01d23afcfe71f7e42ec7c490bd00b23f5429780571eea01540298047003a00446b38d6b0ebe3cfc7e580371dba08cc85f475f844e15d400181bb039e3fa428684f709e60aa40e687530e0a1d7c3b2877903da082484782cd06420a0c7ce50bba17642f402a80530022359c6b58fcb006e3b7411890bf814205940b5819ea17b42f485f8f3f0466430600880a4903b20fc40e50bf80ae3dd40dd81cf1fd2143484c81d0a17b01647ea8047003a3f2c3ad87110f5e1d4c38287b30a5e0e140e78fe90a1a13d427983bf07420e5422c844f08923f8285dc1cf0a9214a285cc2a9216f1a8c302509d9e7e42dc7f341cfa166149c79f8fcb007206e47f3850d213a073c85bc2291f7d42d61129066a1673f2c8578fe6a1631ebc388875b20cd42be1fc80931fb9427684e8edd215b05c4855c041014542a61f9840308123f54297804d073d42763ad87110f5e3f2c84e90a787f23f72850c03b00ed42767e584f509e2428484e83f4a143149c79f8fcb00720e0c2918fe50a1a13d42778395077a0efc1e28fd51ce2102402c83b6a13b114484dc49b1fc142661548fbea0c318f409582f49eaf3f8424d844a8f7f1efc42687529e9f006c00980769e8b05c40884f2d88a6035c0834f1b8a3e0ab40e94ef98c7a04ac23c4a19834e060c26a874b10ba1fe23e3c1070f6b1d64397c8250e5d1e46329865d0dbd1da608f86270272193c334c73b1006212208cc3d500f9044e29281da80ff046400a811280fb01fc008807c8cb3196433486de8e130e3438447618a760b8c02f81fa8e17038408747098b02026c1f946218122090410d40e181c2037c0cf40018002188401980311ea91886019802f1df200b411990a680db1554004d09d0ebd00063e380b100da01ac05980ab1e9e002400045ff899a16bc20a4009806600c40178ead195e32cc01690a904421e4484d87670e121d843da90a121323c6c7a6838b2126001e0b2816b013a067c06f85fe8003001c110803100663d3c3c8909b0ece1c243b08f530b9600240008f1b0a7615a41e78f508bff070c051802b02ca17fa000c5cb006600c40004009844200c4019879121361da4385877d1e8a3d4c0178ead195e32cc01684f109ea13dc7ab908f1e5a038c0048f1b0c4205c45118a19144a0f2412484148c43024c1fa80a30056053c2ffc16b20c1002601980310f2208842ff40079e9e42a2000c007000200240f58f4d0a561882835c1c7057241aa854c033006200bc756802d214f05c40544f4f84663d3a004c009000e000429981eb073e1d8c3ddc7f70f75209e36185bd10b6217441350a5909a1efa851c7050f65428600380010a6207aa847c007000a0a4c847509f8f66427642688129e9f26d44db89a90b1a10644e047cd905a1f32791c84d0ec91f1e791803300623d5405980b102ae3c8c0188033005a002400180a9014608843c880930aea426c7a7876d0e221f1c1f48493096a136c7a847c1a1121f02791c1571e45426e00380030aea081a3eec70d0fb942660048001212f14bc1cf48158e12205284ac0e50221424e051909180460442847c3230ba609b23bfc70d0efd422638487b49e4708cc8444791845e3c8a310c3c90ad117fe0198031005e001c001800109e613dc286908f1eae3cb47568f451eaa038c2ba86a3040e1d943b387050e121e4441a876103d207ac16684e904fe0a0c310828506423cdc2ff830506c1423e01980311ea5423642787609eaf148c7ab508b8b9615a2844c02d0151421e0e081d8a10b038c08b50838e221f1a0eec1c103b94206426875ea0ff1df483ec83f0ed107860e081e0a0f7033c83cc7ff0e4f20b43935077824a04a40155075824e048c015507381620332838c58f07fd41be03181faa0db0da41bf49f38dde130405881b109ae1c563ff87150e4e032a310c2b101c609fa30dc62109e6186a4f6c9f320da0c3418089eca0db27cc5d082ff140127ce18582fd061227ca835c0e30bc609fa834c3bf078a3a4a833c1b9039d4196833906520d23d2c1448fa6a0cf419c14f828705363cca834c28d05463caa832d06520cf419c14982a91e51419e7a1828f1f3d419679a8f9b052e3f12831c05b20c3017c0cf505f8082045a82ec1b306f9) (ReplayFast.packedGroup 6 0x200c0c1474790061d1a3eac8030fa91e6640187f28e53200c394473b90061cea007c799001d1e5e3cc87968ebb1e643ae471f8f321c7a3c1c7990f051c3e3fb870e8fbf1fdc3ef408b905a022a412c82d10551dd641687748bb7211c2ed47e3908e1f8a3f4c8470fd1204642988508fdf214c3f747cb90a61f2a3b8c8530ee1201e42e88068e27217438947ed90ba1fb23f2c85d0fc91f4642e87d08f1b21743c6478590ba1e120a3c825028d203e41288388f2720943c9478b904a1e2a3e1c83f0f851d36426874c8e07213438147d7909a1f5a361c8630d85203642f86c290172194361480990c21b0a403c85b0d85176e41985da89db20342764751901613b23a7c80909d91d3640384ec8e972044276473f901e13b20c1c74f03051cb63a681828e431d440c147138e96060a0a3c73f028d037639680dc81171c84045400f8e26003a387c70f001d1c1e383800e8e071c0c007432986d60ca2195c36b065512662608498892b130424a445d8986117222dc4c308b5117e261845e880f1314203443f871210fa268c4bf09a1134e25f84d2a29f07148af51418366453a88fc371228144560e19114a21b0dc488641d9871e447a0e0c1c103b1455e0d884d6a18f1bcc86350f98aee43e2871c38d21c543a62f690e8a1a70e3486950c386d6430a089c1c10225436e1c690da8f670e143d9425186ea09420efc1c103bd076e0e081da882b133420a4219838a086210dc1c504350fde1c683f687e30e341f843ef871a0fba179c37305e50bde1b982f685f30dcc17c4445871e111219cc37106710cce1b8833286630dc419841fb838607ea0fbc1c303ed07f60e181fc843b071410e427b838e09ea13fc1c704fd11361c7844c888f0e3c22341f5838607d21dcc38b077111f6265847c88f7132c23d4479899611e2178c37305e10bd61b982f48507071c141427d838e09f2140c1c70501087e0e2821e87770e2c1dd43b787160eda1d9c38b07650ed61c583b487e70e341f943f5871a0fd2225c38f089511d6265847488ef132c23b44a9899212a2891c38b22ad444e1c791128a13142489150eb8a4e43aa77cc4cb1df1426e0e3909aa0c30dcc830476183861d8230cc5230c3145ce09a91718ffa1cde4238736a2df41bc0fd853b07ad45b601b8394a2d7041c87bd0f7072945a63c487eb90061faa3c3c8470f0d459e1068330a2cb180c8b1c3950f5e20ea8b0c0d52259457e121809504354576398883aa2b7150c29d8670a2b3015c03183d6849f1b7c127819ea2af018c2a283baa2ab02fc05d802a872b0e0c1ca5153803213d40ee515189fa00840fc514f897e1bcc26a51378de603ec89b90dd22913c2e7858453089e3bd2785cf0b08aa409a8a6cac7136a0c0c5524449871e11228a5c353228945260d2833f027e057a8a3c6eb0986450c21687ed0fde217442987f90fce13540b9845c8e931e9c3a45145836644928a1c1450d0e10b424a51418d1e0cca26cc4bf09b144fe26584c7090d44f629d856aa27716842cf850aa2731ff4422c847108944de25f81a709a944d689a89b3060a26ba89ac30f060e2a8a899c881061e22ca898c89111662324455833f224944be29d8566a25b0e0c01b810521ee0e52224c5ed0891448689089c2a2571bdc35951299936385c2288dc6a0173bc480584511ff111260778448a24f0f5c20483baa24b12fc37984d5219e41b2891c4fd004207ea19ac37106691dbe3cc876ea2432b541818ab0a23f0394225511d8032008403a511b807a044488cc01d00e9445e26584c70915445602b81faa22713242658444a223150c29f86dea21f0834199426b837e09aa5d8ca5d17620cfc5de510d8d1e0cd2857c6f7215d442e1c78448a21314bc026855500e6205c38ec7f70e39441e0e1853b03ed4416058823e866f0dc419b510386e21a3c19b5101896210a287fc5130aa940ee2d685a90a152df61eb840f07752d9e5b3902b078640625b3c3c5078240ea4f3c3c50a260e524eac9ed13aa279c5b0830f16cd279e181830716f927564f689e713aa0c144ec50fd8d9e1b1433b50fb8dc61aa287cc1bd011208223d7c7f70f5d1cc63fb87308b8717242e186de83b3010c0ec50f78f621cce3cc87328d3713e427d869aa1eb13c4279869aa0df151483750f381621c5211ec59b06de02c411e437f8dca0da40d9835506fd43c6373837c89af12fc37784d6800f0274003805b005543ae0e082bf21d51d7e28b80310ebd43be05486f50dbd43b61c584cd09960eea3bcc84d0ef143ae02281dea1d303bc22642d986da0b62863c369218d439e1c5805d01860eea872c2312191438e04983f0a1c3132c83b802b0292067a3b9c85d0ee5437e25f84d702ba43763fd874390a61d0a054c68b0d12142a053c0a7002602a20fcc1c303f1436e04983f2a0df070c83750d98afa0fcc1f780250d22142a86bc17b019543560a08496a1a7024c1fa50d1897e06cc86384d7219f1e8c400c8031001433629290cb8466432602181dca18f06cc1c050c38d0e051419450b386e21a5c857c59f0dbd42a626483710d321b7a84dc5ed01de09fa84cc5dd0a1618bc30e508f8532115406a8106909f14540e847b38a6601441d04719a0ce01c4386c7550a1b213c38c41cf8a1a073c7f285251e7e3f9c2918fe91f9600e43868fbf0ebf06e4154822903a5)) (q (ReplayFast.packedGroup 6 0x32741b9926f24da0dcc5444045a4da0dc41b9928719b20114293926b03b62d7c1168ce124d30c8c66b4045a50e3364672928324da0dcc682804518aa4a0401b845524e62d842e9826b0f021de43988835020a180c1879268a50f0dc41b9827d04f613cc942c01503bd49ce933829919b10116682837106e6484c022927319b2077c146852519ba49c69388316a507339428c8d00a4db0dcc18a926ca5030dc41b980d101aa09ec66c527fa2d2117a936d26d24ee337293ec37524f7172c12d41d98bc2076293cd079249149de4d68303151949d61b98314a4e734141b9804503be149467e9271153a0c5c3228cdca4e31b341b986db062a19c2937c28924d149b69338cd924da32741478ce0a4db499c66c837324d634141469268a4d7499c66c837321d631541459269862a337201fc03f0a4e077a933c37106e609f413d921309e6178c00a8c5503be34141568c9ca4cb0dcc1ba805703e9498e2cd85baa4c30d4442347858f0a1e6a2f3c5eb0bcd1aae33f86aaa4bf136c210525d806a072a92dc1a302c14966018851f0546495e039870d03a149560d69253826a1cdc3fe84d8a41f1b9490752518dfa19ca927d1890701493631d82f8a49706c48f7524983621362923c62b02420b6a922c11f0c4e1172921c52107291d261a58748a48341d4015827105e948fe2cc85baa46f0c1c91b523d860e047431482daa47704ac23e52398c4e192a91bc11d246148d607680e9033d48ce2c68589168d48c63759171835a45c287dc67d21f548be0d583510dce0c241be51cb8dce19f48e5522d86e205340cf522b829a0cda8f3c06f23cd48a6142921320c94676343919ca44f053488651d38bc618722b7c1a30dc6474a2b6c56d09de15ba86bc1a30e521d1c86b52258166488e0d192218e2a42fa0a5c14d0295487e1068336a3cb4794065521d836246fc066521b8076028290cc04b03d9485e0378138a42b19f435550c384c2430a909c0e304f54846095847aa41f13648af86a896bb02cc0588b5ca41b45bc0664749827e19fc3a48160a317162c8c5520b82821252904c8150e9d050e0a18328a40f155440a87aaa40b1a5c1088336a407449c03a5201a2be13628ffc7370f3e0e028fec4f10a0218728fdc52703b547468e88404a3f3148c30e51f781f605728fac7ef0ff547ce836816123e31d1c3d151ef8166032a8f6c5b304b547ae344861ca38347041ca51d38b12474a8f4c7e50ff213620a5c20d220505260a4814b0055479e08e8138a3cb1c9c39647d38fde1f4a8f1c14d220547863738355238d469637383412349477e0728114a3bb1f4420251db8c6a1b7a8ecc3db0b3a10122f3c5e70dbd475e2aa91d5902a1d528e9c0b10b3644128ccc357233147468b780caa39f02c406551b186ae46c2195c13f0cfe0caa8e6c6e7239741b435591c990221e728e3c1af2349471603780cca2f345e42dd517189b245c409c51a18de246828e1c17b234947063ae87b0a0f701bc83d51bfa0f213628dec7730e4546ee34383db092d46e61078582a36f0df439d8138a36b41d417b51b38172101a8d8c1a5224946be34c84a8a35b078c16d51ab8c56048422f51838b32460a8d4c0b3080e0f0c2de51a78162469683691a3a312032a8d0d18f233f45ec2dd47498d561d2442c519d828a125a8cdc53b03f14666373906ca32f166420251958a8a0ee28c9c67d092d462e371918b22ad464607d815e8b7f1cf43fa45b98b7e1ae42dc518f834a46328c5c7fb0ffe2044412918aa31b1bc4836518b8d561af42dd51898e521e8a8c3c7a3100213628c2c03f03bd1dde4008776a30702cc20251818e4e03328bfc5230ad545f641285bca1bb058486e84d8a2f71e944185179a2ea136239dc73b0f4545de8938078a2eb2004417516f8fa21c8a3a2c7270e89459e3ee87aca2cb19f424a515f90221fea8a3c7af0e7d450e022852503bd44ce0d8907ba0f61362893c05300aa067a890c70f0e7d435e86b8160a21f41ec8ab51098306202a882c0cb0b7643c63958830a1bf006c03a50d98a3a459286ac3a508f5434605980cca10f00fc84350bf8dca136285dc0ef0bda0a0285cc011003a045a857c8110d59001e02080068e231474388424f86ea093a84bc041217d423e1c69126943312fc50c5073838645ba82ec627228d3c6e1e1910893cf069c86f471980621c6226ac6eb09a9219628f90b890c70da4868486186e2459a42fc4c12285217601989e690b71a2c8574853a266233a428c36f2209213e1ba910e909b44d4890484786d243c241fc4c121a920e61c29096906700d478d482d8a3e42ea415c1b9109d200e1c690d88fef00dc8474621838a1882133c1bf04cd072e0dc81ca87030da41c04205837a0812104c1bd0411082e0de820a840f06f410343e9870e0fa23f9c1af20e50e6e1c2839a87430e141d042db86da0b6a0f6c1bb03d907ae0dd81ea83d306ec0f4423f86de08fa11dc36f047507460dc81d0839b06e40e64203837a080a0e9c1b903a509b60df826c84d306fc13447a786d241721bec36906f90dee1b4837a86f30da41bc443d871210f21cec38507390e7e1c2839e87470e141d14439871210e2220c389088110ee1c4843a892f130424b4405898a1012390c7a70e4103763d380dc8f4b1e9c3d2478f8f4e1e3a39ec7a70e791cae3d3872a8307) (ReplayFast.packedGroup 6 0x74c3ad87312573041c95ac15701451fae3f58db71bb7332471192651882376c1fc8df2a567024410f4ddb99ae376c1e0804d0072482468f822519ae376c1b9837503ee4ab43de875d03a60a3c6c952ad89f214ac86d92a588060e7a6eac4db08511fae3f58dd524ca309a6eacdd5252349946224dd587f230cc90492910aea3752948c3f91866011c2ec929098674994619529186e60dd40fa81f724ca006c27c8c37185b126c1fa404787f20e0c94881bf0e9e422466b837306ea07d40fb9265008e006c27c8c2d18660fcc1df840310714a4666b837306ea14ac29781fd00ae30b26ead26518311fae66b87eb1b4232d46ef8dc99baa0fe46e44dd5878a00e466b83752412345c11290670eae1d5440e881523da335c9048d170aea065c36d85590b22190434e8dd509b6122c259849b08f91fae3f58caf199a0fe465c852f070a06fc9048ca10aea4a4439f85cf0bb232f41b983750936024c22583f5003a13e40fe5291a41232842ba852f078601341c281bf0f7620e41d0840308b22fe4661849b09b632f424585d90c821d34409926ea3a300cc1fc91d08fd714bc1e1838519ae1b740cd836700624a445fe8dbd254a1fac3aa8d11102a48242a984150b6636c426d8424a54b20ac1478d78a54700c429783c306ea1ec43d5875d102a419c2a982210b660962948c03125064a441fc91d11056419c14782251a19474629783c3009a1d4c3ad875521461c7440a883900e601c42a981a9016616d48e85291806214bc1e1804d2512428c1d0845925221d5440a85550c82386c94ec4db09154a46415828f1b294a26018852f078601341b987170ea6204c039882b0aaa0a141868641063235c2904c37106ea4822941c09106e20dd41178218a413024c94847eb8a5e01340df8575044a419c3a9875b0eaa428c3a6871d102a20e41d085d90bae175403985530aaa166492286e90fd6202a682c4ef03ed33f6904855499ef47542a94cf38aea1d32675c731020d33961b9884c99c314548eb882a90c71bcc4314cdd8e1a419a4a2c945060a251a66cc7df0eb5335e1b983750a8a018c0fe4c9d86e60dd48834c55806a0a8409892889827158c3374bf986e60dd41f783f109f2006c0fe49f580ee02de00d80a2808b065c36d804519fa02dc67b84db079e1224941847c816f33dc05b804519fa0f245fc47898a46422a05bc04519fa0f2467b84db0daa064405b84a90812107e2e5841e816f27d462a84db02e212d2022c78913ea315405b929d193a011414286d5032214549418cf3071233dc26d8ce50072074c3a9875b0eaa1de43d788151826113c68282bd057233746708cd901b61764136826b06460c1466b926f19d60f1c94d84a909661844248529b88121c22609d29d193a00e428a89f518aa21741ca8c13077a0efc01e890d19d54a0e4fa8c5501ca4a0a1cdc52f07354a0e4fa8c5519df01047a249f593ea33bc9598d049a03126c8694cef99ee33bc1b98667063933be4fa80f3253a0114672845119e64ac41604bf988c22efe26d848893eb338494d92b513ea1d4c3bc8759101e0114142929d193a00d43ad8731020e04149418bbf1a0a34046778757103a1e2405b8bf906e20d9c1ba833f06ae164437892a319ba0acc66c82670bae175408e82db0f0e2d4c2cd8808a5474ad44fa8045050a4a7464e80350eb61cc408280b706e20dcc1818b96a5374ad44fa87530ef21d644078045050a4a7464e80350eb61cc40839283177e34140ab80b706e20dcc670833f04da33642f192698506497600a802301452efe05b8045050a4ab4302835719c127d694e8c9d008a0a143c4925c816f02dc670490d80b201da05bc0b719b21e24934890d06462efa486d29d121a011464e927d19fa14541428789006a074c3ac879306e20d7c5d580fb13e902de9588cf325464a7464e927d19fa145402282850f12243401a81d30eb61cc495a80b7254a041a05bd29b1a0a4a7464e927d19fa145402282850f12243401a81d30eb60d2c05b92a588a2339294dd29d193a49f467e8515008a0a143c4890d006a074c3ac880f01e617bc95682c9256233cc22988651a0124360228c55121a0af494d490da546011448682b919b21e24670832314ca2efe1178cd6921b49f467e8cdd0d9a1b6c68286710c8a2b523c4d2a519c102de39892b5253a327401a81b9008a0a145fc837106ce0dcc1ba8105020e06845df8bab16b22e744868611027e04745de923d0f12060c05b80b50e1d4ade2f08616a55b174c9568cd8a56b035c06a8cf325623362959c45519c94ac61b88373255f03bc2f68282a55b0dc41b985cf0ba20a0c0778cf2a557136c2484cef8aea33bc66b52a9903a1642953c003000a082483f826ca54b4a7464e82291a014a8e1b88ab4a537340467086d50d9a4a6c682526986e22c8c93492a186e20dd4945529da53a4a7e1ba8254a53b01140eb90caa5371acc3518ad6a53308cc0ed52978bc609f294ac33f16e133be1b883750ae215cc10f809b19dd4a4e11681e0a523160410f528f86e64a363338318a2d305c482f4a3fa2d2491a519ca3514660d0451f528b81220862944c1050f6a20aa943c3c30a5e01341d05281806a49ce08287b503a149be1df852f21fd49b623083cd24cf14e41dc404586e649b40228cd924ce2a22935c1d30c06203c3ac4045808a))) (q (q (ReplayFast.packedGroup 6 0x3102410d2b106e20dcc13d921304fa03442f18c268bfb0e0c02281bb104220ec39f85910bfa14cc29885b30c8232d46648c8f87921592620c4510fbf1f7c21f849307f2434c65c4c2799a232f46578c4f195631046138ccc98831b5436686b2984f115401b837105561a8c63b8b7116fe20ec19f8cea8ed30dd4180c23304a90ac684081ea820b021408285110a3a36dc8668cae820b02140828513056233448668e28856314641b883730bc609f415b8ccc820b097c6579297056e370a042c0850a42146c6de408585620c043b492b1191e49f47048c27055a114406b8c0300720744042875b0e621ebc0828107072a04c40ab83bd13ea3102613d2b11c12114406b803906e20dcc71485e3184e0a0c6b68d63002a00740e8875b0e621ebc082839502620ef403b8c409b57006c0524d7589f613cc2b549f5807627d26b1c37106e60a14150827d0bc635d2677c3571569323e93e8c8e991303449484085855a0212613c37106e6178c159827c8ed30c04158825f1b6e31c46448c26810b07442e8845301ae0e2402281bb06ce1d4c3ad87590fae1cc4407843d087e3cb408286030c0a189c08f867d02820684370864f0ed22124025879903061c0c042849699130a141569296984f36f46bc8035256236ac12f837106e608a40e9875b0eb21cc44078c77252e370c2f182b30506355c00a8023003a4ad406b8101026236c461383d500ed31de22985d1216d08060f382010e9930de2ba8590980f0dc41ba92b28b7f162488242b185620c060718cee85630ac401c92b106e20dcc2df8c830602113c6448c990bc60a0c13e8015003a0a14159882b18ce1d5440a87112592301a388c0450a620dcc1e29288860300e41c180450a620dcc3888c0700960f1442e87a90f621eac840875d102a07b441590ff06020a14320831918cd1c4601c837106e600ec3888c990bc60a0c13e801d050a20ac3ad87af218a0e52388d2b1190600e41c180450a6206ec1b8837306ea174461b828504f609f4011801d0a02087c62d8c770e221d342ba8c9298ef00ec8624c37807600e4415875b0f5e0e541de83bf121a31da2dfc2b100720e0c0228531256206ec95f882b0ea61d6c3ac87310f5e203c6b1845510ba0e541de83bf0b7e30dc6e78e03807624322dfc7d701ae174479681050e9a10f421f86030c0a068408f83e10cfa20fc32285bf0271358e01c882b0eb61cc46b1928325620dc41b98d1b1a4a035c22885e3020e49bc1414d638072011441592b106e20dcc934928f1c26005400e85e304fa0acc6b18e03259630dc02583c518654b2e3aa88152593011429890c50aa64b1e2d992c589b60f44214526f82ae4972934c75b0e620114298837106e6035c228810702ae49a42e785e324dd4afe1588039008a14c41b8837306ea0a14156827b04fa008c2e785010bc6087c692926f20ce0894715526f870601140dd87530e9a15d471542b184be0dc41b982b1050a484c94b82ad18e10ac69588dab0712011429881bb06e20dcc1ba82b104f6484c13e802318e2173c2808035043e20ac68887530e9a44d62ba8dbc85630ac40e68221254249ba158cdbd008a14c43aa88150eb2203c158855110cb16cc95e42b186e60ac46e182b3226a355a158d2b11b5619142e88d57056235e44328c70a57b0dd412d486588a62192952c75d0399347e2ba85731a3e48246f94ddb8a5e154a01ec057007932763208dda808f17848854045808a327402352a38cc61592948c0d7251f0dc41b992b10506178c7094d0582e2028a023c045008e08cc6825289a26a43fa93bc0330f621eac38f881500e60c1c87f4d0586e60dd4682837306ea07d400881dc808f011c93b85150a2632ba93bcdb70a423322023c047008949c61e290fea4df34441118d78a4cb0dc41b9925781c60a0a01ec03d07a201da8b0c11f247242d633481349bbf16cc2a94ddb86e6213418e8ca6951349dc5444dc988aa45826d0c03924de074266bc04d00e530ce01a813124ad2fe69478cc28fd7004400e81148b0b0dcc93840478fd6011c14292bd0b0a2fe466482971a912fe614292bd0bde0dcc5fc8ca3051a49c46534bf9850a4af466b837306ea0a5c85a8d368b0b32bc14b8d30808f335c1ba80471b4236dc657852f24ca309c1e1803103a21d5440a91ed0aa5011e3f58cd7257e174c6ed8585196a377c6e48cd71bbe0fe40238c330aea482468b45859bb616146668bf9252149be3aa881524dd2fe601c83bf0a5e174c0df8383009a4a2495190a30e9a0e541cf844f08060f747068df909362fe22c2cddb077e14bc2e981bf07060dc41b983750b0a4994606804d03ea07dc00d84f9043e32842ba83f90e7e32e43dd92a507e54afe95f85f11a914afe2f892bea57747040e845f186e20dcc1ba92c703e9161601c81b9077e14bc1c181d10e221d6c3aa87af102a0e5493785530be216143a647eb86e20dcc1ba87eb25764afc96292c7803a0a0c27d81f6a58b0dcc1ba81f4a5870134960c13100e54afe66b837306ea34c469b8ca3216b352c0fa92bf09f200e41b883750036015c10f8c1b1a12474485a52bf86e60dd40fb52bd86e20dcc1ba827d04f613ec00e81fca52f0dc41b98dc3252e34c295dc37106e636dc6648e291c46352401c92b10bc609f414182b91c120a1400a80d10046323c6c984510452) (ReplayFast.packedGroup 6 0x7940a3822104464a8462d4147828e4a0c62d41478646051c102820309d60034136414786460e0c6498575028e08240068266828f01140f382d705aa08dc11c832317ea06ec1b3857504121d2c04385d7028e16441b083630de2069488441478646051c1af86e7008a079c16b82d5046e08e419190f918fa2fd40dd837106ce15d434f82090e96202c04385d90f32060c6418499035e126c4c4414786e233ba06cc3230f260d7c0d586e707021e8c3cd8183100e0364043867d028d079601c8521050a07443aa88150eae20743ac87930eb61c7439887530ef23c8c2f782fb008a0dc41b380d508a20f94111832304ce43e413682d505ae13ac27485cf0bae08141048239046e021c388883703ca185c2918ac50d4227ac07d835f03560e043cf87a30e6e21140c181390c96300c1e2855493d70a141b88cef0201079602281e505f60a1434e859106c60e442d980fb02b601cc5218bf3258a300241bc37106ce18443338ac5156a26c460086a103564422388c8370e22199c70d47118e22185a41bc4f11bf23404706471185f60a1434e836302b6301452143e58072148414281d10eae20743a990a307ca4a0c3884795879e15aa388c4510a42011468d8d1d0bc2199c38886170d3a34843ca859107220fe42d98d19258a126c60c90e3088a012c201840908b20e7468b47958ae215cc6808d188e2313c46808d2107f234621f2c22104524a84690408b850a148401c87950e22074406a8285070601140dd836706e60dd43a9875b0e62041c0ad8159106e0cfc5ce8b5905aa098c0f381e50e9a1c0c2b883e5016a301c0458bfb0e5920de1b88aba8e230dc4388479586e21e5462d871186462aea1bbc37106ee1c44630828f16de0c8c41b47118a4200e41b882a716de2ddc19e833f0682074c51c8b8f0eb612c439887af12fa2e2c0848395035e1bcc83d437786e60ddc63084551a9e350c388928d1a511c4663084551a9e350c1538521007201140e8875b0eae1d5438e881d102a25dc11187110d3a352c2ba8591072216cc9628c1b00964b02388c0450c3619043318d490a621c442a892c7183525de68492090f03352c1fc8d3a86ef148401c804506e20dcc1ba828f0f0220dc06a845108aa27ac1678b4916be2d8451881d1067e0d041bb875b16d21cc4258810112ee2d9409880b1243927ae52083f913d52d461a08b1c93d738ac6b88e0d1c3634842f0866713d6301a520ca412412301c6fe8deb1abe13c42808b4f8cce1872520cd251a36342c68e8d190bc2340433389eb89e2187241dc6670c3520de62d8795a41231f41fc8c928f030a3c1b8877c810702146578837010632ac6538ca30f020a4c5fc8cd08f030dc46558085194632bc41b8083250632843bec3231515020e6518083189e290465382bd19a21e0428e8041050a32ac3be80d11e891df619185d304da1de441a877c8f0301042278cbd01ca3d123bec6050d463332041c2851956329c65180f30592020c0ab8cc30cce1e0411092a10efa32823c0c7950d3a2e6c666851901aa0e0c02281bb064615d43c0861709e2148c66485310f06176465e8d0110751e0e13687830e951e0601b80d50b9e17841368cbd0f0211446754795999a01141fc8cb909b648242458491194211641de83c7064632d41b187b30f761e52041c5ef1956329c0418cc30cce27ac520ca41194127ae1b88323143e0c8c022837106e60dd407d815b02b227ac5a78b5116aa0b5c592c6ed1633192c524c84b0f4a0e024f5cbf7008a0dc41b9823713d6290e022836705aa060c3d18371156a2b0c37683808efb089c666408399560dc404192a119420c8c3be8a4906a62eaa3bec3711649020e04185cf0bb232f466683f91972126c92e844a810732ac14280d5044229046508323070601140dd837106e60dd4136877d0f0641f404190f9197a32e424d90d3172e2d4c666857103ce14643a54a41a41232e41fc8ccc81071f8421f8493096a136c661404f8376020c027800e906f20dc6518045059e0bec6558b1905824a0c650832302e2290241bc8371946011416782fb06e20dcc6558b1905820b0c3088b9917420cfc0b88a4296330a1c02282cf06e20dcc5af8b6106460cf4650822f163120de6518045059e0dc41b98837061e2e546668ca319560c8c6068ca0906f328c02282cf106e33325cdcca1180e13c4280861694830dc41b98b9517360d5c520483786e20dcc6558c0d106e3282606d209107528c61b8837316be2d8419f8a3090770fe465c4837864627aa410c0b10bfb06bc8d2410587a201f2042c37106e64ac404281050ed232bc65e8821050a17f466882b90bc6313c1418c8908a20054011801d189e00dc66683f919724ae439787ad072a0ef441b8079181920de1de83c1198632d43efc40924bd17f604292b10ed204144108285195e17f49328c4f06e20dcc14180d1003a32f422785d10fbe327430147df806e113c2e88383106a20ec40787d70f5e10f41ca8459077a1f7c6138ccc8fbf01140dd857109f213b41dc8533196917f66668501180e328427984fb256232f422785d1050a0e0c02281bb0aea1f7c0028cab0d46089c30285fd106a20dc3d7874d103a0e54299859107f20ef465a85b31972102421147df8a02301c650857509e613ec9588cbd089e174465586a3044e1f7c2fe4c278ba2)) (q (ReplayFast.packedGroup 6 0x30ac0178d5b08b7445c09886411e35113601792c2828f15240a3845b037e142466d844c8a13113460383830f06305c42e87ab102a131c26585090915180e15d81de8a131e0c60b83c5184e190487f445b899613346414147828e10f2226c4cb099a306a21ecc7b07c1051e26584cd028e10f46188451183510f626584c916c2111c8898c05003a13ec22a90ed1b49051e2268c070f06305c018851519a207443a987590ef21f5c4078c5524e633b4666812f0a12318421e8c310c06116c0a38b611809180e2658af288b728fc22d443d8bb209ac21e92470c5649fa284c2dd0a122e246028cfb16c6180a226c0d701aa113461885ed18c133b6676838b0f06305c018851503a21d64407875b0f5e131c2658c55199a33d41de848f0c82199c6028cfb0c0533d61ca8ce899a30a9c66847838f0633d2226c4cb0992034406b844d18611e0e1e5878299f7132c26485d10ba630c48748c6096ab00d45aa403f857600fa67acced19e7015c678c03b00e933be11991fa99d70b7413f801d0931318626584cd18c1338e0fd83130915336e22a8451180a2d846184c9f82e201fa630cd392246336a618c4cb099a33d48918dd2982f132c2668c312246305a613cc9f184e132426683f921c6318266fc6cb098e132c36c8671091533466c184cb099a448c6714ccd899613346ae912319bd321e071916898bf00e495d4c598122086a5c4c667222d1e0e26584cd16a50a263c18289053634ba3c1cd55051e34aa1f0c783192d0f7626484cd07c20f745c4478398ea0fe45ce8c80837f31ec5fb8bfb192e31d42898b61190e149c62c8043099213348718c810ae6077c1c48527050a0adc6378c65037e176406d87830646439462f4c7b82e231ea664c3bf1b6932f60d8910e997306f42878cf2996b0c2409a873b06f932ae02185270466077264fc4cb099a14c42978c9e84d31de413444b782ae12da650d293066d327e6f191231a0532760cc86d9056a0bd44264c93878a49da644c51520cd320e64f9123196d31f68679140886f1c0c21b874c98f7131c26484b498b3132c26685310a5e31648918c7a98e3131c265848898db38843228d6a98c3132c26685310a5e33c48918dcc98b702cc90e4c4f898e132c620c64107a2123a613c4cb099a14c42978c1b99d2448c6d24c0d898e13342104c078996133467d91231bb1301626584cd1a0e448c6f24c038dde45e2600c4c709960f442444bfd877a12223fac24103f9081629082048fe32b2c1818aa88f1f0144299839e8baf17445f98f2c865744e4327404f8ba61ccc28e838305321fdc06a86050c0606840a085d704da09ac24a834b023a1fc43fa87870f1e1c8491e804f0655016602c90ec97f71b4c36584c709921acc2594bf98bc60a0225bc69d096d028600d80a097ef389c6dd8b9d07f237da5fac4cb09922d625f9d15d0c092e860d38b9b09b12e7626484cd21c52e5e5cb8380973745d42de4b998de20dea5cbd17d0f412e3e8e486a896cb0f146da40e5899613240724b638c82445a5b0c5e122250396072844696bf199c2454b59871e43a25aac2ad03a12d4e02c83b496971b943564b4983461b8c1ab91c323e5290e34c8153066d175e2eb867f04d92906031919489ab12fc2fa84d5146344e432549eb8df619da33cc6f70cf1262602881ea92ef14e41db486589f607ea41cc4f903f120de2c083f48f3747548334795848207e23c0c4b3029e12f23bec4b3097a1c460a784a88d43173436f84910c6212222eac531009607aa274c52f078601341cf449985ba07ea1f2c68f0d650dde298921886cf14bc1e1855486bf079483342d7a11a1c1a16ac2dd04fd098e36786c70473185435942378c7a48ea102c03903a5060e10284e7039a1d4c79187790305081613492a70efe1d640e54203806a0c8c06a82090ed63c8c3bf875304da139c0e942018572474a0f2d08d0ea9060e134826709d60034104415b804602920a3c51f0ba6074413587790ea503660d291f28117020c042808b1a5a35e463683830072148414a81d10ea61d6c3d78d9502b60e541fc83bd1b0a4824686814705820b2406c92ab1b1d056e63684551b3611446c585e11b2a00e42908d2d052a07443a990a3008a0fe46c283910936438c222840908b21ecc6bf4147808a06ec1b8837306ea2d8c5b78b4b04c6080206cc6671b1d022e0418085011603640428d31051e0dc4941877d1a21036663880351a620a3c5fe82c11b7a146c11481d10ea61d6c3ac87571e461de4398881d02b61e4c17d80d5008a0d9c1918575028e09b4133820504121a8434f85d505aa08e411b8087101627ac0c181a101b1056e9418d10828f03540228367064615d4102820904da0d841b182670b2208e411b80870baa175c378815b05aa4422045c045007214841bb828505820b240e887530eb61d5c85187af103a022c630814712ee07942288d3f1a86178433382030c2e1a746a585750b220e441fc85b31a764b14680849b183613e487187950096100c2048d49107234da101c4f11a021e020f2c3951a9607941c1857507f234ec049820305ae185c34e88650b210b5e278852307e6352420483bf1a6d080e02281bb0b9e14043a683f30a66102469b41e58cce350a0a3c22104464a84684408b8072148414281d10eae20743ac87930ea61de4791875d0116) (ReplayFast.packedGroup 6 0x3ab6343814509291ade7ad83c11ea519467568eaf07f23ad2326c6510d6e19320a7c14f089543b61a0867f0bea1aa2874c0c5033d28c637585f9146143962fc85f715f9398e23d8e6308e9431668a87d3017142de254818d08f942d607e8a26a15f03f483dc1ad023a3ce2834c5fb153940fe2fb85f5152538061a887a6963b1b8491783510bee38024e4c9c9061e0c2c4e349c993920c3458e4a319462134252dc1ad14b51ab637085f50d59210e421864aa03b42d43254f4d8dd613627a2c01d01893ce68b984d2969704ac17c4a5ba4022d2a090c12108b928f679c8a5b14793ce607c80fb1719296e07e8a5a9e3706b40d489668f771eec4c44ea581f2293a751c42d08b93a5e1ab87a68b6306b42d84e8f88fe33a2731c125089538ae08e91709c4f09bc88649e782f2279a666c11d19991c1e286870688bf189c22f48439022210a709c6ef09a136861ed900296cf2d9c6d04e0d878a0f0c7a64e098c520c1c32745b18dde16c426c4e01a15e1e726fec53307450d7e1af89888cd304e4334864a9bf304ac17b4df7890219da158c2b10ea537be00e80769bcb3a8c81883c1207d378e9548756818f41e406349898a6626226c5d235089508e63368d8a82e719b42b6413b8da21b2411c4137827605cc09b4bc982f2057a4ffc9ff061a2f226e9c05f03f5373e4e08ad306062aba6e6c1ab236d370654789b501f2288a6ddc42d08b536de03181f89b63199c18f4d6380be358a6d4c5310baa002600485529b4b18a426a4da19d3e41a47444d9b9d2e3a941df8e8e9b2b018423483b89b1f06b4314811d0dd613643fe87370f0e211466681350532192a6c5c6670a5136163758d7f835a1362050c011014135c61848a649a973cdc6a58e3e8f771d8c3dd87b29ac70b8c0fd4d4b87823ce26a4c3c3078a40723d3d141219e1e9a6a1c6f3230e1e9a195c32b09b134fe333849096630f4c03e4b27a27213622dbc14d066916c63ff88250b6d093612685b096472c8c1a8833b164d2c8e5918347166134ee5328a730682298a69cc091014934de537858f162934d620590da9a5b2b5c1a48ab486bb2b5c1ae8a2084d703541354a1794e6285c1ab8a64893313cc27782dd0932007414140078386001a2ebc4530bad080e14882029a4b06a483d4c77855631da26ac6e109a9348628c91d09a3b144c6d04c33854230ca68dc1a923cd34660d791a6947f06c451f44358a2610d233cc3710cf1345e15e9274817302e48ec4d15828a46ea686c1af239d342e0d891249a130d4c8c74d038062322267dc1a5233121761c1885c906706e44194621845e18823d3c6f30f4d13b622984ec99eb144c676c03903a133a631e921099c7148c33183d52279336e29a85370dbd33462f182b30c391e5629d8794999b18a416c4c83841a290a630c023002a05bc0514c5580c20ed2627c53d076d310602e819e986330c4766828f1d6130c615382911e5d306e2f38280982f06ac09a4c0783860e2c2a280a894bb06940d781ab1279293e4d380fd14b927e65278c0716ee03e44fc4c0781fe03ec4ec4a4f934628d407e8a4e980b391c731828f1d012d8e2c0809b095e0fd25a7c59901661e8c3d087290faa20948d480cc95e7169c2854a3f81621c548ab4407816616642034a138bc6185a432c09909460fd23bfc09104391d3637a866e8c07217c8fa84d28aa30c141818a128a131bac91c44ed806a0ab42eb426b8ba609aa22dc6eb035a47a49224435877e45b208bc117086a387c5ce83f91bdd10f614d8d90886b36d408bc1171b82045c0a38cab196614540dc8b611b5e2e746008da9185600c421a8c89045235f221ac04d078615cc1c28c270ea61d6c851874d09d20e8421a83df0e1d109e116833687ef1f9442043dd8a4e180a08bcb891956051c1df8513098e13341ee811707c200dc1ca87b10e3e1d741fb8ca908420f449618c1087ef07441f3c2a70542355208bc3bf0a26045c62f83e70066300460843e7877e144c61383950f5620545b1855487bb0f7421e4117822e0a140208171210a0a2208bc285008232a40b88cad022e0a1c0718ca487bb21941ee83e7054e35f45b084511b190f9e1ee8865028e131c26583e707ee36d45af850887ef2d8401a8515098e132c2288e0716be116a1f3c3dd16c2219428a8147098e132c1f384511c0e31046d043e790ca00d428a8db503a2313c3aa88150a2a309c26384cd0aaa15441de85b3084d0f7643280350a2a06e40a38385184e132c26484cd07ba33a46e382ad08a636bc1c790e9088e444c69a80d10046007427d85cf0a020fdc6d483e71856445416681f904d61dfc27682410aee34521eec8650a2a07240dc80f3028e0e1461384cb0992133422a91291a0e0e3c8748447222635440688023003a13ec2e78501052a0fdc70083dd04d60b340fd43e78a2a06e41c2804d03a21d4c85187030e9a0f9c27443dd8efe13b416483dc90cb152451f8af310ca32cc22a8cd490cb03cc26384cb0992219460284552252341c7108447169e444a602c4c7099613246748daf088e444c6da8b4f802a007427d84f319c6077a432c19909961b642648b4f19d236bc1c790e9088e444c17a801d10c92d3e22a8cdf1c412bce51f8b611956330222dcd6508b630ea51fc45108a632cc6558dc68a1314242878dc08f07149c15d8b4e8a13)))) (q (q (q (ReplayFast.packedGroup 6 0x18c4338415b802a056a721d06303f938367c88f930786395235bce431c1a1ada98fc95900de26b2724c545076d390e7248e43077e3912935c51f24d541a62fa90688bcb17a42f286dea63b14ec0fd531b8bbe177436f53198d1e0ce298bd0d30d2e160419b46a58cfa1a9298ac1af26270d548364d6b835e0cf48364d679ad6359c0cf53118f462004924530f8d7e193a986c7430f3a0de2985c62f0c5a142a984c38102fe1e7c39b92169a3706bc18191ff1a35493e0d7924ea60f158c4f5524fa49e033260bc11f0c4e1bb41c0879f0e6e1fa44228c17248a114c325445f823e117a90bc1a9242d1cee39d92a6a60b15749824a498d1a1a2436784830e9a183c73183ab01511426375830b14921422982c561015124361e5890ca6071ba492487fd0ffe2114412864926031afc2de52ff861e431a97ec63108f52fce28e87f70ba62fca7cfc3b31f3e4bee2a086dea1cb439497d4985930a3f6a97dca9d15f617ec58b52f98386094297bc1af20d927c637489f0a5eb493c06547b5806a07443da81009e4f17842224bb589f6159200fc4ff003d2c7e5a88b1f16520d4459c4b5196a22dcc1aa8b8696a30d341ac8bb496373c9c1138f4890932c6c5a88b2087df15f41f7464d8c9a21244008d84a5e70c7c83052f18abe156c0545281822e2fda8cfc6f1233e0dea084c52108a2035c9404103821200140814ba18dde2e82951c17b080914d629a92a2a5df0d0450f52ed94422b5c1a58ab4a59711548e044ed8a3e13b263bc51718ed09362bd824c9ed714847b5528d82e24b2a5e3c6eb178d254e0d4895296fb1ba45be4a518d1229427adc6371eb533361838ccca27318f489c51b38b3a46ca415c031105509de34982769bf318f46fc4db78a8a36da69ac5791a6910de1c4843686fb4a341be42578b5e168c12b4b9b9736135a627c40f189d4bae4978933085a24aa974c57907dd4b9e1d28ce8a5cb147401b845522c6181a971c305155114fe29f81f6a5c32d9c96fcac715ca0c3c4da517ba2f64a9a96ec26f223d4b1e9638ad2849b14fc12652db958e218c57052d98c221aca96bca6513520c3c5384f39834e03ec79c52d5a2f64632969cb1315a60c3c4e05041878a0f04820517ba2f64a5a8e0c2050a4200e48e050d9a1b20c7276dced51dc6113c76d52d181ae11448965131a26223240d988b2a59f0b2c86cc2dd059140c622790d89ed714642898f6a9fc7145428d852120613f4629f81f89f933f2422a84511fc53f267e884531f91398606a80d71cc14b362e98604a597010484a52c98ba21812963cac1067e28aa954c33f25514b0e308874ca583143c28c902aa57f3ac40988f3ea577088c80752b9806e115486c4dfd8bda37f2959c51b03a1394672882251c7d241648288ff11da4ac61828862934b18542944909934a24225cdc6ef17354aa609f80d8a03b0c1c80e521d83560c3c9534909a43a24225d3d235088d27c62a785bc8aa315445d3830f13e14a9e3788380a52f1bc42dd52939c2645d68ba85b8a3ef06848fb52918c2219c2947c6110ce52c6637686410c52154458c528d87160f5a4d2d21d035606944d25289841a48aa09dc6d10d921acc09d860d20752e9e2a88ba6964f1bac5938508a50715e420583eea1bb06c486e527f8bea483a93ed0bb046d014602881eca4ef16243554a558c1a0b221a3c345068e29527decfbb1f860fe47de4bc78dda2f1a5adc0b301622d6a0b1c0f902c5254e0d581a112a549d67698f9b052a3cd2939c1b309b149be40886a4a4d31b44528813b22750cae3758627065537f6077844a930b39dc1e08fd0929b26144a68991061a251a4a6c309061625324c2ca9d12f60c3c4a1498380a237f24a2c985128a0c3c1838982930b26444a6830313090ec61d8806499bb33740394025802e009405143a98752019205bc011016d42de36886d7216d49968ea81cca4a70efc6ed4bc78dc22f1a923cfd51fca0efc7e54ba9868a2ea291dc039006a3bd291cd08106ed2f0e2f1827e96fb1bac3768bc2949f2df45274f7f809a012c7bf521d8366069c0d689a2a42740347f983c51d01087e2bd821e96f7348468149ff93fe2dea7cfc53d07653a961488f9e97df3f1476982991f352df675280ff14192946306912a94970cec1a78351149524264fe81a114a10df65be853d07ad058e1a7837d23e2058a475c6e717dd22564848895069e23aa908c08f011a067a904c01100260312900c57b043547ce228885ca3d3269407f89e2a3cf09bc886818d05e9476607d86e517911ab62c786aca3a30c3c09a51cf89b6403a8e1c055025916de07d8a9284ef09dc2db51bb81721f543d151b78a6a15a200fc01f076d0df60d2834f06f920362628d150d0e203209ac0fb03560d5c423879f0f461cdc3a38134a03b0474314901ca3530c2454e47058e0a49128d3c2f505e6049c0fc51a5878e11f28ccc0fb0722136c77a44d5835a13528cac26f0669463e0e181c705e5461e2bd8c589793068426c87fd0ff61cdc3a18135979204d28bec6d10d921aca406c7ef101945e629a8566a2e714d42b24af38b562bca8b8c6e10bea192a89cc12b227208da8aec54f07223bda826c3db209944e62f682f8a21f01040885109871e0e2c23a48d9838e0e3c2f6850a91af235c46c850a9eb709cc17a4eb5823e116c91c845324a5) (ReplayFast.packedGroup 6 0xc8c136907f21f14efe0a68330a77b035c3da444189861304220431186da0da41885295801e1f241f440c78362031c2694a4ba52a292a682c027003234129ddd11d211549ce45f83991171422e93984f509fa0e2c9dd908b16cd483613782f305e21b3c90653bba4e622d274cce891d320fe475053b98a42419a810c38d071e40842279042a76f1b3c3628672a51f1bd4947527391660e2c1eb93b70de249cc20b8549117216642de882f0e5221a40d791eea76f0e2c1eb85cb119549ce1c583d70b96232c93988c8911706a444552738dde4edc93988b2a76f1bbc1c583d70a92172c3ff8727104a16f42c9859b07160e3421293af082a21ac0559196a76b172c12e40518a6601429d9c22120ab009c00c80a4a05f0e3c785cf0b205e3c3c2289054a3eb1b3c35951978362032a38ac1b10e2a1362768d1f51da124e617281fa925b06c460148898b3216fa442c889235e221243ac8f5046e24b2436c86d046e21d249bd197126e1bbc49c51978dd21bac49a4897912608dc44b47d3a32e1f4c41f5109890618c488453b18c62120488453af8b5e0e2c1c680c308294eb61c5838d0b4610529d5c66323f14ea61a091448bff030c2ff53a784de099a2f4c5e908890fde313830f248a0fdc32553a58b12300a94ac3571465292e5198a4b25294e8e0a29134a4ff0d0493f53a18d1a112a9cfd39f05523b429cfd39f1d6e0a4c753539f85220aac799539d8dbe12949b1539b8c2619d29ccc41124114e5e137831e8d570d04355539594f646cc564539386120bfc55153919d2e253a874d21121d14e3e1868a8ca1631484858538d85460a6c808538b95aa2b0c1a08b16a7131bd433b53878c2614a29c2cb4b270703bc77c4eb19ea23d8c2288eb0a7030c2470040978bc2112a04ac095012e160a7b5c6d70d9219da7aacfe31ed63d542878f52a6ff1824307850aa16300e48588394a6fb0d6c5d6537b824a11e29bcc6310c7a0c6a9bbc5410c620eea8b1d1630c093cc631884789d673acc1488f309427284c16053758ba609b2848c09d21214dce1188c5898bf148462f5371a17641826f5c1411bd53d360d88f4ca1ef43dc081536f94ce255c03789a8969718f45a5536d893637f29b5c2110d2e0ce29b4d23509362e9c91984650a0221940cf53678afa12841fa5365881239229b1c5e508954d7e04b840d07e14cf627d84f30ac94c0625083ee82cf128c0b384b4a5f3172c2b6527d88120eda93bc5cb085148ce24d844aa3eb0a5c15482ad1d8d3b467688295054e3e9a768cef1051e3b42872c28521c946268c480c89c3749f48304deb834e135c8fa849499871bd42e0933c948b13c4280861e8ed31da40c14a339466292c1a38a448ed3386c6f58769198537ae0e4808b02e20724045804107f237ac7cdc093014509861308f9aa3b7132c8ed48398bce0a0a2dfc6e30b7d11ce12381f882eb11cc1dd40cf848220e431040c9819205d4067464f8dd21e7c3d08845104a4c04327472186da0474390520d831a0cd28ffc6e7028203628bac1af01664834203513589b247d424b505b878e105281fc46d07ad3f2637192769db713bc27d861e9b8745d48ab4d8b818617946c54dbd8c6619da6bccfc91db5355e81f8a9e9a6337f411b4d11826e06ac8ff4c178356305a657c6cf08f92fc628c85130a3a416a5a2cfcb1fc2114476e44ffa4662d142c78bf089ef13e4278856689d713fc27b856689cb13e4278856485af071497c42678c660bd20e5c2d703d5060e6bc93631a22060c1918d30830734c49b2828526c608843b48caf008a072c1338d57059e0734272818284cf072c9b2936304421da41ba82671036022c15e8dbd04b6370c2ba85b304d1099e9b2828526c608843b48caf0ef24d7c27284eb03a6001413641cba6ca0a149b182210ed232bc02287530ef2072c89a8d5683970b3c0e5800504cd44d63a9913526bf1de47919365050a4d8c11087690412022c00682bd26be09b29b2c769195e0dc469893651af20a3c54553659a624d8c6bc83231a2308bc6884d31810a34c29b1c0851a6235e49b1837114c635e43b48caf045236f29b1c323254234429b0c5310aa54d7e2e98dc2a2ff198c8bf50539e1a40b42289052929706ac0d7894aa6bb198c2484fb38b96109221fc0d708a6174421f4ecb9f663b442278eca9f6711542288fb2a6b7145468191d506cd0ac61589066a6b328f44e053579b6e030c72450cfa2ae433c9535355a28247d442f53538c6211d29a8c7ef0fcd4d3e1ba85ad0dbd4d3629c83b2a65700ec99543f3812e0fca9a5d0611bfa3be29a4c0f917154d1e42a9345908a45c29a1c1530d320cd29a0c8590f4a41b20b1c30902c5141e27b85070c2d4cfe2918616a67b4bc436f533b832a11f299cc18f095146be0a991ae8d231a4434a850aa66f0c3c56751678a3a459a848c01321214cd61208db68f7708d43dd4577898a1304044857707d14cce37d93318c6219ba997c5751bc620ca996c4611bcd459e227839522ce130426185d108714cae049802a87371314261839aa653459c993c4c10986035c21d5325a1464a1a991c04d07394c863ae8d02992714c402587a91926420490c42698d46145c2c841cb859e072c0c1875309d609a2831c6090c1e2bca7c8c3730c661b7a41bc09b106d39260318e488abf157c2ad850a9cab)) (q (ReplayFast.packedGroup 6 0x48416c88b31186350c8d78325115501ee428888080431bec609401987fa1f3c00c831307160e3c11b8021101601ec84586670cda220400c802100f6228c45981ab09ea00640ef80270716207c3cf873710a204e409b811f12261adc1568d9a90a3214c45a481f916606ac27a801903be009c863837924c2214440f885380de21a2428c895122a12c448b481f87161adc1548d9a901722cc1fe93bb090a009c40547cf919622cc9dd83fd103e13f48a893af07160e3c11b87ce903f0e2c1c78237032a4eb43e7c81f223a009c1c587ce903f009c1fe84851017218c46447cf910221a445a927300de39aa3e6ce6b077e39ca3bdc3c1078a3f5a361ce511ce9140e315812088bb06cc1aa9124804f220488e8026873344241fe4027804e422a03bc6f52521009e01383fd090a120c22e88b3115622fc45d88c9226e4d5444888c3095e4ea446940279166009c8a882fb07fa0c0c12d93d110d222d444f88a708b201bc27e8195275a22e493991b322de1fca013c021003201dc22e93af11660c0c45c93d110d222d41cc806f22ea232c12980270a060e2c10e91531136395c72282251d2917e63f991bd10a114161e28f9488bb22cc18188a710d20ff4319838b071e08dc4598309071a46bc17d85050806117445193a704de479c0c688c3117e4474469908b0bf2232424288b5117649cc037842d1d2117e6988886111351176459830906421172282c8b306120c84282845d88ba228a282d3af117113f631982f689ab078c906445da2a222ac137885282f310b422e817922c9116e31484d487fb4f4c3bd88bb0d86233c28284f5071a0e3c1fe8617096612f48d789070bea4124812845102e23c221fec8bb09ea14141fe861d27a6116c36188cf07ca23fc47488b30bf221ac284862910e90ff640593b327a61dec36188cf0a0a13d428184fd071a0e3c1fe87cf0f9a1cac3ff886d11fe235c8d784b51166052c43c8d0d11c9202e142869d0ef60e341c7880b2002411c9d9838d071e1dec45d839308b616cc361802700324154051815706c61e4c3ac881f040a16447ae857504623e5a405c8bb07260a1434e877b08b616cc361802700320e342288d051dd23c1c9d990550146055c1b187930eb2207c10285911d5e15d41188ec08ef74f4c361838d071e1dec8d788ff101623ec1c7838d235e1b0c46786eb09a21ffc393924b10dd202e22d841907161b0c1c793bb090e08dc48288b287cb1bdc1f2477b88b61b0c405877b110e0f6c442477b919e116c405887711761dec43e83db1b7623c243ec38b071e220c479487792620f6c490477b919e0c1c314845b0b6622ec361838b071e1bac26892371b1e41ec3fe806701ee1e1c422908b11c2382432584910ef614442298455077a20546ed901688b7233c43b887d126e24d41c7838d0d86240c8d7845b25d613443fe8787071608dc47b888b279d116e43b838b071e116c497823711ee21f449a8937279e0e343618903235e233c26887fd0f0e222e259922704be3334446445b90ee21f449a88cf08b6223243ec87710fa24940108019082e4dd243ed3cf10ee0e3c1c686c3120646bc49988bb0a0a13d41ed84db0962408430b904e90ef21dc36180270032415411780a30962478c47f842510de28fc9d788dc90ef22ec467850509ea0e3c30b88770bea162481a905708a2341478a48778a0a13d430b88bb0d860e341c78907235e12cc43e84ba90eb0e2c1c788fd046e23b2435c30b14611b0e45d8877119e237c36188b3111621d4370888b21da23d442a830526891b0e46f8877119e21ac28284f50d86185c43e86e1112e224c4598305268e43b246fd3d307160e3c11b850509ea1b0c30b84bd091605c481748db8352407226ac30709a9222e33f81b324fd220e11b848b277521f60b884db205d21de36188d28e430dac374872090db1bac26846c38d8612bc255832122611c1e383807290d7009c00c92b4901b06ac95346c3a7a61b0a390c59910191b0e46186c3119222cc8a087f90fda3454390880b8832202a390c8cf12324174390480b89224eea090c42d02411c8695888f08d87233c1c5838f213e247c9d786c3125624d449988e710fa417425f8145016206c44978f4d046e201447b872111191b0e84f891f275e24dc1b588cf10ee1304343880b10ea23949e488790d8602c4393888b0195202e0a2868709824ebc49b836b119e0e2c1c684d1100a2004436880b0b26166c20a88df10d602ac82e81b111b61c84441486d8c4e18a446d89f310d921de49888e3147e21da84fc4030849247e46789191242247c82e88f1256222ca1b3d09f06cd457e37283552282457c90a53d389b64eea9bac07709b6422a98ac1950829451e28984350a5e451a284c1b30a114c46372931126294a8e13782c090eb0e2c1c786270c5221d28c9c7d50f320f6c95191929237221c08f891a910b0e341c7888491e30e2c1c788f1046e246a436c38b071e21b2470c629199a4dd432548db87160e3c46d823711c14f461c5838f117e08dc453489787160e3c3138629112d49be93787faa79f009c00c80a2a0ff176483f53cd8dce493a9e5c6f10b794f262cc859b12424ebc47247858f0a0b620afc1a50282057a9e3c67d0dce1aa29e2c1930dbd4f0e15e810e90a70bec9e0885299db148467653c18c660bca83fc0db04db) (ReplayFast.packedGroup 6 0x21ae1428c9f18dd0a26332852323f213ec43541df8512248c87581df05160a1c63741df850a0a24490852503be005449186d30326076c116833717f243ac697829d18c9248e14482851242248c152829f228631ba491c28912420a148a18c9b053a367a490c289037e0a9414e89212502367a490c289037e0a741528d9f051206fc145829d050a078c17d8d2f087b149c36c819905ee1b4c0c985e304fe09f400a8ca0851324841449281120210f4663428985f60f9c17d86d90332078c17b82891243248466a829f19592486151829b1b3d0a2617d906b051232941438cac923f0a646e4491d923a00dc0198c0a923b31d40178c2a87cf24741f38c6b053631ba48ecca918a60a74656491b936a0c245634905833a06640c581931209246661f83c11b69245e29d8568922b132c266934c922700dc87b4911899613341e6934c852f147c14b92cc921717442e9890b1981243e26584c91a7a2d646f4490b97ea3292483c29917e524166b38c3f02623232481c5cf0ba2174c8898d409203198c1e7913e80f300ec6d58078828f012c026814691ff00446d54857845e34e242ac5af099a0dd46c5417990ae1e6442a87e902f123f645b92c291f7004c86f48f98916403a47bc03b240523d6373816291e7184c305838e91e336dc674436786ce4a1a477c5210072113c8b148ed94860a0a474c6e30b12498a473c6310ce523962c4917a91c7148c30f48e180c23102353c5610aba0e3a2fbc6e30bee0c2c35391c91731054e0a986992329026e04d858104351ae605981af238e0f6c06586b923ba1c8a465cacd119612c457f886313760bec184830f06062a545818aab0dea18cc94788df8ce2235e1e784889197232c2588afe91972b3446b861111962a5246ec30910c5235e5818acd13762356187886291a73d2c14c8f2a91a3030401548cf82fe04e2465d141100a1e9486383091375232637a92d8918b0844131838e9187027c04e850a918305040d39134917f1a3435948bd8b32464a45dc6d70d9219c242fc2af0932077a2acd28517f1155e2ac84e30aad14f629e92fa87ef10b41fb450390be140a00cc01926fd04ee00c813a91730064995469180321a420a4c019029122de00c9304916b006452448b380324bc2457c019261522ae00c91b491530064831455f8032157a453c01924d1229600c8af291470064920489f803240ea44ec0192275001e00c80069137006487748978032438244ac019213102a600c80a89127006483a450b803241da015c01900550e3e00c850a805300d42e9838e802f00a400b81149123158c318848313d5223e0c893c4911b06bc1c048778dce21da355c6e70d55222e2cd93ca910f06cc86745358a4614d2442c0392771220e18993a682eb15040ba48818366252a43fc019046a0b448aa404f8982013a433c1ad1d6916c63728a5a875306848c841638356058a1b7c5990b610d1e37390ec8407088c101433986760d1a16bc0c1075105161868d8e804b0b441b7833910ce02c445781af004a13040a291e510fe071c0e1811d023e22945a588bc804b0b5c01284af118121f620c83b890f71634882487985ce0c72439c7a30e523432410c1a709ad0ce60e381c505ae447c454426186760bf413042d785ae0b4445788d11152208443342d791a2071c0e28331029a0b5c4578357111d0b5e0e381c50662053419c88af118247fc44742d185a20b5c462487184a6109216bc2d710ce06c489288ae85af227416b82d110e222bc4548425067a094c44c486f9696122a03dc59300f51a1e059924e865306bc95342d7838e07141988333031e1b4416b42d1913a21c40e181c510de094c2d282510156063c43382d1115e071c0e281af1132478406588d10e461c9c25593190fa21e8446088a907b635ac35c840485a3071c0e181c510e6235448581af01960da48f087230e4e24a43c687a109564c6448e88f9098205143438d6b067a479419486ed06f20b4449382fb278223ba437c871004a21bc258887910f6248c4878901127602cc2fe487990e2234443c8599116d21e62c486e3116e219c45780b3035e441243bc34125ed21d605991e090e3030c2d782d690bf4d4442f47d387b61f4a437c1c7038a4efa436c6e30b161a9a435c5cb0acd0ce60a9833890d3071c0e2911e90a716a412848518032330a40fc59900f5197e32a865f0dbd202e0b887cf812642aa39cc5310a2a155227ac6d70d9219ba1fec62f0a8d0dee3738b8f06f50e6600c86930d2e157a1c7c29724d50d2e1a58b7e871b069c0d281a3131d0ce60e381c50d320ce21c5c4a90d1a12f2090caf7144e2b2c74b8afc80f71bc45cb4027804e39e41e18ff4804f0f041df8e828033006445986f11016009c1c593af024221c448880b300f6493a090c38b275e006445986f10242009c1c68879124206bc5a792a6871b0e2c9d7886907fa4ec400c88b30de2009c0d792a70f3e2d3c39b891b242e221a1c5d1ed00310c9628e839485b33f9c1128f88826f0f0c7e3412185b222ca00cc1370032232c4538869024222d44408027023a485c0d487390e4e033486880ab275a22e2090d11d02410b660138862826f019c03d8121a1160ff424283990032009c1c6838f1102232c45388bf117623241b6811d098618ac0d68869083222e405984d30ffa1fe43f487870e26))) (q (q (ReplayFast.packedGroup 6 0x13e37e8481266100fe0a3803f077a133426580b516a6376466482d2807f06fc05a8059033a06640c58193181a051c1e583d31bb22fdc6138513009e381c08b92d108a210d43d487ab21022054072928103c2331c01f8d6721fe0c1c02840e581ca388208bcc7b191903960df844f0a2610d43d887ad0e66203c182404f981a02d40a383d317ee0f2c6ec8bff037e019c02c84c7099613242158b6101ca2fd47108c8d1a8e00dc22a8435022e174c3d487b10f5a4ae43bc8733101e1914027826b0fee48dc08e81a117ca1c1409c4305837e115401b8059098e132479684b725910b4e5988bf6822f06fc5b08bf51c42045c6a341e1837e016462f41bf9b6a051e60080b4827b13ec2798568816b051c09e84c7016a078417d86cb09961b6446f9116816b04f417d81e1016a016426384c9096612d471081bf02ae147c1698905191a496400587b485a71a7402c80e51c0e36d42e888ee83c331ec0f084c709960ef424481be83c32d8409e80b500b2131c26481e10a4212d40ab8b9d0e9604c448787b483c302d409e8db518ea240409881e0816b02d466380b5182204f488b82d30262190402c8cb3060a2fdc4888663196e33541e0890b25710b4e05a8c7b18a504f609e814785a630ac63d8c0b028e02d46088059184a0c443ad820504523122188c039098e132c3d78bfd2485051e22a8451189a2d8461d413d816a04f4169814717ee309c02c84c7099631ec48e83e10622122424583bd0c823382188ccb3078a016426384cb0992122c25986410cce1a749728cd4860b01646598513078a4b446608b6117ea335408b8ca485a706fc61f80b5198e131c2668db505a63ecc5fb42d38a42016426384cd184e20ac3aa88151bbe1092167c755102a376a0dfcc3f037e2d945fb41bf877a06fa15ac4f30acd077e0188ce0837f131c266841e827b06740cc818b032604f41de8c711acd04f60c58199027a01640ce84cb032613246b38d5b03be24046bb91170c8206fa0efcbf703be337a09ec0b5195230840ce8199098e132c0c581931ace04f424541e180b22fdc94081e1105504f663580e51aca00c402c8641027a198c4888d771aba356c2e883c1206104f6018805917ee309c67083c51ab5045e28e891e816b31ec26384cb056a235c4358117016a016436986cb098e132c0c986d9099219cc54e890513ba27844f189df027a417470389d717ea0cd215ac117016a21ac02c86cb0db22fdc3388cdf18da2a7208bc0b510d6131c26582b5022e122c48284cb098e122c7108c8d09920b145ac8e0708a626e208bc2b5022e21ac64e42b5816a1b6443586cb0ce219cc0a3c4c70996235a08bc0b510d6016426384cb099230846bb81170912122c1de86411ab600cc0a38c6b037f4ae42e785d1088a35920a3c05901ca0ad46b289032061045e435819d0332062c0c98d66816b02d45fb8901022e2d844358e07027a43ac482413d80b2132c26489dd13c210b44ef4117816a2fdc5b0886b057e24046468e07027a0ef46da8451022d04f643580b517ee24044828b611c0e323448a83e71b6a1144501411780b2323448280d7225a146470f40b590d615240df81df1ab621ac2a481bf03be04f44908b611b5e045c2a481bf0262051c01780730e2e42041bb82cf03c602d42878d4d056e10f209ec4c709960ef42448db4816b035c1c48131022e051c01781bb184e016426380730e2e1c6c38f90810e061cbc3c5881906ee175405a8101062215541698305027a191c50c89fc924321ac2a481bf1856077e08b8c2716c2131c26580370a26248461d8c3f08a2122424583bd03bd248601b8c27098e132c0a383c51242122c32090ff102e1c743d7807310ba04c42288d64924306740cc818b0326359c7038c9323e5243e06a80d7121e0fe4708491984660702435c04307ba2fea42fd12f05f11d2e63a8c8107f2325a386c3cf0ad915668cd8253225d109e27d861c87cf24646ec41e18e1a15620efc641240e0e5202cc1e103be21ac142805907ce0f845c48c871a8d0f9e0f081df098e132c1538b5f1b2101660f0805903be131c2658b5f198d078602c81e119aa367c153886b1aa20f9c64d41e183c2109a2acc031009601ca213c86b1a5e016465682ad18de0f9e071828522d1078602c886b050a0aa41558ca5190e314a02cc86b00b207845b08bf51aa1078602c886b03c2354429382852531078614281e1050a0f9c119908687cf1b4c0c98427066e01645fb8c2703be31ec14283e71c2e349c6268dc722520e24021885d10be38bc3d48d07210232e490c85cf059a09f21f3c2850a4e156202cc3e7037e0aac2138d0f037a0162213c2850462070202cc4c9099631ec2138b5907ce06fc1558d8d01ae17441c48bf70a22309c490874b00b230940178147001e02245ce8d8880b313242658c7b084e2d641f381bf0556363422985d107122fdc14291851afa13bc8a380591b0524862ba8d98884f21ac69782ab18c90f9e14281e18a4a4a620efc1df050a07846bb8d5505520aac6548c6b228606fa0f0c1df10d634ac0cc86d912424a040f182f720d60f9c0ef886b1a56178c14286d90332248494081e305ee09fc00a827d0a4e109c0f0492183be06740cc818b032624046b344278da6064c213486b850a21ac1488c9f07c121ae0ef886b053235546cf8b891b21) (ReplayFast.packedGroup 6 0xe49214c938bd6324a0bac06102e93546012838e8333078c0cc4d4d870e4a520e5c1bb039532d60d58cb490cf1bac43348a3a31e228a6a4c16f02d21b7a46cd06103e223625e5c2a705523b8a34bc0250d2d2f1e5e386e51795351e17a918f1125350e57d8acb061e26e26a0cad1161e0c3c4df491b92362a3a69ec6eb179522ae8c788aa977b0c345de4a0d86160c2450649d79e7e42c47e545518aa2275a697cafb25c62b2a695c0eb01c91fc63f889b89a4f34ac6934b8f971e271209acc87026934ae9768357067e2b12693ca2f25de2882687c275066104d658889bf15ee2b4409a8a289a0f400c80783f91fe530c66188eeb1e8e0a547d14d05917e12d25fec08b17f90d2e1a58b6a86730ce49be4cdf8a1611e234bc89d0d2d22ce459912a99b7093c3504cd593663a5c4cf4cc98dca49bc26c4b2f8c624e224e7c35114e527264e489cf23522cba663c19d003127364e68b41061e2cb25acca65135229cc52f938114d92cd65ac811690932c8c4244b29966a218c594409981320fc2661c1470505330642881f8997312742594cb7899247e2659c10b021a00aa656c45508a63fc2654ca6513520c0c53048bb8b3e168447988ba994b078c0fb8199808a0662478c8f11695140e55b8aa515be2b742818ada9943117c5664c9d95ce0d545634c9b8592325e2248f0a99270cbc0758282991b0c7414182c0990f26fc5688303155932065688b0f157e28a463dc6ed25512c1658b89c515ae2bf45828c17861e305a63ac4c90c2d31c631c854696ab18e45aa4c6f86e20392636c02500321aca58dcb1b04522c6c1128f8e987f30fc7254c6b8bea2b2a612cc251e3d0026298800906ed30ae615822504523dba61fcc3f1cb531967c38f35044a3f0a62fc2f7272e0be2629cc531c7a089c7204c53844a08a47294c4d81c2443a624c8930639310627784fb0c2d30fe1118e8498774aec7cc4c2b9e2e089c78c4c279f16088c7e14c259ee2088c7bc4c218afe045a60dcac7228a2b82609c58f1622451456b4c11896a22fc25e4c0d9c920ecc62a924c98172d2c7248ce8980326b44d9830b13852ffe095863d04de0be25fec4c9060a0b225fdc96b00de2b9234bc583071d1a4e34b86930d4d2fde0498414821304c408446c98dae1b243394b5fa70641820a3c371022e051c5af447b8db6065c23d4bf38d9e2fca5fac8af0cdd2fce2c18a9492b7151c1c742ff92b60bfc49f4a038036280a5ebc4cb22152f269b88ef8976b21440fa44b7833212da5d3ca95022d2e7e01f83b4973b3a8481683c520b101de319831300ed2e6637a841e972f24fc181895a971f0c0c5594b89833207ea5b2c1b7063a0b8c0724b6181e200aa5afc693071d2d668ed8639071d2d561d5854696a7010c69c49d7973e275c5e24b4f8832448a59cc1ad128d2cde00c88ba9607093c8854af38a7a0eda555caab1dee38e41e08efe95572aac1e283bf1c6d2aae71a83c31de52a5631d8637071d15f62be811694b7140431f46618cae198408b4a499eca3d441df8f589433391c7b283c51ea1280e011812c93e7196c335811693bf4dcc27890c893af0c1c4fe49bb804a02a446446459f7e40343229010930f142c62a49559bca352474683bf1d29141670689550a0a395a4aac3bf078239623fbc7f71f85254637d88f3115e19c2493c027124e3fba4a5c9870692264a4a1c8c90d9e01da49cc543127124f623289368fef1fdc809493b8c7a04ac26688a2926f0e2c25a49358dea1aca499c1fb0292224c07249318d9e1b14338492f82de05a4072492b871242a42594929a1b20c7a1aec35d06a60d5451749279ffa0f1473d492588aa0ab462f49239f8a0ab47694921807214546ed881710321c743d7875d19ae217407e882a923f13241c7491d854a3d2a48ac4cd014924460cc81fc921f024c052490b81c600aa482c9051216250c07f893c921703ec07e8950920b25244be80f912a915965fc827d02461592481c50b08f92406073812c8acb13f417b85370ac923e628f8b5491ef0c1413f44a7894e223a1ccc3710732045a477c29505423e72470ce8107823fea46fc33d2289235e5218dfc91a73b444698eaa91370fac34a9339082921ae07e83090de60d3c5e4485b88da127424f8117007e313a428c05f00b6039241cc3c518bd1fde7778e851ffe1eac38b871f2146206494384591fee14bc74283c321fe19048e788f88f5701341e18131005e01ca3c8cdf908911e2e28e916c84d70a64135474b80460452399c16501c91c6e38d8b370b122ce2397c2ad25951c6e2c6858f17ad1c2e95f8e468bbf185c38585dd07c3177c1f0470b976a185a01fc03f11c11c1601f92028dbf00fc47b453d807e14f236cc03f10a1197e01f865e8da700fc87446cb807e4e72350c03f26c5196601f86588cf300fc41c4647807e4da22f3c03f269d179601f8ba68b8700fc60d44cd807e4842265c03f0bc9132601f931a898f00fc7cf44b7807e390a21ec03f22ed107e01f8f9087cf00fc66d43e1807e170a1c4c03f0cf10c4601f86a0860b00fc2f342d3807e48b2127c03f2469078601f9126837f00fc127419f807e425a0cec03f10b5066601f9110800f00fc0034193807e226a0c5c03f0f21051e01f90b281c300fc0704117807e1b7a072c03f033d02d601f81650e15016601f88e1076d)) (q (ReplayFast.packedGroup 6 0x37e444c8251012223bc27c920d0efd23be86083b8914327bc96d4739927e25ac187895e8d93172c02482850d9217141eb8255109a37e444c8251241a1ce244ccdf9032a439c31d82f68e731dfc69c84f90e6b004430046c9877a16cc7388f3f1eea172c7f28515105614c467b463f804a010c053816f127518d602185c50462029404686028c4b090412a4607969e0f5a301c25104a9087601285010c6a051c10e460187ae10641dd45b193be0b022c9c1170a7a18fa179ca9505e515ee8d391068ac3149c8644557844e08a4790451f806600dc718436f8d4e15ec2bf818a8657309c7a042ff9a560a0a16cd28f0dea18448fa4145948648ac25a41138c0e139c300404980920b644e481131ce209742d982ff077a29c452f8a6d13523c6c0a28fe51a0614543aa88150aa618947e58a31216105162a483c9028a0cac5308ce914d50b660248c01198d076e89183d68227073c0ed8f3e80930bfc1de8641009219d47b590fd23f6044c46c8fe51ce23cfc681935b0eaa3f5440a87391eea41bc5cc851f14c9044e024867523f6190417f83bd04ba16cc983863302262a2412bcfe51ce23cfc2ab91d51055044e17f804904ba4c1c31989af0b6619d48fd83bd1fca39c479f851504aa08d46d48f7504820b62024c2ff0a9215842b1855d00921da444c8113153222844d68a9b035a16c432982570326164c5cd42578a9215842b185b1153626b445087690aba2a7c2c5836f15222a3412b915f03161a4454b45b1a76e1b24709411391321da402482ff0aba158c2b089af0c66463c08987350c0617bc18488ef15a62b5c1ac858b0b61044e0898898935f4e4c4d748ef961a2c441ac858b201d044e0898e5691330124089909c848b024403dc2452401012646c8a6d135206b417f856314de15742b081130a920ef47388f3f0092194c532876914de226428f807b0325147e5368a5f1c0229ca024ca5f1fd22994156851f05521bbc4438cb500921c62436cf25044e3d1a39ac6090326227c12a46198b0209421f0c65d0ca621b217fc2ff11b2392a17fc2ff07c2172654e8509953226b437581ad09b220143d292ff15190f8617f8c010e6a0bfc1f08a8f135a36ac28443e185fe47ec1f08c010a131da40e789ef0ada35d430c856b0b9237921f0c5ef1b922b944da8ae1039e3cfc37581ad0a122b748e988ee85ff0bfc9db86750a920f8454c8e910b962a6a748d2930b1624d454f43e185fe19d40898e57198d0bfe66382ff1ed643f41f08a991c27384c37d841f1511384e54d8e13100a1e9474a8a9f17322a221f0ccc705fe0f84301c9bf1d2e26ca17fce9105fe2a644d6860312b10bfe3298e9105fe331a74bc34d22893a4648d8cc68e6b073c0ed8734998f073c0ed909c91df4184477901d154914265728a8f0bde142456344779df241bc23a84770a86374a602ce711faa0f047e549ef9ce23f94471c3c51f9521b60c984c911c50dfe3d2837e8c07172c54d86ef1a490f8687e8f6b0bde3c6c1848ad11d224e4c1f086fb083d0f8656b835910d90bfe012876905fe26fc49f83e1137206c432985230ed246dc09e85691382062c30f853b0a72455c347868d0aca1fe44d889bd1cc64f043c683430c06430c4f742ff8ca600943b491fb05fe0f862ad8cc70a461da41f0861e85ff148c3b491b7027a15a40c5861f0a761a3c2b28c05278201bc17f4e9586fe2a32748cb99272521b65698ad709ae162c3fd8c0310221af44364dc99b922b9272dc5390ad1396673382291ce9395e9c68f47053e3da2491c9231e69394e695828091b3236452f4e519486434a69bc58d1a6d392e9b78e709b13107412e4bed81ca093c6c44b7da54e0e045be8bec9a9335241b9831d1c96199c3b44e4b9a920dcc18e86db06ea01f412d83d10041391680c80511ef538de3198e369c87184455388c89c7b46241944d4991f600ec6a480a29c731a442594e37913e38da4adc89f04a2083c54a895a9c6f371c0c948d3a73e234a71acacb228a2bda717cd5b1e9129561398a548fe30bec27e87f09c4300ec47d80a49c3f0a9c1024e17a4560a0a708cacb10c62bda5f9c6d717e53836698848a9c1300dc8b54d2b81ce34aa703cb550151038607081149bd31b6c36686769bcb1abc1f34dbd8dfa36f26efc6330cdd26be4d782fd1365376636d86cd0ce13726547830d1369371e0f883fc9b7714548eb90669b6b2a34637c86315312e0e5c1886316e530b661685012465129e2538cda81d703ac0738c6f04f935c62bc83f48afb1bd433845798af215f246ccd7113511e6e46c82368bcf14543cd41bf8bce358c0df4c01980236ae6d58daf861e46a26d5d38f15a9367e5cc83149b331abc5534d91883e2e2262fcc5f15a5363e35e91cc974f0dcc5d34d8da68620da6c5d10b1e152e3e5c78ad69b13127c2254d838c66228a6bec48b20c24db411b4aa78d9e1b1433742b589f60ad253bca77060626aa4dbc9b7154e0c0c5644d7786822afa6b5c9b1068227126b3cd6515961e9c57b4d6595762b2c1a08afc98bf153c56a433584de0cd43678c5e9abb005488c4d5b9ab60a9c1478ece9ab73e9414a8eec96a703540e543998df60e621fbc6ed07ed261e34493a0803f007c4c349df8bc623b209dc025027522d645b88b4920f1154483423184622d4a44dc23113bd169e2d3889a9aab) (ReplayFast.packedGroup 6 0x94c09a823305b10ec64b6895f0682257216cc2c1043b424485641358b9608544a18135171e321c5cb81b109a61b943ff8727172e06c453f80cb083202c48a68d25135504d62e582b7057208540e68655004a22ec32f82210c26250c10e83bd026a108424483b11186027404f802b01de11f42088c61112d08767aa81cd0b664b6c20c83c707fa08744018920826b04d44b78a6b1315067e31782d88243172c10a8025117617bc4a181cd0cbe19ec0908b8f1952321c5cb81b10b1e3322090c1dd0b96085401289430bde22ec0e6865f0cf6048412a86550c26158401288bb0df60cac247832d0122090c0a3814d05820ff4085819f008205ac01f850b02590486484813502422e3c654835d241d0486090886314ca28844d98ad706ba47625cecc53187d0e6637d80250732170a5cbcb9712bd2d3e2bc90d2876304a41d84b1980de26ca554cc2318961a8c6224a039406133254bc08d17ed24864908e6912e70fe4736492192423f3479b8fc7152e376a490c3f91fbe3f4c76c89211e7525be4af8967272225b21d8c0c10761123e9508c210efd04de7e681371cd1085610a896f109a37e424781cc92df172c4b782150b6625ca535c86319aa1b94551806f1c5525ce2488aa892df0854024c4910091085610a8233042a25bc6008253083225cc4b38b0f15022b44376887390e622324b9c86315aa257c5a78f4c92df073462a8215039a0f1c2e284190b9625bc4d28a6b187625ca535cc71091525ce528822f004a02a45358697095e290c405925d191925be0e68c3b18ea25bc58789bf15a22bdc5568f1b173a2c624b7c863173e2b2a4a0c96f12e60c3c4a0487f9f823eec289887e98eb2c444c5c86315ad11ae2358ad7069a2a7a1f7d22b14860fba4a5c94b06aa262a632c547028d31564268c3b9bf2122a613c29305563b124c5c993067a262a5aac6cf0a8d08562e6821490ff3f047338da91ee511ae1ac8355151908560e68215091508767ec8feb1f9e39d47a089211dc108566fc884d1bf2172c12a85a516aa029c0ad887f1a720244118846b008208542788529134a1dfc5e19226842b1694012821d071e02a410a912b191a187243fc15b04a221fc021857f86560772235c0a704aa169494f81cd1a7202441218231008215fc27885290efe186c160832d022e11ac0b782d28aff16940128c75043a0e3c2bf8215022e359c2318d78973f213443189b315aa2b5c22d8aa2973b17d45874add804a051c367922a908321043244557806600e471f432b8656155c6324a778086243c7de41cd973a172c0e6825704a62b746db8a7725c12e760e6825704a636dc2e582211fca39c47f38fcb1faa00cc96082331e7e34848334add8df63dac87e841f194929de0e685cb04ae0f5c3d3c2531b6d18fe4af87a712cd079614192af26f5073656e81cd0df6172c33b86311ed643f420f8de904ae26bc9cd81e5083a106c8a684c716cd07964d78e43171e18c431786fb04a6321c37284d10ff21f440f2914d16ce131c204822f05b107961eb8419072e26dc9ca91b314ed07362e585b3039a079420e884d25be18fc5b341e59552095a0e6cadd04ae094c2e582211a8230044268d43050a0b3439c8b9f25be2e749608391046640ac7a88e891ef607340f28376973f06c420c8b5189a62d3e3ff872714ff465c92580b114fd2b7612b85cb0b662aa61108fe51ce23f9c7ba8fcb0a6208cc96083c50aa63cfc54bd321103118fe20d863e9513027c04e88aa94e713340514a6b845e438c34b4a639ad626ca530d3c1135d292626584448427084c0514a318586495c16548e191c23fca4f7c0410595001e08580068427024c10985829393018c45549af935e2a2249dc233059518066f1906684af097412b93b5083a18049b7893b1b7a32a4738493b8c02095c20e893a936b29bc2c48a7292774dbc96b8e708c0318049da86750ac2097430082570dfa4ed433b86310c5e36f449d841b014e0ecc25889b5242625541148a48936b45345638ae706aa3efa49dcd8904ad23be0cc8cc08e6b11c4581464582e2029a31fce490c7d180612b80a704ba1bfc25685cb04aa16940da841b083a4a7c0ad81690d42180442692df1df22e7c5b34601814e095c12e86ff253e09542d284ad02b61a8420e81710b9612c430081cf2191180630082cb1e162bec32289ef16a118060e78c7484c329945308a5f04c2298a17ecaa915960bf454945b9a4f2492a16cc6cf0c5a1a5a032c3ad00c9085e10b825084af012412e41dd94da218c532404985b21804024828511de190437d8f6b21fa4e6c4f5841f0c5e18c465485b31ce24dbc1de82570e6a07722b1c0b124450b6693b85490c020124477856314da26a453786ef035a13643ff88250b72162416c8a7291df1804450ca7114da26a446a8a64913303048cd46c987ce0e3a31fcdf9076631542a082f68c03180412e46358b5e2262300c5cb0c6a19d42b0804913d618cc318862f0c820a14300863f229a2d9c1dc801b11dd18fe2d989ef04ad180647f86008c6b172c36480250ed201248648043039e18d431f825525be21345b381ef148224ec0b781b68c7f012431a86c90b961da430391590c7e41ca31ac6350d931b24312886d90da30ec11482251f1921b64368f669133030c12846c984aa169436480490b96228496f884d16ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c1a5f9c863156a29ec56490c5159d244608b82e512210be65f982f88b3f009437c859e998f0edc23f83ba996b01840964ca989b63c2a653c4651605180e3018bf2994745f45aa4c1189b630425c2c2b523f123ce5c38589170902ee11a82d107fa02ec4794c9d8d1e324e37c86b2949b0e448154a478a7a0ee250fca1f149a0d3c5234c8d804a14a42cf4b27964e2b5263ac68f126931c66989060911f1ac4357888e97e32fc428785172065109e2778426939f273c23e4ba9854e4702526cba9149927f66ad8eb31c5d128e251809891ef1454288850f1ed9220644088f6931f22044fe81a9131d31b658685891621319e4b4858912d903c60ca80f101790a667fc8fa105323b924fec88111ee27f2562c33d06aa2b125aac6b316aa167a5a8c1b116a12ce61fc8f02922b029c0b7891491ef06c459c427b84f623da49dc0a7008224ea62ac08d0189297652e89a297b712fc26184c517b5314e0ca8f5a96c316947e848a38c161a9a0f9c1f3114505260a48b6087070e0c54c44a998824adc2544c0393aa354a2a3c1170a8e1a425d6cc031539284e50982ca8cef1bf4242867696eb359471a4b23890a4942545c8a9084924f65458a9f06822a32484c51524ca155205ac191016922e6914829e8e1302dc45c43ef8e120fba147c909051d16b62d68dc692670c4c6c1434386862c8a2d5c5ab16e905ce2e5817288d71bf423542178dce4c4a05dc0bb042d242e0e3890a8acb178c2b248c5838624ca434c18d1279177e29185de816b061405a45f786a217da1c2c86911890d661c29146869b1bd46364343869a0d0c1ac8bac9897218c4f14c3f81be11f261dd06109152fbe0ad80a723c60a0a18cd2f306312f2e1e385fe924701040ad8114923b113c96445c98b920a7e4918bef053e2474755429f853e0a7475b492392462f2c7a182ab1d51273e36389ce98470f2420a49ab93562a141878a7a97df0a8414d82a31de10a361468bee98430f5c20b83ba983f3fa47df82ab1db9300e51a830f13412fde35e919e97a3435c3d1453fa0de17fc29f4bcd802a37ba334c629023a19a213dc37104f522e6012925d11712ed60b8808a97671af46014b7396e6404478782911f692dce5b982ab05323e8a5b9cecd05263baa5b6c4451e1529fe53f8b348c971bac32549db93b63d1a525cb1115ae2c5c46a89c4946f027404f802a800f078c0228006943f2db45b9833f146d0cee19d8a1e9467416c21248d188220f5a3a5c74b022a224c07182f8880f0b7c170832f111e03921a5c397080d076e20b81da86730d2c5198a4b067114fe6db81f50a7e016c20a434b94960d2c51940bd817a2342523c33b148d2e7e695867896eb0ebc638426190ca098259bc373048e0b8c0b6873294072d2c5018ef88e97004c3a54297901e0a5a599c2c911ae3c2a54ac9dd16ee23545c5432f81ca0cbc729480d91260be22f4c68d0bd1193e327880c94ff1b447034a778c6a096a42fca9510bd26564ca825a94d7094412d4a65962235dc568486f90de0c724f7c5f113dd280e5018dfc82e70f3c0b94a03948642ea4f7c1f7176a324c0cc49db9ec63c947af907f1e5d273e36786d70db62cd2075c0eb04fd265631a906f0bfd235e46b92ae9317078c022816f02d22144490496f953a276c1878b74927705ac48a492182de05a43694909850e0a6c65148979516286c19f8a8c90ff366c820901f078640ca254c691095121d6533858f15cd1fc68728d5715391f365998bb3132a2f4443a8bcc8ef71a3425a46cb846a36a2302c2550b8a0942301c3eb15290a3630182a5051a3b1a301cef105163e9a2dcc58f0c0916861f584b48b3f02a43594059807e039402c80bd005513f68d58acc88d718c46fb41cd8bc64f0203bc07709b6073213ecc9d14cd04de09b877b0f99085623186ca833b255428282250d6d01de10a819d2782172c37d86330ce201dc27e812317f2167c13e846a8b3f08540ce86330df64f042e5867100ee13f40918bf9032a1bec12a85c504a20cb420f419d80ee26bc03b85cb042a06742d9863327821bec33884fd02462fe413e859f08d72a2425e427d88d60e22130c40d01c906ee8858d78833b01dc2e58215033a06ec090860f253106ee0ce8233033a01dc0dd8a76833b08542e585b908d601dc32081cd0242182432a83891b6a09f40ce82210b420984147cca7051e34a2130c6af0cbd067694f8261033a1dfc19545b98b9601dc10a86410b66167c11085a1037736d41c181bb1c2116867dd8f731cce3f0479a85311a064754938459f84aa04d411a8fbb1cce3f041e2887e88d700942cf85a1166d0e0e5688351162106ee4318aa3215e26ca09ac46b14be273c5324121926244aa03bc5cb042a1bec01288bb02424f0427e863300ee09bc0ca81350979065e8a289be826b2a2424786028243172c09082151bb219040c181bb032e1fc41c88135229906ee1c1804503760a1460f8d6d009600cc29883c521fe33844098ca7056e0afc6948c6701aa1c0c04082d98466010c05241358b9608544a18b8f0832321c37281348243172c10a812105b21bec338862d126224ec119822f0a5228c40cf922b0f9d0b662e58215004a22ec37d81210ce218b44988e55014e056c16c922b146219e402182c5014a05ac50142d9846227bc69c4135936e16e45cb41218242) (ReplayFast.packedGroup 6 0x146c2b8875b0f5e1b241ca8c2d1d951b261e283c11f6e33dc7d646479f560fe47dc43a19f563ee41d08fb910ae0fd47998fab0072146c2b8875b0f5e353c04980a3277e202c0b786c9077a0e547658fb509364d7c32346c99f4e024c1fa880b26ce234c16486c9225624f2364c42909b63ed22b8c5711f4e0fd479982291f7115c61fa8f33110a3eaa02bc05721410f0e1e39364859f145468183c3059d12de319857c8827001c88743f59f7208cc7d58043014a024c1d0c3f91f6102d685c8053002202d40b581e086b70e841ad835715190e8650d835114410d6629186630d924cfa107c1170cbe47f444a4019896222dc1ac820f049a2394082809d013e009411084af0d5e1ac40b4816f02e215c400c81831f9a39a43b483f50922122c8fe83c708b2142c7e38c7110e224bc297804d074212dc3de80770eba10946818413123e3cda00cc4b1041e23941ac824d116e041425786af02e215c40b781690d62027404f8019004a08841fc8d5f1fbe39b41fa87690922122c8fe83c708b2142c7e98c7110e224bc297804d074212dc3de80770eba10946818413123e2ed23b4c60f0c12197c44e87b48ae334d486991fd0cbe08cc045401986b204141268e75116e3fac1ac820f044212c411980191e82340c3a990a3084a10a420183c709d23f621fac20f09620ef4214823300310d66107824d11ca26f445b8fe51f963f9c3b4809d07f23f7425786b102d205bc0b88f2716c64d7c69a83f107ea102426493171ca63b747f08b451f1215c47ea8f9d0bb206f41ac49bd916e073c0128b2f013e02748fe861d112a178466f48e5916e360c2be824d041e12c44728fcb1fd205c460f8edd153a115454a48e5896222dc6c1857d0916009447288c3157d2396107824d11ca426c0b889bd051b0a346138ea51dc526f6107824d096236d2472c4b1116e360c2be8491091612bc465c3c718e11f1e1e38490849b093410789ae8f6b22942124777946610a2133c68b237109361078c01041e22dc01286f50c6619c4307824d01521ddc0f892990032096a126c8b70dea18cc33886090c1e0dcc1078025022e227444f88a50eee09348f187b504ce2fe400e8fd08f6b0ba404f809d1a8d1dde3198a888be31ddc11e436593720d945068bbc86cb2a741878b76841f083c0b882330581083e2578171116e250c2588d5703922694165860d0d621abc1b2848b0f6a17c4042820f013e05a40b7870500ee096a107c02502762cd410785830c6a438a2f8c5f11712329400e814b05051ed624583731b8d0d960b88d5703920b2c35885ef116e3f8c2578dfd12860a1411081570f8e21346a18ef920a60d941fc84af1bfa213477c8d4319ca232c3da842d137a4cdc58547b5a0862d3c9af82ed125d0d96110923b03a61d643c984af0d3a055c7f98ef5204e0d9406b88cb0f6a10b44728b0a8f8f2d1476e8fbf1f963f8491d8e1f01ae1f1a6abc4af1bfa05c445b8943050a12c40ab8ddb1aae0adc7aa8ea91e6e3cf46cd80d71c120ef42488f3e9aaf22dc4a184b11b0637940b882850d3a055c6ab4de589162afc6f1c0251185376e2578dfd02e222dc4a184b1109a33946a18ddb056e3c2c24883c71c19376e6fe82cb0d621abc758848b1b8f38346fc863d1b6e04ec08b4dab88a238226cdcea91e6e114479e4d75820a1da2593c86303622c9a10fc89f043d354e18f8d5290e317fc43840cb8196465c4c748b78b9635d495e84b11b36009432986f50852109445b88a9022d366e2e58d75257a148c01284f722f21b226c4c22f14d5360e36391f49aeb12bc2e58d831a4a13dc86985cb1b0612c421283c91ae934960128d249b07172c8804d77863e389c18e4d758bfe096a6abcfe91f963f846ab8edc9adb009445b88c88d931ac435784c90d9135ae129919a96db398c5b64bb59e760fe47a045c98096337200cc5c500310a3e0b7816919821b7c03b412180fa01da00cc5cb004a12c4129812109de13c429480190b921a3c6008d53051e01dc6db8e1b03ed172601281210a5213bc27880190dee12c45da81170b9218f46a9cc010916073a2e4c6f7004a048429484ef09e200641298ca513aa01dc147c105039d048637b8025096204842e48d6b23fa18745d384c90bc627546a9828f1b6935ae2e4812123d5172609084b102e21722090c1210dee094c3578b99194a01dc0b8816f02d2022c36f46018a36180248fc4270a4e247a6b3c03b0879359665380e48abf157c5534d5b8c7a0c725cfcddf0629101e1768b9e81d7101c0754ceb89e613bc6754d57806e14742eb4677879610a223dc4850cee4e6c457447588ea11ec08b8d39893a336a69bc3db230534c63ff817f230123960d58627061e2c92404c6e30b1248fa3f7c59911c9193e187864e8fcf06a403786ed061e4c24927417d8c4e19f421692450fce1fa43f7880902fa4592694c0b30352468c90e488da37622325a3c6eb0dca2d1a692c8b7126908262ba820894c3298460049038c62240a67bc539079249f266ec03119b9177e33183cf0bbd1c362e5870c8f231e4446b4ce188d232d266ac053018932be2ff8415031e06240ca8caf096d03c60c780f097e716ac3484215a0de14fc10a847c82bb068c0ae44fd89fa2a8a583c851127126d669b89b4957f12448d2848a90531fbc4144a8197e62afc5758a81218a)) (q (ReplayFast.packedGroup 6 0x16441f485b3213d07b628d85732056136c0f684bd096a1a7424980a7044220cc3a98757214a20742c885b3084a028c201808107d107b68158e8b0ae63fd4114875f0ea61d5c851881d04d216cc0b7816909b6060c6ea8425077a0f1c201901b0bfe01343c7839f1efa14ac6604055830601548154113a4ba443a077c0c707f23d4c07782051ded03be65580c707f23fd40898fcd053a08c47c982270086060c8198bf10d4603bc7d48233122a06540f68e8b19e618120f6c0a702ae3f3401781310bae40a44e8812f895e37f2089c04307ba3fd41188f93044e40cc07782af1f5103be15580d50ba609b2069c5c50851031e811874b1e0a14646f980c7014e497405b904b09b6015474d811301a6414425e86b10d5e40141198f61054e03bc1de925f062210a2077c2212382114407d90450b9217848858f8308c2066443881f881a7408c063904b014e08843a58f05200a03bc0694113a00a1d2c78280a71be6015474d82331ec2136c1108e1f054e1d4c3ad90a30f5e03bc82884bd0d5e06dc089866711923f7c09889a08227136c6f980551d36029c248848b077a0f1c22c85eb1aaa40dc4388a730eaa01340f6920881df387c3ac880f054e1154351872f02260ef432092aa81a708cc7b040c7a096408c802816f02ae1d2c78280370a3237cc26d80c720a2015474d80ef072211443aa90450bc204bc2dc8f610452387c3a9875b21461cc4069848b2216199c0688fdf02620402069cdf300aa3a6c0ca845908c240dc02680d28b7317840b78df3008608cc2dc412f854e0a747b087831fbd03be6f980551d36136c8028157004a04bc077892f118611942349045206e035c1e08e09050a0a9c8fd8f60825f122424583bd0cce3f7c14e8131122501561e8805481df065426d900502ae00dc6f980ef208a04bc2ee8fdf0032042448a80431ec1177682280d70cce34fc55f83bd0bba38243c182a71ec104be26d877d0d9e26e43cd8abe81df11640ca8461206e01341e083950f52428c069c39d0f66100c7c182471315031e81184db200a055c3a58f05006e14646f98df11bea115415586a30bae241c8228faf01de17b422584490ba212bc23080ab1336283c5f190370352134c06383c10ff204bc70480d30e251e6e09886671fbd1d566f9845508a2412c82890450bc2099c5f6474b80821cd60b890928ba305bc653892e8b73029448a808d194d064615685170ba2114c21f87e10fae1d7441a85b9106506160c88184816b020c05a421f838a087a399c51324a51b6e36d8b068e3b020c49d432f8daa0cba366c1870d9909ee36b827a88e7016c239424d85f609320a8c1511a1d1c664c78711899e220219ac8830669084e10980a68dbb431c5be43e18a460f822b2c02512b50dce1b98e36894f148c2b24017802e1d2a0c2c185094d17ae23f8868865f17ac19746cd832a1cd22d1c79b1bf106b60d690be880b02cc0a083db02ba1d043e887ed080a1af441f41a59a6248c20d0c1a1034606944a34501924e306a1adc35b15ae2a7c1a78a2e819706c48df80ca849f340424d850126be112c630824e82e73c3c77d8f1502e632641fc8f091a6a024c26d92c526ce38ec1ba8f010b463c4c1e786590921168e78a8efb04463adc778822916f50dd61e387de8447010c119890e83db100c1ce417382e63adc11981731d6e3c5477d80430b4505ce78a83751d863bec28c82231c7616cc11288850eaa172c40a8f1324a605cc0f643759e2a088c71d85b30b963c4c3668eb703da4cd47808375059d1b3677d82231c76172c78983c51e2a14642d9822d0c4a3af46d48235113505ce78087a702e636da2d4c03b1219088e2d4807c82e716cc3668e3b04823b0c0e48ef1044605cc78982cf1e0241bc9678a5f11a60b7414f417382e63b8c16588d88d9b16a403c417382e63c3a2d5c04d00623374833871926b60b3c0d487530dd2458499245a987a23c3a2d1c3f9121e3c222c2c03b121d07b675e85851df614c4025803119121d4c84081ed0eaa20543ad871d0a2a0f14938807126c2172437488da8b0b3c541bac2291de10dc62d5804f08410c462d18310860342dc38884150d9e4cea179cbf31669015685089f500a60154497404583c6011405b805b00be24ba133c5e1194d08161198644833716a41334085a25e13dc1794083a57a172c2d9819b0daa1b341ba8301253e088411786b30306021404183710b0a0a141028757103a352436e8e291b2621241348e2286e30dc41b98dd911720b0c49e8c028dbb23dc02285310eae1d5440e88150aa60f146228c1915522e7461b419b8e664a7c68b804503c61b740cd80771b11212668f8e228e67446c36fc16b02ca1a0e6ba86de8c0b181412e406d80da0dda0a1c68304ca050a1a1cbcd21421244887805500a606d4399433d868621245bf8b21067a2dc2424c69d10920d241aa8b6a8b6f08bc1218254880f4f1c58443059db6456a075c30501d50cde0728337080e045a17fc1fb09f60bfa07cc0f9216a286a07cc0f90b6d1b1e5628d3a85c3149448b427b8d8e0b8413d47b58c2234944a1478b804a184445947698dea3412364d0fd1ed63642323c241045e026a157c233055e07022b8c4550f150426150810887eb15b489e807687430e840088013002a00ec0208e6507ea191c7d843f587ea3ccc7d580391f72) (ReplayFast.packedGroup 6 0x13247a285e4899712b424f80b709951986222910b095a4972236c5cd0b8a045c1f386610b96108440e825308da442c00e86a124b911b6236863907ae09e46a4828e903b0f9c330815b0db2196401d903e902b17342e28117093a12d4264816f02d200740ad80e90fbf094c26547b3883a01f23c0c3d308511d6e3ad861a8eaf434c27c90d314b61b2a1eec2330b8a1d5a1aac3dd14d22bf41aa8aca87bb2ba457a89630d722b2a1d9c78107660f740a6869a8f3706bc97a439f807605a41cf47919dd6401c2288ff28f0300fc1da477d8f4a4bda09cc06f03521ff43ff87370e4e04e40bf82d48ef300fc4bb476594164d2452c406583de0192296c52d05b51d7e51c833f16dd1d2637187488ba315ec2e8475b970a1bdc11f475789260b02127cad510c62c3a041c083049d0cde041833685ff020c17f42678106099a179c08305e5038604180e08687020c1a1428f81060a3a107c083041d1d560418d388e77020c6b3435981060d62364c0830d91177e04185de8e6b020c52340eb810603aa398c0831899085604182148e0b020c65747038106244236cc0831229151e04185468dab020c53946d3810629fa130c08304c10e6604183988d9b020c52446cb81062d3a350c083124119e6041892e80b3020c02c466181061b3232fc08311dd164e041859287c3020c1f0465981062f5a326c0831ca5192e0418d708c03020c69545ed81062c0a2bcc0830af117ae0418d908bcb020c66d45dd81062cd22ebc08316c9174e0418af28ba3020c5c445c9810619822e1c08313e516e6041885a8af7020c428456f8106231201fc083007d14f6041853c8a87020c36c44cd8106197a265c0830da5132604186a0898f020c32c4493810619e2233c0830bc9116604185c2887b020c26643e78106132a1efc08309910f7604184c6873f020c21e438b81060f9a0f0c08303c1064e04181928317020c0c541178106045a072c08301c90e260418d6486df020c0b28cb302d600fa190c2b92109071604181c506dd0c4612f85ef01e6026a16ac1a923890b260d780b323460ca2157c56f169229ea0f9c54303e50a4e148829302e50a1e62f8ac684f323ec3b2426d8c1a18541c74203802a09e46a341fd8bc21e0a04dc2c900a20b12016cee5005a38cc0828eea805b026c7558eef07f200b204dceef03fa089475f822104063bb41e2851907f21634774864701361b2c75c41fd84063bb47778d031dd634840fe8ee68407080c775426b80ce095a11fc083196d087e1c4848e8407136c2e583cf085107f67728eef07f20dd477441e98cc6095a0d0c2492335060e14d8287053a3a9a097c1a90e76485a036c53100d903fe4dc899f01fe26b2083c1a112a62972045c6290c95020e94f82330106022a081c4db078e12241e3925f0822103c1ba84db08c211a423383af020624dc4978d3f092224dc36a877d00320d3495085828207223c3c041018d5e1ac40cc40ef8a7615ea028c0430462432c11984ef253e029448a808d00a1035625683f0818f102486d4089a55a159a02ac233014d01466b18604809732b4805402d84463ba2009c5811b1a1dfa006c59b047d002e02a802d01de146c06383f900823bdc097805103a61d5c40e8759101e1d4c3bc90a3001640cc01d8e8b002215cc7fa8c7704d240a42d9902b09b6375421283bd078e100c80d85ff009a1e3c1ce839f1efa1164295844903fa3ea4166826a801703bc06383f900a2031c1fc902b018e0fe4005902901de01540208ef700763a2c016812f0a36074c2b9804b0eae20743a990a50026136c00684bd04da12d434e86150c1a02241c591af0c023e4c0c7821f0b661dda006c4db0eb61cc43a981b902ae040c08393bc8017031c1fc80ef00aa010477b803b1d160054016812f0a36074c2b980110096002c3a990a303720e1c02384592056136c230901b009a1c0c1ef839d07460ef4295853308423df42ff81f880171d4c852800d0016035c06a90291f52025c15984931f9a0fa46198403077a497c815404b81de031c1fc804b00a308a47fa404b818e0fe40778055005a010477b812f00763a2c28d81b90ae6074c3a9875b0e62012c7d480d500a204040ab82071f2602241018ff480a317bc098902b1f9a136c3338107153a19345c5404b80aa00b4077851b018e0fe400a80411dee04bc0e987531e4600ec74585e317f22f0c19090f91f26012c7e68131045e271a025c0c707f2015401680ef0a3600540208ef7025e074c3a98f23064243e47c982cd210200ec745818305aa0b7c7be804b00a207a480d8235273224bc103c22f014d015606383f901de01541428c9f1dee04be1538ff480ab031c1fc80ef025e060c02a81ed02d205bc38241ed816e01d2097c22510ae3e4a02ac05501de146c06383f91d1600c40e98757103a1d4c852902b09b6028c040826c80ab03bc28d80c707f23a2c01881d30eb61cc43a98f2300aa40cc0c181b90ae6055c0b88ef7004a3fd408188571f2602241038203041208d47d483210bc640ac26d81070202034406b8bf920520acc22485d10f22119405e898a820f428c1c3813101ee3f343338d3f09160ef41e384592036013438183df0739040e0ab81070206035c06a813120523ea48158fcd056604bc41d4055818e0fe407787351dee01540f6426d8ae612f425a869d0926))) (q (q (ReplayFast.packedGroup 6 0x33b40874071806e015c04085e10c3a199c3318d6f0736310c3de871f089a324402091de806f015c04085e10a2614bc33090a31026041401b861d0c82155201bc037050a19843de875d00e233d46074071806e0a1433087bd0eba20ac0418cbb07f2333a01bc2850cc2428c40987bd0f2e1c7c289805701021b040bb81810d76130c0fe82bf056e041401b8115009a04c4634802d18c60d9c320807119ae1ccc95b887b061e1a74118836106463172098c6610f7a1c7c3d580831ac20fe46b94115810630d41fc8c4680af045433087c100ad045604085231c4a038e041800a80af020429386610f7a1d7402b8ccf01c6020c6fd40e38aee348c3a580911b2e325470f82a7044220ac85e8c4680af19843de875d0102149c1fc808319761d2c6c38c7f0452387a01ec49d19ce13146dc84e919e630a2002c0051b66020425f803d18e6035c26d8d7b01c634cc2f18115020a015c61487bd0f7200bc3ae87dd0882139c14e8cb10f060adc6ac813113c50a7614e81d28603146c6df429d9af608a46df411581020a9c14e8cb10f063562071c0051b66036c3ec908900af136c04084c3020a30a40c89287077a4d746dc403d800a36cc02b80db0fb2422424e8ce701c600f461440e381021314261804d03224a1c1d183bd1b7214ac8bf405781e634cc071808118e6010408a82b91a650016002845100ae1d2c6454057800a1144215805701b61f64844834280af1b040bb81810d76015c01983c1073a01343de90a30e3e1d7440983d30e96318c0e3830100863144681873310f601c2180c4db07820e5c26284bf07aa08dc21c843b0602497c23a8ba2887702042f784c102ee1aec25f8bd5174a120c23844399f36126a180c5a702de0c0413080930a150f5626d84c1098612fc2308bdb17ca10645f38c95093616240498be9095e028a1e9c74b01023244192c3cf0cc64aaa02bc10500ad02d65e683d280af1d2c6044005800a1ea485187d7073a1274330932700ad001604084c109860c9499380db087610e400284e70b9e0e541de83bf078202d403e8c09183a310c15c93aa87a700ec36f8110816b02046458c3d1a8a01047a782b9016a242a192c7d921120e7424e83250cc2015e02b83438cc2127404083d30996198c1ea8ce30686315a265cc91007a33fa1e9c49d073a30541e98c43077e0e6a1e9c3d301010c963ec9089093a0e74040832500ae04146218c1507a7148c1e786632279015e61e8cf91c320f4c02b43f58cc60fd2231c463022d131e2e68116893f0efc7124475810217bc26281770d7612fc2418a07203a2f72238cbeb203a2842230c4c3097e2f4c26184bf07222f7a227c5230b8e062c21fc38b0ad5035620b80d487370e6c0c88c42886b14e41e487890101036e2ec80db08810c961df87bf0869089e0818080832313142619322821f32441028cca8103043c6d9810f1b7e11d426d80811af61a8c19281910452089c65882311a250c9623a810f1b7e02046bd86a302ae1d2c639822f046632c401a84ed0996020c6d64191898212fc59f84af16850206087874b18e611d42608081008632c40c88753214a1f5c21f8dad0106369c2bb82071a25064623a88330442029a040c4db097a1a7408784751b7e145c26284c11f36369c2b980a3010202341f490a51036029c11085910b6645f43bb410f8e96043c192847108c2024c1ba9367032230241e08c78832334d41de84db08ea130422a849f089e0efc1e08c43188e30e4263843f03221f6460790890a4a127489e8c14889f0dd423a84c11bc2113c21f87d7106a31dc6c04461821e11c419284db08ea13042ee83f9186a31fc1e083c508aa372c6fa84611bce06448668cba88c3130c25f846117bd17762388325077a497c64a8dfb188e0f041e28de11c4a104429c8d950cf211d426080b7014e49b41108e0f087e1f843ed875d0f8620cc2bb8ccf0462348a238c5dd064b041426d8475098612fc01b9167064a113c1e3837517a611c4230881587f2383a192c475006e459c26d8325102a020c642481588aa15c424f88150f510c9623a803709b6126c22a8324902b428c1ce8c38893732541fc8c7e864b11d425f8325179e0f3c0058e24889f136c23a8c791ba2378422a849f07f2372a087c475021e30f4019881d1916113c40a91670ae238143d4849b2146438c1ce84091bad20561de83c1078a375c40a8e18903b38741fc880b1bd900de0198037181120562048cf70946108426f803e821f043c2eec3bd00f9113e70e83f91bd9043e23a810f089e1154702928d1915043e70e8475021e322c01b916707f23814250c0831bd9043e01d8171040a191492e810f198a088414291c0893f130425f849b17c1127626284c313050e2624f838888e3130c25f9167265a2f4a179c5dd05e61284348849d0a8a11c2192c3bf064a1efe7ab839a8997344c6d38d7b099620b2382c4810dfa239a330c3bf073511d623a8e2c89971efc2bb447588ea334c6e283f9044637fa1cec4c5098601341e0839c88eb371423a83f91bfe024c85680831b3a05cc70a8e1f08a21d4c3eb932688eb08a46ce432f8d9e0cbc17a4471846e1c12173c2ef05ce01da237c16f02d20784350446d87ce11b4367881487cf17342e283e709be19842f2825309960654237847108e917960ad80a7095a1322265c43d0996) (ReplayFast.packedGroup 6 0x20409286a081030eec2958cb916ea276c82989090015018600e85a902b61bec01285cb0f4e01dc18a8ddf053a4e1476d887d077500ae2e5802b083201840e3814726ee00840388edb07764c1c37d841d0b8a045c18a8cb91df100ae0128061010228dc0e3814700561bec627839b022e19bc0388edb07720edc20d841100e2181465c8476810301840e3814700561bec0538091073619bc4f589190f4e01c476d82fb07720edc501841b17860202048c0a700c2071c0a3802b08324ddc010930700e23b6c1dd87a714060c52015c207004a024401586fb013e085420c937700424c1c0388a451db61dfc10d83bb0b4a090418a8117065a2d2a10ac025012200ac04f86fb189e0e6c08b848f0cde27ac34786991db6132418a8ef90771051e0e38919038e01841e38c4f0df60e6c2d48215057608e408b839906aa199c37d802506e20c540a3845916950e663338025123229042a28239009e02a471c42bb8df60ed210ac6fb0736156c4bb866d0732499c6ca807720c208520e3c5cb038e0aec37d806107360e7c1dac1030ce10e7e37d8061038e313c15d839b06260144333906f270e2ff404d839f075f0dc41aac48908360ed215dc5cb0df601840e3839b018e0a1432080250cde27ac96182b30576380c1d7841b076e0ed429583e71e6206341ea84ad118609f61aa8eb120a61e44114827d26de0e4474443d5814e081c110833113b6349c91d92131b7640321d7c0610df6071c1cd89eb062619bc3098c4f2586045c012842107aa0ebc71c43d58842104465a83d38cf212f20e3c0610df600941e483c7083210749bb89eb0cde4b0c17d831300a2182c309889d0b9212cc25e892b0d2205bc1d58cb50d4219e421e8253038e0e8e43681dc80c3018402e8679016d0e7e012889d1985031e2bc80c6873b1e9c03b439b8d9e18c439a438f82aa03921b3c1170d22192a1b0d02707f2410a1acc6630a6a139499e83588687183c304889f17310cee44b833b14420d1455a433b869e0cea19bcc2b18490bb64d389a30616268214ec0710c66150a10cc19903f1071e121821880a7178c0298615038e0a0414e801902b50a76029861500f60c7a0e3c14d23c6014c30a807b0bc635dc25880191aa6097412a824100ee37e46ae827e80a7178c0e3829d113a1bdc03d86af02de334430e8117066e0bb413882eb0cf210f403b8053007600aa19bc16f02d21bdc2e8807700760e7c42b8bef066e094c04e841919a90c8683c9156853b01ec2f1829d0c390c0605880ca857f25fc4398b4c853b0acc118c01904b9083e012889c83d300fc9bb417d846a0b4444f407b8c12183c30886f5004a05f434791e300f6199c1078019113e461a03dc17d23c61a3c1178091217a01ec2e4825682fb08c4679817d03d108c60be829d03d300640f48230853b0a740be8019217a0234302429d82fa0094304860f0c221bd4117928b0efe024444f868b041e42f412b423180e209720bec66500e2009425886af15161722001c00302f9089e0018826844b000c39641fd80061c4a0e8c003100d06463068615114906060c5823e82ef434c325865723f904c620880e4822b24c42f540db8dde279c79c40a380b21a42050cc6508b102066188db480e3183c012860900e2199c44e8d990b9101c635786fb0c1e0094304889d099a045c20f862f115e02040518583045e0244050921b00e1028e053870904a607dc03b40818df6009444e81170c5e107c04086970032161412b40818c5e08bc04888ff217a01c63fa807680b309542d6831480af19c449886331c2d001629183df071d000e00184350009000e001800501020c946eb4005800600146d18003000a3774051874b18f2015c6e8808300e1001608a80a300b202040988005044e35a46628e050212322c0208171193e0c841428d4519da336406d40058262089c0024115822a04c61138db2822b028c04082271c32001470280571916043e15e8c9e8147028c2d48003020a375a051cc3d0006089c61740719b960fe46f040599956020202bc4512652217201ec5230a72323a01bc061003a01040b2816b00b1001625083f91c39000e00280031c39001601b83f9000600147028003094100de6d98003806e0ef4001808100ae177c33185230102178426d925f0d5e1ac424380250145000e01b810f00e204546d3803d0f7a1edc3ae87c30005045601b8071077e002a087c49f1b7d01c60418057806e00140408dad077e0f047058c391c1e0fe46f380570e1100de00280371b5a01c440a8de680e3001401b8071020a30e2038c005006e36b41118cbf007214841ce87bd21461c7c3ae87a91aaa335c83381d104420a1407e815b22d2321201bc081006e01c461481910f7a1edc3ae87c31b7e000c6d382231962043c68982251a060c946dc410f8986191c2c0822f19ce1eec62c4003898a13042b9857707d2344c001874b046235ec6398cb1054e0c0414e40a3914a118a038c3d11e9e00ec04085e1014601c427090a1179a053c0f0407180760f447a780a3004a130426184bf17a610845ea8465088602f433c4057916e177a01bc105006e0204038828500ae0e6c62187bd0e3e1d740878ced1ade07f466540578102015c01b8071050a045495b83cf098212fc57084ab15bd045604086670cc635bc1cd8c430f7a1c7c3ae810f889a)) (q (ReplayFast.packedGroup 6 0x1d6009809d013e00940038059062a224c20c82530d41018602c85cb002e199c03080719a920f5a030c5cb002e0164333807d16ce17142e4867b00e217bc17d800700c22a3c5738351158d0186573837b158d016e6e0802c80b3004c2e5805913d618cc1298631002e016c20c83d7007601d46ae91c308de02da02dc5cb00b227ac317801304a618cc0fb812080b3004c2e58253000e1bec082807700b601c476d8060808f03e407f40138b96028c02c801302b623fc00b86fb011e42842108257152e02940208b67016a01c41ef86570b92011c9a992fd1cc6129498a404782b6011c56d887520a502d637d866f266618b46c58ada811f004c00b808e8147016400980170b82034c047ce2107ad0166009815b014e23fc003841d083612c425690a1011e170427a809700b1023e00380a7083a004c47f90a10df612c420d85e50b96016600b892316ce1f3458f87908027136c0038013002e17140e082390cb619b401285c300b2028c0c984b28027388447f807716c2172c37d808f0caa0f7c0388e2100ee23fc2f58007014e005c491861f0026136c4954013a1ea0cf425687f718262d62003c5cb0026001c47f80170df6009445d8255011e02d436484db0176001c01280131176023c32a8017014e095405a86250c26158437d815b11fe108454b85ff19660d9c32581f10b6102ee0038025002622ec04784cd014e095400b80b5048e056c47f841d112202ec0f8812d0cf102ee3098071004a38e205ac025117601dc05d90bc811f23fc37d81151c4201da003c01304a6031c03b8061016a171412986fb0026172c063807700b6005c00383d7099a4c04448841d0c160314011808f013a442c49b40c584a6004c2e580c700ee001c20e8943097a027c0f980c4818f172c119938704a61714009807d07a24c1c31790fd007600944a8828f042502d60098419000e0482040c4150bfe2262009c74b0026172c12982211a92014418982850df617145fe808100e2184c32b8667016a031602281f4816b005c5b383d70df61904012854718ca1b2c731844515b63ac4829800b15ce2a9453e8ac7156e24240f383411eed02062e58051270e004c04d80510b8a1bec5fe822f0b96094c1898017004a020405b925d03ea23b465184ba8103004c117809b0b8a172c00b86fb004a020456e827507fa011451b4081802608bc2e58d4900a20c4c00b808107ae2d9c5998ada8103009437d80170026094c18985c50136124c00e80e7013a08bc46b809f12062efc20c86a08027172c0ad831311fe004c0408483025a1c7402886670a52196c37d8017004a17140488c650055024612a80a7048e19e2040c0131a92005c1eb4013814e352402883130026106c25880810f9a0244256864507ce09f2048c15b11fe1bec3338481025a1c7465485c50cb102060098d49002e136c5b340138df623fc6a480170842034c54b82550bfe030c009808116cd004e0098081a6ce170a009c051270e0094009866f17ea24e430c401380a20bec159801310da2ca2003c5cb0b9a094c003805b8ce224c43198ca4800f172c12985cd0b8a01c402d8007060a11cc0fb81f91b7a107c02f84e1065d001e2e5805b0b9a08cc1298007058202040da89ef09b636f2040c0b709b61b22003c0070225016e2e580710466094c00b85cd0b8a108454b808100b60b0400390aa80b717342e5825300e2108404082b9012218cc02d4091845e17340fb81f50a7e13e400e8e5107b9016e2e585c50b9a005c12980710842020415c8613152e08cc01292a304e202d420a818f0312016c39d8a37012102d61b381f30076027c048cd270a0102061828061808a07e201bc6ed0f3500863758714803f005c1e38419083a007c17d8021014e02dc2e68253063e0c7401b831d1a0a0acc47883bb009f1abc29e4037806e054c25c40379a4e320431f914514422b249128ad6804300841198021013e027400f82fb0e96107420c83c7002e009402780370566094c7088c4919360eb4350404f803e005c18f4037883a00841e38719013e027400f82fb0e96005c012809b0bde1e9c129824f063a23c44068623164a2b344af8b2715a1008600f80510b9a171400f841d08320f1c1e483cb002e0954010831d08da3be2010c8ff05f6181c1dd84f90a8200840ca825112561dfa010c679229e0e8a00fc3cb00ee0f1c3d38256802f007c0208017078e106401b80b724ba4ddc01093c3260d00de00b8419078e007c020816b02ca07a401f8021260e0af401b819501c100de3ef871c802f1bec00f80b5006e013c030816b02ca005c03b8a411c9211a40984017802e248c0ad871d0626338200bc041004a02743d3836f002e0c52030c113003d013e2e586fb003e00dc337810f13d500de012862f073600dc05b402b8926026a00fc02b02b616a400f8233078e007462787a700ee08e433385cb004a1bec1d7839b022e32341dc8691009e12ca00fc02b00c216a40ad801d002a1bec2e5885704664e1c00f866f266618bc1cd908f033d007e01580230b52056c3d3807705f6018492e801510ae05442e58e4304a60074040801f0e324b6c9098a6314ca0ec409c84d2803f106c062801f0cf1020637d802b0b52056c3d380770cae031c2e285c900c20acc92e801510ae05442e58e4304a608cc00e8285044219041de8419083a) (ReplayFast.packedGroup 6 0xe120e7c1c11626023c51681cf100a20820e7c7a51a122b520e3cafb1586023c51689c3226e2b520e0c1bb0dee023c51688cd13862b5457d913710d62b0c54e83e50d1e229c30a8863109a4b741088ba68377023c5168a7122962b52047cad5011e29c40e0845d162d01960958064811f071c58b8ad5011e2a741a89144811f023c12d896b15aa071c68588632716053c426408f92d606c40e38b17217e1fe43b98ad50376094c4319145150a4e2c1a880b1153a2134906826f03c6023c9df41c7899e028c12741c195aa29c412e88df028e2b0a0ddc2fb10c62b520d0c9c3145a2b5458b8b1306ae06ac2c48d8f2341067e378806f1a362ac409782fb1b5e09740cf920d029e078c542859b0bf1067e561918910ed04be03793cd02fe04ba0c4c9c112d201bc571417399f60d5c8f883a8829f05341378860828f489c02983e4807f102421084a32602137c26e803f0ba504f62c48748827327fc6d789e506162852096c9a70612294a02cc0591569046e09c9248822f1b9c9a093c681d31b8442186a881ab00b493a82a105163caa068c273013501c603f8dc1009900a603f89f90099005e7f38fcb002e39c4014803b121e429a014c0d11e7e005c738803b1fce146c03885b31f9600a448685cb248e33cc7f280d11e7e08847ba85e726c103460e790ca805300e401440719f9601c47f380171ce20fe47ee80930e12035403e4071804a005c73887810cee10947f28fcb248e144c7f383f900763f7420680930e12202c0b4816f0cf2055c0268fbf03c2142c449812d120203a40688f9d168a0a44704402984663cfa00bc0291fca4334033909d002e00a47f290cd00e2073c2e58fe71f963cfc1fc811b08523f742b5917309ba024c9b38537022d046e0148fe507f23f740498d3510164d9c026818b0e5e3fa2038c3bd04d608847f38fcb07f208cc0388fdc81bf007c1eb402981be00a47f340df9fba238c033822304ae0884038c9d70106202c5a2402987f23f2a00bc3bd04ae39c47e583c1002e0e747ea4017839e0f041e28fd51cb63f92002c05f263a0ba4091812b0052005c038800501be051c3b0853b0ace0ad429281bb058e2a4a038c05f1ad5005e014805f1ad6051c08d8071029e005c4ee8b8d17022ddc097897c802f017c98e8761000a005c38280710246001406f8761027a06ea00bc071000a037c0ca818702e604ac244801709e6245a0b9c05f2639053e03882e1000a037c02f8761058e0ba498e4071800a037c02f87610a7607ec17782e916460b1429d805f03f6048c014876101be01340a381c300e22a4c07d8c6f146e28d2002c05f263a017c0d085230052017c002865d0ab1001600281c3024600a402f8a36800b00a411982ef022e14ec0e18005031a0ba4014936b0a4602a406f805f0ec2156433182c106723efa014c5cb00521d8459882568053046429d814f0ec2037c026814700be0f3c170917f03f615b409e812b02460ba432081bb058e1e545478d4b130a4c7c36180291cb9037e2e5825d00be037c0ca8187038628dc398414f879a36520a3c53b00be07ec174919b050a1d841248131051a0a1402f919b049204c429d81fb05d21d848a19064826314ec0e183e10eb5049625690e28133002c7884095900602641f892e9012a0392090ca3d00fe00b208ac69b071503b6076814e82270b2c04d860105be0a0a087cd9f063d03fe1c5853d07ad03e61ae8a1681d71b1c6968d3a81cf0db41b4836b172902264e28589138101e66748ef90b7237f447888551815013676a8ee100f238c428f804d1dbe0f1407587b10eba022475482d901260fe476c408981f23222026c5cb01fe3b4c8668ea90452172c1fc8ed901264d9c69a80e700f2147c71883bd079203ac8e08ed70f520a7c02690a30a46062c04440ff9baa3b7203cc07916623b7a03cc54901fe043c1198078821f3b7c01d890d1dae0efc7708ea901ce215c19590b081ff0f4476e40eb8a320e54073c0e701d503e61148ed281d705cc76a839307f20e4476c809326ce34d40418b450206041476b8e31004a3b4c0758edf04463aa411485aa81d70f3c227835881cf17bc76a8d7907f2020c76c40db81f6036a070c54500c615ba062cb3d13960c3c59540bb861a2ee205ac6f30dca34f2051c2fb014602d401280c50176150c31989ae81770bec051807b0175031e0638d830af9031e01288b2818b1e2c4a140c1823e3a8a05dc931096e23244d740b5849a0972051c4b105f612bc4268719049a1ce46a084d30ffe1c9c064806704ae1244465848a81431abc3588116811f07fc11d4075841a0972038cc4b13b1018637680b30f3501664d883031541005e2f68f0a8027006c4e440078df6001c2e5805900c22e7c038925f00c2004c11985cb0a52171420d80590b86005c03886fb004a12cc34a82f3177d005e038806100b20bec0098233045e17142e582530442001c00b86fb004a16cc34e89350d1a360c3a6807d0e96136c365925f1eaa14a420a8b55018207d416e88d31706255443f8aab0d6e4cbc28240718832018402c801304661714129800700e202dc03f8c55083a0bec37d81b701d6234c6da4071883201642e285cb002e01d498085c300e101d6030841d00b20bec0098233045e17142e58007002e1bec0128529033e0c5403a801d0fd636d446982dd0141)))) (q (q (q (ReplayFast.packedGroup 6 0x72e2e58289056600943328523225e45e418e81cb03fb06540f140cb8166032a0ecc1d90581070e17582c0835b0acc43740ef81020f3c00b4081802e148c1fa4005a2fa020429284f30a7622dc239800501de0b0c51882cb05d2172c0d687cf00821b5461184df084903be0028081116e126404d8761008207f436a4005838613cc040853b08e600141408c610c9900166c188b701de094c0d683bd000a02dc98e41c3916e070c0fec4df036d070e3b080810a7611cc45b925d087a03948be81550d1a043a002c4f309e2070c17a800512361a9c60040818a761a3c278834d07ca15b48be8c9d079213c431084251ca202020d6c11f0ad900ae01583168313026c0898271087a0e3a0acc48511f904ce0558714824b1ad435e85bc824322a48be411f926a37549db4087800e440203ac07f120a0132036c0750c6900363788121060600343d092f7023e06bc1b480b1044a0c9c043400d81621bc43938775104a0b543f9800d24c6222c2c3806c810f021c3928d0c810f1bc439b8d0d0e4e1ca43d0882f25ee0da40d780b1023e0484184812503fa021c3b9800d06061bc42cd887b24c623a444582090ed61d9c3c9908d06c60ddc0ac8132824b1c8c686412181621bc43cd40e995b6258c03789b881a72a644ac802114e9023621480d3098d006e4e0801b011a2a6c56988f5145603a44e0801b011a2a6c569922f0f3a20440908af90bf612b420341218036023454d835115a503a600d808d1536270458681ad100a1e949178ad2811b097400d89c115f204845158211011a2abc092808f0bea18a410f8307161219f4074412593820234557811d042204845158ad31b9e006c4e089690352211c3d18801035a2c343738dcd0312121420b84ad15da04946d08b08811b02345868211228a2b4a08cc09f013a24ca046c211003625a456986e704762b0433f811905f64b4c319824d0bde0232126c6fd09b619ca08cc01b0cfe2b4c3738969138206a457c88470f3a204435483470bde023c18986330dfa19c4591867302320624733423b824208ec5154211824228ac00d8ad306822b04108823b829e096a108cad31b9e08444318b0c8423006c5698341158204845158211011e0934242823b082e12b43518aed07de4134584424d93822abc00d8ad30dce25a468d8ae28477006c5698341158204845158211011e373c0a6920504ee1b9c4b480250d4e121420b847b095a2bb41f78b09111a0f6c8278a8305662182108cdcf155e006c56986e712d227040d48af90c8217d46d2821f040608445868b0903120fdc11d421f803625a44e081a915f20c1c6d284ad161904864e08af900362b4c0908ac102e60504584821b9906096a090c01b13822be410d8ad280372b4c58a821f1456270400d8a9b069e048200dcad3162a087c51589c115f2006c58691372296218c5608a6f05f607846e7401b962a09343088af909562c241278705160210b43da801b031201f42228bbf1d39093e58a824d0c220bec56989c115f22c5410f8a2b01f625a40d48c9d15824b1c9869148849b2b4c4e08af9162a087c51580fb12d2023c96986ed10c62c34127831d1a22305c126818916024b9c2558aed080a2c22127d2d3002e09364e08af915a62c5410f8a2b25a6023c4318b0d0dda03ec6888c17031208ee23f8b00843f12c458680a310c62b4a10dc13f02e503660a0925b01b21d0435a87ed092d085e1878bb683df26644a4830f1319006e27984fb13750046008801b03de22aa010c0b10041085665c8462842715741f04211860e19a209ec1a30279080e426831d002d072e27b885e814b072c16d408d8d521df442c40438086029404688ff10ae246410285612192181427781fb01360ba436c41f79bfa026a0f9c6f3178d07a637b821e83771b6c0dd41a18d8a06820c2c18f0309004e00880128047008c10141e7804a2d520f1cd8904b9073e0128ca2810b13ac04241bf8a0e12a20ddc1bf0cbd06863688754833f0bec5304153832a099a05cc26f05e1023e0478ad5017206840e7408f817206840cf8ad5011e2c3c4e181ab16262c5c2c486f127160d4454e841715de1fbc91f884d105e054c45e8b0a8343023c587819f01722c4c4b584ab161606843a087d11a6e105c57741a1811e2c3c2588a2d09562c2c0a08afb23ee270a0cfc19f011e2c3c2588a2d09562bec5858141138606ec3a291f6833f02e458b81a1138602e45728b1315aa067c4b541cf938606ac58b8b13038f16240e0cd8f25a906ee0dd896a81732b540478b0f017228b42588b1703822a144b581c706a22a749c580b11386107420d8bfb15de4f342ce82fb109a13542fc41c792d602c40478b0f09622c5c37389c3035e41b43d18729083a0b5457241c1811e2c3c05c8a2d09622c5c4e18ad512d606bc1298a71042e1e8c394841d03772fec06440b9837629c412980b9162e2b541ab86e712d6346454240b995aa06ec53881c715de25ac0478b0f04a62a1468687230fa202e40e041c7811e106c58741bb95aa06ec58b896b011e2c3c0e3841b15dd071e1a9808f161e1ae40e0c4ab161506ee4b581af042e1e8c1a990d6811f06ec0e3896b150a070458b808f0ac628b20e3c1c1011e094c0d041c1839e29c456a81c1011e28b40d384cf038e078c63e86dc83c70bec600884d03c3479c96e863b0c6e) (ReplayFast.packedGroup 6 0x8426f841b24be001c06a80b721421bdc1298c55095649740388a51011a01dc01585d319262d9c159911f1446023c5638c7b156d00ae34786af031200aa046c21903ea1abc9674071863e01dc60087a716ce01c2010c0d5016e035425a802101c61bdc11780070842428412980250d1a22fc04682190c2a01dc301831c80431bdc00390a100fe038c12980210d1a023410c8077063618f4243873516cd0086071800704a603c4069810915a200844af41098616023a069c0d3153903c6071800704a603c454e810910c61bb415f410996f200844bd40f181aa03c44af80d5000e038c12980f115a20086047802114f503c64318a2910c60e341a783790f461d1c86b816102822672071c0a701ab05a40b7868301aa094c0718053013e02740b88019004a001c624867905f612bc25881470b8a028408480f1150104266ad8f2681c7035404f809d02e2006401288b7000e312433c823304a612c437b917d01c6108420889290209038e8be86f70832007c4c5810481ab172c00382550b4a035402184b102e205bc0a380e301be10840618679063e0c7452a82e70142044a071c00704aa169406a80e30b6e07a443c867881c705c402188ff01aa09542d2800701c6172c37b84b10c6a108400f810500a621ba082c52903cd038e49c80a11251035602184b102d205bc03b80e3040103360d28d8480ff2b1c03f80cd15c2258406a86ed0c824b7c3cd40d5883602cc56c40cd800e023a03fc863000e4b7a02dc07f00b50326018846a80830c7c00c4033a01a04247e080c9101600b48098ff50a3201447a48083020a0dd48048e8301aa114401987ad101e010480a82ad019a163c48e404182123f04064880b005a3fd48098083201211441ba80d5020a01447a48041163642c2084d0131fea1d2c016800b01260b647a4900d0106041480481091d05038e2bd80ce8083215c020802d01c608bc05381571fea14840e481030cce249c0df900901ae1144704828513fa014c41d41bf845e029c0b7816902b6178404181fd012e453c25784f1037d038e7418ff51f82042480980e320110336066872f1e9103561de807d124d033611180c98016404a033c1f3020a019c2e585c50b9a031660089af21fa107a033c0c9000e033406287b316822cb4376806700fa273420c8248818b032400380cd018a01f44a080d4818b01f41e884190192001c0668067002e028c0628b4718b5032606481f380fa03561e880168193028c03e800719e61ecc033841901aa483438c80671a8207cc26c82270ffe07bc39380c8844f07cc26c87fb100a44cc40887a5129641b411386ad132503366798007020a094c00c824b241a1ecc0338017019a1ce2125c105040503366a080cd0de61b9456b422793222f141138bb8819b13443ff88050e4e1e94066422587620892066c1b1019a02c45438a7b10ee29e2124cb2d12e21a1c59d423b84d20aa49528822844f07cc62d422592be45144b3418388aa23e43ac858f052d03564a2855103e644ca040c0d50306013415382911e51012e02582931d960202025c04b0059087e2fa90fa84272ecc66440fb80fe013407d876484230ef401f8b66841317dc1a88bf6806700cc1ca4059971e0d0402c4201814615fa0fec389089507ae2a7808e83cb4b7c00b41d99b7a18cc01892508223044484a8c3f091503661ed80d8839b257c58c8ac6838b0c2c504419f938a0d444d641319fda39dc7a182cf1fb504b630b86b10d5e1cd205dc0bb12dd021638d854f09fd020614c829307420aac764403d975a0bb4186812c806349ec59883250396148c04085cb225e005c0cf803d02620ef40e2823500623a247508e4f1c8e3a4c01c82290a360d7a018c3250396148c04085cb225e005c0cf803d02620ef47bf80311e3a3dec7c2852118660fe475d880b1f0100c629180810b9644bc01e83251efe08d459881cb002e067c09883bd038a0214018908103d626242718f5918663bf2018c0170e2e1d4c018870b1ea200cc03940858a46020419281cb002e08040424031853600c467692b3205907167408f77201e3fcc7fd8f7f0a6600cc28c8f47038a30cc11a802d05620884322419f8102067c60041c5a01e3fcc28c8f47186600b410e8258833f0adc04241938b12370a042c5cb0102072c2918085109904c697c80818b96020207dd1e901f603f451d40818102096a08ac5890035020632981cb0a4602040988115122e07f417b41158a46072c0408115026305f412481cc822b02040e583250ca6004467882570a4608d4168855d0326062c3488213023212ea073c0c31845020611a82d10102039c349818b0496092408a89af0411039e59883250396433432e825701ce092498e83df003a0a0c09884130581039e2918653046a0b44040855d0326433432e81cb064a067c05581950186092c0c583df07c219ec34880e708f207940ec40e781ce15240778059171e006c4db8b970dc616642fe8227159a18ac55140ef839603ba0cfc1cb064a020408a89af002d045611a82d10c16228c0e288528103148c48b808100da108a040c1cb064a01f429185690a72245c32e8081094e184408a8211043e4532040c1cb00fa148c48b80810a4615a429c865d064a45340cf8611022a087e4708d27095a10a2108c1cb010108260e58325002d064e304817d0325)) (q (ReplayFast.packedGroup 6 0x39aa00ac0fb04ae191402680d3018e114400a8e6f012e029c25789b481f70814119804d0ac2115473b40e99cd203a471f80fb044242c41fc83bd026e00fc73640fb81d238fc72c8a6881a739dc71f804d01a62492074ce6901c7088c4b940c7809a005c22a84511cee39bc07486d8818315ec0ad409995ce288c5a48ac6810f219413083f301c90216062867480071b8431380c1000605e435287e50b6a2102038c54f0dd201c4418884b261e27c2038c72b0e7a0b540bf9216809702cc3e9402b81662222002c0c50096001406387b5023d00160258051000a35b44d280c51b064b0c49a80850dea22fc1e381cf00420c4c01584250d962652002c0c5126a1a243458071028e096c553825d000a08bc31a842280e3021c06286f51821012e01080c5013224d469289311b061d3418a84850e32038c2f482fb0d1e19ec8be86f5117e097412d812101f608e41e3842500e2030c20a8ceb166e0f64096804b1b6904b600d8af70dde218c5dd93a3175503ee062825b013224d469289311b061d3418a8689078e03ea090c099018a360c692874d090a1da204cc099018a021c3b44099813203163078609018a083c0be825a818b184435786f5031613342e480c5002d04560d191ee8227075c4d241038a3a2472076c6e522650216367815880cb02fc032406380c60212073c5af01cd03a60c3815281ab133c18040bd80a224a2001c6e10005024e190919680eb253403a408b86ca005a02dcd850ffa21143c386eb060e0474666808b06224952012c4b321a6048425a401d89561be4012801d012605da012c4b124ba12ac37c8c9d22fa324c26484590d16434c26d89f524ba417c785802516e627744be806f1d31009602d8a5717020d145d7401d896227d4053822124ba417c05b86f90042007435781cb09b61cd4677822f16ce00942114099896227d492e905f09561be463a917d0992116426d8d830e9a3c2c86680e911a6007c3af8b76804b3d5425885ef1b820264328805b1b82287c881818f082a00946e48e990b563bf202ec04f0c22007424584db009f02f42588279017a12c405b86f9095618443068615003a072c01080d5009e03b454b81030c961d5c206805c820702f425584b1009e105c0e5801d0c2a183430880b701da2d9c01080d50df20acc20a85ff031e065488686af0e06081c089850281db105c096404f817a12c400e80b70df2072c010842307ae013c61040d586fa058421140bd9a920074306861503960084214842507ae234406a83a70152184430680210d6202842c9805d85ca078a00ec02104ba040c03d82b30c2a0af46f1809f013a08bc0768149003a02f402e8678817b12bc08a847d0d161b5c2c18679017a438a076c07b0c1a040c15986af01da1ac40b781bb16960642081c07b0c1a497408184ab0896184426d8ef90639040e03d80a70206497415986110c1a1854010825b034a2d2c09581b7048e07c421e85d71aa205540b8819a834b01ec0c8c611063905c61f58424820701ec159817080f701ec0b8805324ba178c13f80a7045e290c095827b012e3be4081847c82e31a3c1999227040d01ee010825b062a01ec92e8bf902560c646d88f31130e05c203dc07b00a60c62090c07b23f9002e0059058804b00940904149804a05220acc02502b1060e012826c82e300941a14169804a28da0b0c0250321056e0128cb2828f00942af4115804a273a089c02505f102f601280bc821f009436940fb804a0dca078c0250d4d038e01288b481ab009445240a9804a02a2064c025112502ee4b78309017500a6014886301f5001648b8031000902168918e490756331a01dcc4103f100e65ec82171409009e0648704803f3a04742801f0442038c7208e79004e0ef43a5802d07f239f40418e7f08a242c2013ce791d0a00ec1fc8e7d09b6497c2048500803f009c00f8e8501c600e401d8033014e10a425880850e3629bc06a8b9c804f008401d801f1d0a21d4013803b1cf2484c1fc83751cf9035601d80271d0a4a6c06a401f807600cc0718e410a2a0ef407885b30042007c0538e7b0a5e043c2a988190eba33b473c410f81c639040878e87055a05c4016410f850a00e430d40f1814e05c41de8e7901c6390401680f1124a3a1a078c02d1cf2029c0ab815b007600cc0718e410a2a03c42578053012e397c73f8e61052a36aa078c9b51d09038e742822301ab39f41fc8e78807300e402880d50e9600b206ace4101aa08845ce82451d02088473c80391d0a199c32d866b0b863a1c2478183065a397a06ace410072001c74086671d0e39e439780d3877a375201cc0070c8200ec0198e6700723a1c33a8e7901aa39041518d1d01a639ea06ac205005a3a1473380391d0e0a9401d8e790cea001c3208dd5077a045497240398072390411980390ac2390201cc03b01aa00e401383bd000e108c2148411081e11ac52081e281ab001c110825c8073001c320803b006639e401c8dbb0a5e39ec74080d3878e375201dc03b1d0202362e58dd480e308b453b403b879e3a02013c0271cf500ae120825a8043172c010803b01aa07b2010c02b0dee008406f8007083a007c2e2807100ee04140d6802b00e21bdc01085c5003e0414357810f00ed01c637b80e304a6035401080b7083a1dec10c402b8466038a010c0e3043a1714071822f0466) (ReplayFast.packedGroup 6 0x2e26f84db003a002c2558025006a32a40028d43002d00d66fe906108ce314c2224025803a002c2558025005b07dc654402589b6001469780168017031426d8017109a010c26d8017096200f4012801d00160154160400b859a12c420b801f018a007426d84ab056e09bc016803903de006c0188d07001626e45d886431a522eac3908bba805b12c426d801f09563c9c05382210d5e007414290531d62146c01a81d30ea6420405b803106c200b422883cb19e63912021c4db0956005c9a580c51099009600e860d0c2a1abc00f80c509b61be42588025087e058405080470c72081c0214047802e02dc03e873525c100f626d801f1e1a2ce477a402d89b61be407f8c20803b1be400e804700ea00f406286af00ce0304016403d80f6011c03a804d007a136c37c8ca90ce6136c25584b124ba32742238bc913a901ee01e801d09561be425886cf0dae0604654925d099101d601e801d09561be40e58ca900ea1b5c9bc86cc80eb12ac00e803d039632a426d84df0df21acc8be8689034206145b683c908221de201ec03d000a0c7a01ec03d09b6022c00b92510c660bf201ec031003b01ec00e807b0106013426d80850962021c54e8075007a022405a86f1069e2f4497b40b5896237241b2803d23322802043c07b0106013426d80851b920d948ae80888107136c04284b1010e02d46e0854f002e29341b2407b89b612ac258841700f6021403a80c1005a02d44fc8017017600f406c8082818312c403a84170956030454e80b5009a00f4041834f080a2f02060c4b100ea105c2558047009a00f4041840501762a3418689fa81770c2c18789e0808f12c4023407b800a136c25880a7016e09e4004842700f6308205aca4f153902ce1068048815305f408082410085025e1108060812b02fc024409183560e043cf8737119e493a046c1eb0035019e291843e800f001c033406d800e01b200dc007003502260038138810f001c9ac407f800e23ca03cc007011101de003828680e3001c6364063800e319a02ec0070e01014e0038b92804b001c211401f800e007c012805309564d7c41b8a6a80a7001c0308425004a08bc0038a768093001c12d4025800e1ac43578199004a060c0248053096210941f6806300e20174160407182ce05b40604063800e01441184049800e0314012801f0142098c89786b10d5e06640c1804909b6018c20b807100a201f410881e480e31ac43578199004a060c024806307da007c05080b7215601740e181fa80c7001c26d84df09560314012801f0142098c89786b10d5e06640c18423012a0bbc0ba911507ad012600385a10849009600386b1004a12bc0248425081210a4062801f047e1abc0cc80a10c8e497405b870907ae051422c8939187607ea030c00704b900960128049818a47f400f80a10d621abc0cc84df010e0bbc6e9401f800e102c94184ab0849002600482330a521be435984b104f2301c00384ab0df21acc34590d30d12360c8be84b11822398c0ed84230a7e2a5c16e90ab01360072004c007046614a48be874b000a0bec00d808f00121be425884ab1926167c082925d099219ec00f8f0b12c6289c57a89b900962ba403883a715b5007e26d8009800e006c002808f0dd208cc6c1917d1a921d2c17d80490916124418f831d003e21bc0048bff14aa09c416f82d702d22afc0db8c81026607f2024c007008a0f5c01f841103c501160038428808702a42c18d50807f001c212403b800e4b4a010ca2910c6288200fc009003e2bac0308ad0803f1bac431871501662b22004c95f10c6259a003c007007e3524003c5cb0076001c00480df0042014418e831f059a01fc1428b671432484c00f841b08221024021800b1d3220ac1e2875324723dea021c5451ac60f4a00fc31f063a108400f86ff04de349c0da84ad00f20eca00fcc0b1819002602184190076002420e82fb04a6007c4318b5112bd007e568809712cd0026003803b063a00241718090801300ec0218007063e0c7420e800904de21ba004c00900861074003803b05f607740108a4b0b1e01447aa83bd0b664a2c0758235003e00cc6d48f78801300ec17d8043083a0774003831d059a01447aa831f077a00842d98605173a0cdc0c7819500120cd407580328087001c955403b800e00ec022841d0832010c38c802125ae1ce46a080b509b2032c4028ac906fe2bc2021c03b00ee011447f80cf083a010c2bf40458076095c03b85cb0086011420d806304aa090403f8137033a4b5a022c049007702ec129802100764b7c20c841d0e72350405a8715019603540468b56807701dc3d385cb04663d54129822f0442008428289550d6e15d406380450075031e4aa89270b6608ec43f40bb80ee1e9c119825304420084022919b03f213bc620874b0b6604c450987f0812f2d6c0108007006e23ac3cd408d816602c45ae8b5b11aa274a041c0bb12de07144fb40678436097201fc06704f100560f98e691cea1d2c0718e3f002a08a400f4015809a005471f8e69007e39dc39783f9077a39b49b28137011a301201fce3f1cd203bc1fc8e6d010639bc2288017078604dc5d4801e802b38fc00a80ef1cee01dc734804d0e5e0ef41fc8e6d007e375460240159c9a01dc7348e7301d203ec71f8557002a088464487532146005c26d8dd5084a0ef41e384030f1e))) (q (q (ReplayFast.packedGroup 6 0x1f8c2678641159617d4001845b08ae2b34551842b0015007656b801b12be455c3ff88250362018401c858911d229ec6418ab50cfe31ac664400f9366133c01c8641000e017456b801d0036257c8ab87ff104a1fec3e587fd0fd200d4007858911d2117c53d8acd018616bc1d28415207a0f6410a83fb1596114481c4007800e00ac510400f872e007400d895f22ae1ffc41287fb0f962b5c2c488e914f617fc1ec83fe800f006c4af91570ffe1c9c00381151591001e0078ab5027e006c4af91570ff61d0c0ae80f3147e29ec0ab8029159e001c19d8d270ffa1fa401c802f07d600c4551805b136500c601f80c300c200e43208409008e1c3467480310136325c5654047822635440f88564807f1834068402f80c200d40cd85ff01ce0e5c1d283a7022613f40c180d11aa100a6456801b006a0ef44af88b1147e29ec0078ab522ae1fe43f6919d07b23ab409f87ff0e4e1fec3a187fd0fd200e43748115197a1c540ae83e3159200bc05780d70bfe1c1c1cb83a51941003e00d895f22ae1ffc41287270ff61d0c3fe87e9006a0ef401c86e9115a22c40148a3f148629ec567800f0282045465e871502ba2b2401780af015a01b401f88c11bd60f6421580d7179617fc3838477072e328201fc02f0d021a14092854d0e9e1cfc286870f01ea01ca003c01b12be00fc55a8007159e455c3fd8743008e28840a0925a808f006c4af91570ff62044030803f156a001c56780490072052c56b821f159500fe00d80390dd2257c01f8a21027e437201fc95f0362006c26b87fb10223f2456b802b8036257c0d88061007226cc0518019019a00ac0bf8092805307fc030895f003608340148a7a806b00fc01a8ad6807f00fc01c864100ee4be40e6807d09b63a7a01fcad1003600e4320807712be31ac9814039807201144af89b30352006c01c8ad1008e2b5c2c48dc3042614449d285970b2a22b445883bd19fa17cc56540398036011c56b895f007e2ad409e8a21007212b420b8acf15923454414880880732b2c00d804700722b5a01fc007007d010e20b8ac8807f011c56b803f0085011e002808e80871a74259403f959e2b2c01ec01b00122b5c01e8417159200960128808807b002456b801b00732b1c0e6807d0b120e44746402b95960bec3778d7f01b61ff4510884500561904433831d159a04ac4af8093015619e2015c2fb0dde257c92a80fd000235fc3ff88250ffa1e1c07b808f062622b445882fb063a2a8c320806900d61bbc08d81b101260354056870f0ec6205c0158b9b0b76143c2ea852d0aa900ae35f8597014900a62f89156803f0f3c0898009000a0f1c014848b003e0904121831d2272159200fc009003e00fc3a580bd0c6900a61e78113001200141e3848b005235f40cd85a28053002400c8039005200aa01cc019040d00ae3a5925d096a00ac4ef802c80530f3c0308009000a00a4000811309160f1c0db822d03aa012400f8d83022200e200fc01f0c1a1ac4357813b0b0602a408740399b0645f416288d708fa06340ca812922060bfc1284029850a27b4014403580120112019c08d006500b61608081000100ae14f82cb0001009e20b8ae6804b22f44174023836a0534430921f041a09d4368802305a6094402f8168804702fc0b4401d899e00fa00bc30b110d002e77c87c7046d0006546800b0002105c54880010012005c4f480010012014c00589591a520b2454e82fb060612140ec8b68802f006c4ac81af0055002e0008009153e006c4ac800b1692286a005c01b002e2a74000800b151e256400481af135a29d40e3812f127a008c09a400b92b2002c00040178002002454f801b0de2256400b92f70f3e1e844228825151e153c4f886bf152619048348648802f2a3c4ac87e7000200240cf40018002297c54c8017151a30044314017802e2a3400e8a99000a00944ba898110c645141a0802312f1009600e8a751532006c54681b309ae20143d283291a16005c002893d00470bec94489af0d9e008c0088168802f005c50d401d846a012200bc509153a00145468a99034e006c26b88050f4a33ec54f400f8a96165c5d040018036163454c801712b21bbc0d89157125a370c89987fd0ff21fec40290f30d7e1af42cc85970b2a1c543c687ed0ee21f2c0bd817f015a02bc00083ff08020e1c1e28513004e009424a83e91a9a1f24841801d0e7e09940a1800f0bb500961c3802507d2353485290830f521cfc2198394804f06e40de822a804b10dc3d48395086210bc890400f8a260f141c380250eba0074415822b037a0c8c007802707d21f14852880f0f52040c2b880dc804f125421b8835020500963e4883d07d2040c24a401d8ede1d74105882b0455005e54c858b12b206c48ab918b125a370c10987fb21e60d242cb85950a221dc43e580ed244241c420080ad00020e1c1e280170456077c2fa8838802f06f4105876d20fa1ebc3a885f30729003691e8ccd0c9e14c45a9400b935a06a4058859b00122a34005800d0b7e2e1a006c2d521e24a5a005ca8d0de200244d68641016201fc03782d5249e1c8c17d8773004e08f42c4800d172100263a584db003a002c02784b10956002c00b801d193a018437c86b30d1245f404d81070036014417d84df24ba124c0c48049001202ac061854915961bc440f879b132d005e00e84ab0059) (ReplayFast.packedGroup 5 0x240028ae7160a11fc20b820315e20d2c747400b84de220c0c683308013002c0018005228a01840048d270166290c25c4009800e000c0d5800b000a00341878009002a012400082fb0606023c00c80130c66004408c4019803609dc0a6814f041a4a244308ab302a219ec3628589032633242a485ef00ad00560038003000a06ac005800d0012000404b822512ae2e5c0a78048801b006c26b88050f4a4a9c001400b8012000400380030356025c002801b00e22c444b38a6d169201240e08a2914ca05340a7820d0662321c556825f22f60ca408e86bf0f09002600380030356001400d8285001201c458883830381002646e8002800b001c004800500020074001830900361bc40b18020800b002c00180970012001c00d8005011e22841878019002a007c4b388c714524874034806b006e32043cf87a302f602c405681e10f0e1d1c0ae800d1559007e46a8002803300240028007012e2284005831d00060014047800900922354640868f04de213a005c0030012001c00d80a3000a01840058049011e006496d88d5063a38444b38c171a522bfc575863d0256007c86a401d800a01040304017812e299a003c00700560112003c007005a000c002819f14c600ac4df801b138a46c44cf8277012e26a40a6920501e21c4403c886304260bec02485ef12624a22003c02d011e025c4d48003005626fc49f801b1372005c443801d00020bec003884d138a267c0f0833f136100b60018197005701840048003005a298c0cf89c5003624fc5a4802a805b24fc0d789c5003601e40e0402b933e00a60118048803b0da40d886e50bea42fc431914504264c0c3fc86430d3e16d40e840138006321c02c9144801f33ec3d187990e8e0d5c33e811702be114c905400b877a0112003c06100060424000800b25f20bec00780190076213439c92df000e07ac019801d005218f46748b5f002605a2014c07d25f229045b3401d80fa4be405c8e9f00de298a007c00b05f62134248848d036a12b46fc809d18e24d5c04f80e08017000c0848001012e4b5c426800b021604340b2809d02d605a4064809501c9002e00181090002002c94e803b00060424000809725ae350c051800b05f608cc016844920a61624582400b85f6025c96b803b109a1ce4005847f07a235048ab87ff0e4e213417d906104e2025c96b8739000634340b480651355002e830827119d20eb40b440078246049c0b4400380062b44003800b095a2b3a005cacb000600f4568400780062b440048ad700c200d400d895f144204f41578ab519062b3c33e804b0085000e0038ad7003a2b3c01c89b3001e006c4af91570ffa)) (q (ReplayFast.packedGroup 4 0xc008806106a20004004800b05f6136c02481d900460162008c00d0012003c0018005000e004417d8b8f09b60762008c0110035005603780908017003c00380030356001400d800b231a1e8c00a90d7145d005600180070356002c009c1c70035002e024800d000e000c0d5800500360d6c69380f9041a002c0098357143a1624181811d22f64a9c3f786bf0f3e28943c391ad00d9004e006800506b6349c07c8049041a002c00780090006001c00d8b8f00230b2471e8af100de009a007c09712ae00144b68007000606ac00d8049001e46343ce881100223f244ae401192da320c03191cb12c9003e00280030012003c024809712ae25b41a880150761003e0248007000600144b6894f0356025c4ab896302e6003c09f8010801b012404b800d12ae00144b680070006023c18780090356006c953879d1022004c03186ab163a257400ac0230001004e001896d129e47444b1401192ca320c4ae400d80920044006808f00c2001c001801b243a1e84412879d10221e7c422830f00121bc42c486ab041216ec00086bf004645c455d40118036001c04780030fce001404c8007000a000c004808f00360044694841715e1004600380030012023c0088b490035004600d87e7144634a420b8a24801b023c0038003003648743d187d50fce) (q (ReplayFast.packedGroup 1 0x9455c40018012002c030800300220d440148000800b000c008835100020d04004800b000a005c0148ab6800b000c007801b0de2001c00a8005001a) (ReplayFast.packedGroup 0 0x1c00181ab0022004c008800b0012000c00d8341000a12b420b8001157a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28760 : (runProg 6 (evenMask 217) (s28760,get4 s28760 0) p28760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h70 h76 h84 h88 h94 h96 h98 h102 h104 h106 h110 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u104 (R u88 (R u70 Z395 70) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28760 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R Z7706 u94 94),(R u1 Z3 1)⟩,⟨Z1038,(R (R Z5010 u76 76) u96 96),Z1038,Z1038⟩,⟨(R (R (R u38 (R Z1950 u6 6) 38) u40 40) u46 46),(R Z5935 u44 44),(R (R (R u38 (R Z1950 u6 6) 38) u40 40) u46 46),(R (R (R u38 (R Z1950 u6 6) 38) u40 40) u46 46)⟩,⟨Z2988,Z6628,Z2988,Z2988⟩⟩,⟨⟨Z194,(R (R (R Z4056 u20 20) u76 76) u84 84),Z194,Z194⟩,⟨Z1286,(R (R Z5218 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2274,Z6140,Z2274,Z2274⟩,⟨(R u63 Z3136 63),(R (R Z6834 u44 44) u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z480,Z4502,Z480,Z480⟩,⟨Z1398,(R (R Z5300 u20 20) u84 84),Z1398,Z1398⟩,⟨(R u113 Z2534 113),(R Z6286 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3316 u96 96),Z7144,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4825 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1631 u24 24),(R Z5544 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2745 113),(R Z6499 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3560,(R Z7372 u44 44),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3816,(R (R Z7743 u44 44) u98 98),(R u65 Z27 65)⟩,⟨Z1076,(R (R (R Z5062 u20 20) u84 84) u96 96),Z1076,Z1076⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),Z5984,(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R Z3017 u106 106),(R Z6688 u44 44),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),(R (R Z4198 u20 20) u84 84),(R (R u70 Z294 70) u72 72),(R (R u70 Z294 70) u72 72)⟩,⟨Z1302,(R (R Z5235 u20 20) u84 84),Z1302,Z1302⟩,⟨(R u110 Z2329 110),Z6174,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3192,(R (R Z6876 u44 44) u118 118),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z531 15),Z4636,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,Z5339,Z1447,Z1447⟩,⟨(R u49 Z2551 49),(R Z6342 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3366,Z7190,Z3366,Z3366⟩⟩,⟨⟨(R u15 Z759 15),(R Z4907 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1789,(R Z5606 u96 96),Z1789,Z1789⟩,⟨(R u127 Z2837 127),(R Z6534 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3617,(R (R Z7578 u94 94) u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3858,Z7795,(R u70 (R u65 Z66 65) 70)⟩,⟨(R u88 Z1156 88),Z5115,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2109,Z6018,Z2109,Z2109⟩,⟨Z3071,(R Z6753 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4234 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1335 u94 94),(R (R Z5255 u20 20) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6212,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),Z7074,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4735 u72 72) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,Z5413,Z1504,Z1504⟩,⟨(R u113 Z2634 113),Z6428,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3451,(R Z7236 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1822,(R Z5745 u96 96),Z1822,Z1822⟩,⟨(R u104 Z2891 104),(R (R Z6564 u98 98) u118 118),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3663,(R Z7640 u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1236,(R (R Z5195 u20 20) u84 84),Z1236,Z1236⟩,⟨Z2217,Z6118,Z2217,Z2217⟩,⟨Z3110,Z6812,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z437 65),Z4348,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1371,(R (R Z5273 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u104 Z2498 104),(R Z6250 u94 94),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3265 63),(R Z7116 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z695 u6 6) u46 46),(R (R (R Z4774 u20 20) u72 72) u84 84),(R (R Z695 u6 6) u46 46),(R (R Z695 u6 6) u46 46)⟩,⟨Z1522,(R Z5510 u96 96),Z1522,Z1522⟩,⟨Z2687,Z6463,Z2687,Z2687⟩,⟨Z3500,Z7269,Z3500,Z3500⟩⟩,⟨⟨Z915,(R Z4974 u76 76),Z915,Z915⟩,⟨(R u38 Z1879 38),(R Z5843 u106 106),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2946 113),(R Z6595 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3706,(R Z7673 u44 44),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3767,(R Z7720 u94 94),(R u1 Z7 1)⟩,⟨Z1048,(R Z5034 u76 76),Z1048,Z1048⟩,⟨(R u104 Z2004 104),Z5959,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2992,Z6662,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z213 1),(R Z4104 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1290,(R (R Z5222 u20 20) u84 84),Z1290,Z1290⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6150 u44 44),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3151 127),(R (R Z6843 u44 44) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z485,(R Z4516 u96 96),Z485,Z485⟩,⟨Z1406,(R (R Z5304 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u113 Z2539 113),Z6298,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3320,Z7151,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),(R Z4844 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5561,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u38 Z2767 38),(R Z6504 u94 94),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3578,(R Z7429 u44 44),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R Z7756 u98 98),(R u65 Z31 65)⟩,⟨Z1094,(R (R Z5069 u20 20) u84 84),Z1094,Z1094⟩,⟨(R u104 (R (R Z2082 u72 72) u102 102) 104),(R Z5991 u98 98),(R u104 (R (R Z2082 u72 72) u102 102) 104),(R u104 (R (R Z2082 u72 72) u102 102) 104)⟩,⟨(R u63 Z3025 63),Z6706,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u102 102),(R (R Z4206 u20 20) u84 84),(R (R (R u70 Z299 70) u72 72) u102 102),(R (R (R u70 Z299 70) u72 72) u102 102)⟩,⟨Z1306,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1306,Z1306⟩,⟨Z2347,Z6188,Z2347,Z2347⟩,⟨(R Z3200 u46 46),Z7041,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z556 79),Z4646,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,(R Z5363 u96 96),Z1470,Z1470⟩,⟨(R (R Z2593 u98 98) u118 118),Z6402,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3397,Z7215,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4921 u20 20) u76 76) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1798,(R Z5653 u96 96),Z1798,Z1798⟩,⟨(R u127 Z2847 127),(R Z6540 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3632,(R Z7594 u98 98),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3863,Z7807,(R u1 Z90 1)⟩,⟨(R u88 Z1162 88),(R Z5131 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2133 u106 106),(R Z6024 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3092 u44 44),Z6761,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),(R (R Z4240 u20 20) u84 84),(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨(R Z1339 u94 94),(R (R (R Z5260 u20 20) u84 84) u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6222,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7097 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4744 u72 72) u76 76) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1509,Z5418,Z1509,Z1509⟩,⟨Z2647,Z6438,Z2647,Z2647⟩,⟨Z3458,(R Z7245 u94 94),Z3458,Z3458⟩⟩,⟨⟨Z864,(R (R Z4941 u76 76) u96 96),Z864,Z864⟩,⟨(R u104 Z1850 104),(R Z5750 u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u88 Z2903 88),Z6570,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3670,(R Z7646 u98 98),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z146,(R (R (R Z3984 u20 20) u72 72) u84 84),Z146,Z146⟩,⟨Z1257,(R (R (R Z5201 u20 20) u84 84) u106 106),Z1257,Z1257⟩,⟨Z2224,Z6123,Z2224,Z2224⟩,⟨Z3114,(R Z6819 u98 98),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z447 65),Z4376,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1381,Z1381⟩,⟨(R u49 Z2515 49),(R Z6256 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R Z7120 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u110 (R u70 Z706 70) 110),(R (R (R Z4781 u20 20) u72 72) u84 84),(R u110 (R u70 Z706 70) 110),(R u110 (R u70 Z706 70) 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5520,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2696 u84 84),(R Z6475 u44 44),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3521,(R Z7286 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R Z938 u20 20),(R Z4978 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,Z5859,Z1897,Z1897⟩,⟨(R u113 Z2955 113),Z6608,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3719,(R Z7681 u44 44),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R (R Z7726 u44 44) u94 94),(R u65 Z19 65)⟩,⟨Z1058,(R Z5047 u76 76),Z1058,Z1058⟩,⟨(R u104 Z2010 104),Z5964,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3004,(R Z6668 u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4124 u20 20) u84 84),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1294,(R (R Z5227 u20 20) u84 84),Z1294,Z1294⟩,⟨(R (R Z2294 u76 76) u106 106),Z6159,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3162 127),Z6850,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4560,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1415 u20 20),(R (R Z5309 u20 20) u84 84),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u49 Z2543 49),(R Z6310 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R Z7170 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4857 u72 72) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1723 38),Z5576,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2775,(R (R Z6516 u44 44) u94 94),Z2775,Z2775⟩,⟨Z3598,(R Z7444 u98 98),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3832,(R (R Z7766 u98 98) u118 118),(R u1 Z38 1)⟩,⟨(R u70 Z1108 70),Z5102,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2090,Z5996,Z2090,Z2090⟩,⟨(R u127 Z3050 127),Z6736,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4211 u20 20) u84 84) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1317,(R (R Z5245 u20 20) u84 84),Z1317,Z1317⟩,⟨(R u110 Z2390 110),(R Z6195 u98 98),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u110 Z3215 110),(R Z7048 u44 44),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z579,Z4696,Z579,Z579⟩,⟨(R Z1494 u94 94),(R Z5372 u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2598 49),(R Z6410 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,Z7224,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1809,(R Z5691 u106 106),Z1809,Z1809⟩,⟨Z2855,(R (R Z6550 u44 44) u98 98),Z2855,Z2855⟩,⟨Z3641,Z7611,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,Z7816,(R u1 Z104 1)⟩,⟨Z1181,(R Z5144 u96 96),Z1181,Z1181⟩,⟨Z2145,Z6103,Z2145,Z2145⟩,⟨(R Z3097 u44 44),Z6781,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z406,(R (R Z4250 u20 20) u84 84),Z406,Z406⟩,⟨Z1344,(R (R (R Z5264 u20 20) u84 84) u96 96),Z1344,Z1344⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z6230,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3254 127),Z7106,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4754 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1513,(R Z5443 u96 96),Z1513,Z1513⟩,⟨(R Z2669 u20 20),Z6448,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3467,(R (R Z7252 u44 44) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R Z888 u20 20),(R Z4951 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1862 104),(R Z5773 u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2920 49),Z6579,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3680,(R Z7651 u98 98),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4012 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1264,(R (R Z5206 u20 20) u84 84),Z1264,Z1264⟩,⟨Z2231,(R Z6130 u98 98),Z2231,Z2231⟩,⟨Z3119,(R Z6824 u44 44),Z3119,Z3119⟩⟩,⟨⟨Z455,Z4440,Z455,Z455⟩,⟨Z1388,(R (R Z5291 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u113 Z2526 113),Z6264,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),(R Z7127 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u110 (R u70 Z715 70) 110),(R Z4795 u72 72),(R u110 (R u70 Z715 70) 110),(R u110 (R u70 Z715 70) 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5531,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,(R Z6486 u118 118),Z2700,Z2700⟩,⟨Z3528,(R Z7305 u118 118),Z3528,Z3528⟩⟩,⟨⟨Z961,(R Z4987 u76 76),Z961,Z961⟩,⟨(R Z1919 u102 102),Z5872,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2968,Z6617,Z2968,Z2968⟩,⟨Z3737,(R (R Z7691 u94 94) u98 98),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R (R Z7736 u44 44) u98 98),(R u65 Z23 65)⟩,⟨Z1070,(R (R Z5058 u20 20) u84 84),Z1070,Z1070⟩,⟨(R u104 Z2062 104),Z5970,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3013,(R Z6679 u44 44),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4190 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1298,(R (R Z5231 u20 20) u84 84),Z1298,Z1298⟩,⟨Z2321,Z6166,Z2321,Z2321⟩,⟨(R u127 Z3166 127),(R Z6858 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4624 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5327,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u49 Z2547 49),Z6318,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,(R Z7177 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4887 u72 72) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1770,Z5596,Z1770,Z1770⟩,⟨(R u63 Z2814 63),(R (R Z6528 u94 94) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3613,(R (R Z7481 u44 44) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R Z7785 u118 118),(R u1 Z45 1)⟩,⟨Z1142,(R Z5108 u106 106),Z1142,Z1142⟩,⟨Z2104,Z6007,Z2104,Z2104⟩,⟨(R u127 Z3061 127),Z6745,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4224 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1324,(R (R Z5250 u20 20) u84 84),Z1324,Z1324⟩,⟨(R u110 (R Z2398 u102 102) 110),Z6202,(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨(R u63 Z3234 63),(R Z7057 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4724,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1499,Z5381,Z1499,Z1499⟩,⟨(R u113 Z2623 113),Z6416,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3436,Z7229,Z3436,Z3436⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1815,(R Z5730 u96 96),Z1815,Z1815⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6559 u98 98),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3647,(R Z7632 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R (R Z7846 u44 44) u118 118),(R u65 Z118 65)⟩,⟨(R (R u88 (R Z1232 u72 72) 88) u96 96),(R Z5174 u106 106),(R (R u88 (R Z1232 u72 72) 88) u96 96),(R (R u88 (R Z1232 u72 72) 88) u96 96)⟩,⟨Z2189,Z6108,Z2189,Z2189⟩,⟨Z3105,Z6790,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z423 1),Z4300,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1364,(R (R Z5269 u20 20) u84 84),Z1364,Z1364⟩,⟨(R (R Z2479 u40 40) u44 44),Z6242,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3258 127),Z7110,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z677,(R (R (R Z4770 u20 20) u72 72) u84 84),Z677,Z677⟩,⟨Z1518,(R (R Z5457 u96 96) u106 106),Z1518,Z1518⟩,⟨(R Z2673 u20 20),(R Z6455 u98 98),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3493,(R Z7260 u44 44),Z3493,Z3493⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z4968 u76 76) u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1871,(R Z5821 u106 106),Z1871,Z1871⟩,⟨(R u49 Z2932 49),(R Z6584 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3699,(R Z7658 u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4036 u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1273,(R (R Z5210 u20 20) u84 84),Z1273,Z1273⟩,⟨Z2238,Z6135,Z2238,Z2238⟩,⟨Z3123,(R (R Z6829 u94 94) u98 98),Z3123,Z3123⟩⟩,⟨⟨Z471,Z4482,Z471,Z471⟩,⟨Z1393,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1393,Z1393⟩,⟨(R u113 Z2530 113),(R Z6275 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),(R (R Z7135 u98 98) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4814 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1627 u24 24),(R Z5538 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2738 113),(R (R Z6494 u94 94) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3553,(R (R Z7351 u94 94) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5005 u76 76) u96 96) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1930 38),Z5891,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2981,(R Z6622 u118 118),Z2981,Z2981⟩,⟨Z3758,(R (R Z7696 u94 94) u98 98),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R (R Z7707 u44 44) u94 94),(R u1 Z4 1)⟩,⟨Z1044,(R (R Z5014 u76 76) u106 106),Z1044,Z1044⟩,⟨Z1977,Z5943,Z1977,Z1977⟩,⟨Z2989,(R Z6654 u44 44),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z206 1),(R Z4064 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1287,(R (R Z5219 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2276,Z6146,Z2276,Z2276⟩,⟨(R u63 Z3137 63),(R Z6836 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z482,Z4504,Z482,Z482⟩,⟨Z1400,(R (R Z5301 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u113 Z2535 113),(R Z6288 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R Z7147 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4827 u72 72) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5547,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2750 u118 118),(R Z6500 u94 94),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3561,Z7374,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3817,(R Z7745 u98 98),(R u65 Z28 65)⟩,⟨Z1081,(R (R Z5063 u20 20) u84 84),Z1081,Z1081⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),(R Z5986 u94 94),(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨Z3018,(R Z6702 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),(R (R Z4200 u20 20) u84 84),(R (R (R u70 Z295 70) u72 72) u102 102),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨Z1303,(R (R (R Z5236 u20 20) u84 84) u96 96),Z1303,Z1303⟩,⟨(R u110 Z2330 110),Z6182,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3195,(R Z6881 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z550 79),Z4638,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1452,(R Z5352 u96 96),Z1452,Z1452⟩,⟨(R u113 Z2569 113),(R Z6343 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3392,(R Z7192 u98 98),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4910 u76 76) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1791,Z5628,Z1791,Z1791⟩,⟨(R u127 Z2840 127),(R Z6535 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3618,(R (R Z7583 u44 44) u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3859,(R Z7803 u44 44),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u88 Z1158 88),Z5125,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2122,Z6019,Z2122,Z2122⟩,⟨Z3080,(R Z6754 u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4236 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1336 u94 94),(R (R Z5256 u20 20) u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6214 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),Z7081,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4737 u72 72) u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1505,Z5414,Z1505,Z1505⟩,⟨(R u113 Z2635 113),(R Z6430 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,Z7237,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1828,(R Z5747 u96 96),Z1828,Z1828⟩,⟨(R u88 Z2892 88),(R Z6566 u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3665,(R (R Z7641 u94 94) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1248,(R (R Z5196 u20 20) u84 84),Z1248,Z1248⟩,⟨Z2218,Z6119,Z2218,Z2218⟩,⟨Z3111,(R Z6813 u44 44),Z3111,Z3111⟩⟩,⟨⟨(R u65 Z440 65),Z4352,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1375,(R (R Z5274 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u49 Z2509 49),(R Z6252 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z7117,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z697 u6 6) u46 46),(R (R (R (R Z4777 u20 20) u72 72) u84 84) u106 106),(R (R Z697 u6 6) u46 46),(R (R Z697 u6 6) u46 46)⟩,⟨Z1525,(R Z5514 u106 106),Z1525,Z1525⟩,⟨Z2690,Z6470,Z2690,Z2690⟩,⟨Z3505,(R Z7278 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z917,(R Z4975 u76 76),Z917,Z917⟩,⟨(R u38 Z1880 38),(R Z5849 u106 106),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2947 113),(R Z6596 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3710,Z7677,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R Z7722 u94 94),(R u1 Z9 1)⟩,⟨Z1049,(R (R Z5038 u76 76) u106 106),Z1049,Z1049⟩,⟨(R u104 Z2006 104),Z5960,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2995,Z6663,Z2995,Z2995⟩⟩,⟨⟨(R Z218 u6 6),(R Z4108 u76 76),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1291,(R (R Z5223 u20 20) u84 84),Z1291,Z1291⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6151 u44 44),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3152 127),(R Z6845 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z491,(R Z4522 u96 96),Z491,Z491⟩,⟨Z1407,(R (R Z5305 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u113 Z2540 113),Z6302,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3322,(R Z7158 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z746 79),(R Z4848 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5568 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2768,(R Z6510 u94 94),Z2768,Z2768⟩,⟨Z3585,(R Z7432 u118 118),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R (R Z7760 u44 44) u98 98),(R u65 Z34 65)⟩,⟨(R (R Z1099 u6 6) u24 24),(R (R Z5070 u20 20) u84 84),(R (R Z1099 u6 6) u24 24),(R (R Z1099 u6 6) u24 24)⟩,⟨Z2083,(R Z5992 u98 98),Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z6710 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,(R (R Z4208 u20 20) u84 84),Z300,Z300⟩,⟨Z1307,(R (R Z5241 u20 20) u84 84),Z1307,Z1307⟩,⟨(R u110 Z2377 110),(R Z6190 u94 94),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R Z3201 u46 46),(R Z7042 u94 94),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4664 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,(R Z5365 u96 96),Z1471,Z1471⟩,⟨Z2594,Z6404,Z2594,Z2594⟩,⟨Z3399,(R Z7216 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1799,(R (R Z5656 u96 96) u106 106),Z1799,Z1799⟩,⟨(R u127 Z2849 127),(R Z6546 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3633,(R Z7596 u98 98),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R Z7809 u44 44),(R u1 Z91 1)⟩,⟨(R u88 Z1165 88),Z5137,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2134 u106 106),Z6026,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3094 u44 44),(R Z6762 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),(R (R Z4244 u20 20) u84 84),(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨(R Z1340 u94 94),(R (R (R (R Z5261 u20 20) u84 84) u96 96) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6223,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),Z7101,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4747 u72 72) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,(R Z5424 u106 106),Z1510,Z1510⟩,⟨Z2652,(R Z6442 u118 118),Z2652,Z2652⟩,⟨Z3460,(R Z7247 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R Z885 u20 20),(R Z4944 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z1851 104),(R Z5752 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6571,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3672,(R (R Z7647 u44 44) u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z152,(R Z3992 u72 72),Z152,Z152⟩,⟨Z1259,(R (R Z5202 u20 20) u84 84),Z1259,Z1259⟩,⟨Z2225,Z6124,Z2225,Z2225⟩,⟨Z3116,Z6820,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z449 65),Z4384,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,(R (R Z5288 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u49 Z2518 49),Z6258,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R (R Z7123 u44 44) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u70 Z708 70),(R (R (R Z4782 u20 20) u72 72) u84 84),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5521 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2697 u84 84),(R Z6476 u44 44),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3522,(R Z7290 u118 118),Z3522,Z3522⟩⟩,⟨⟨(R Z940 u20 20),(R Z4979 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1911,Z5864,Z1911,Z1911⟩,⟨(R u113 Z2956 113),(R Z6610 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3722,(R Z7685 u118 118),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R (R Z7730 u94 94) u118 118),(R u65 Z20 65)⟩,⟨Z1059,(R Z5052 u76 76),Z1059,Z1059⟩,⟨(R u104 Z2013 104),Z5966,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3006,Z6670,Z3006,Z3006⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4140,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1295,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1295,Z1295⟩,⟨Z2295,(R Z6162 u118 118),Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R Z6851 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4568,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1424,(R (R Z5310 u20 20) u84 84),Z1424,Z1424⟩,⟨(R u49 Z2544 49),(R Z6311 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,Z7171,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4858 u72 72) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1729 38),Z5585,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2806,(R Z6522 u94 94),Z2806,Z2806⟩,⟨Z3602,(R Z7450 u98 98),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R Z7767 u98 98),(R u1 Z39 1)⟩,⟨(R u88 (R u70 Z1114 70) 88),Z5103,(R u88 (R u70 Z1114 70) 88),(R u88 (R u70 Z1114 70) 88)⟩,⟨Z2093,Z5998,Z2093,Z2093⟩,⟨(R u127 Z3051 127),(R Z6737 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4212 u20 20) u84 84) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1318,(R (R Z5246 u20 20) u84 84),Z1318,Z1318⟩,⟨(R u110 (R (R Z2395 u102 102) u106 106) 110),(R Z6196 u98 98),(R u110 (R (R Z2395 u102 102) u106 106) 110),(R u110 (R (R Z2395 u102 102) u106 106) 110)⟩,⟨(R (R Z3225 u94 94) u118 118),Z7050,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z587 u44 44),Z4700,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1495 u94 94),(R Z5375 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2610 49),(R Z6411 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,Z7226,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R (R Z4926 u20 20) u76 76) u84 84) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1812,(R (R Z5710 u96 96) u106 106),Z1812,Z1812⟩,⟨Z2859,(R (R Z6551 u44 44) u98 98),Z2859,Z2859⟩,⟨Z3642,Z7622,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R (R Z7835 u44 44) u118 118),(R u65 Z115 65)⟩,⟨(R u88 Z1212 88),(R Z5146 u96 96),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2146,Z6104,Z2146,Z2146⟩,⟨Z3099,(R Z6782 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4252 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1349,(R (R (R Z5265 u20 20) u84 84) u96 96),Z1349,Z1349⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z6231,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3255 127),(R Z7107 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4757 u72 72) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1514,(R Z5447 u106 106),Z1514,Z1514⟩,⟨(R Z2670 u20 20),(R Z6450 u94 94),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3488,(R Z7254 u98 98),Z3488,Z3488⟩⟩,⟨⟨Z889,(R Z4958 u76 76),Z889,Z889⟩,⟨(R u104 Z1863 104),Z5775,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2921 49),Z6580,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3682,Z7652,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4018 u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1265,(R (R Z5207 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2235,(R Z6131 u98 98),Z2235,Z2235⟩,⟨Z3120,Z6826,Z3120,Z3120⟩⟩,⟨⟨Z459,Z4452,Z459,Z459⟩,⟨Z1389,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1389,Z1389⟩,⟨(R u113 Z2527 113),Z6270,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),(R Z7128 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4797 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5532 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),(R Z6487 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,(R Z7332 u94 94),Z3536,Z3536⟩⟩,⟨⟨Z963,(R Z4989 u76 76),Z963,Z963⟩,⟨(R Z1920 u102 102),Z5875,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2971,Z6618,Z2971,Z2971⟩,⟨Z3739,(R (R (R Z7692 u44 44) u94 94) u98 98),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R Z7738 u98 98),(R u65 Z24 65)⟩,⟨Z1072,(R (R Z5059 u20 20) u84 84),Z1072,Z1072⟩,⟨(R u104 Z2064 104),Z5978,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z3014 u106 106),(R (R Z6682 u44 44) u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4192 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1299,(R (R Z5232 u20 20) u84 84),Z1299,Z1299⟩,⟨(R u110 Z2326 110),Z6168,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3175,Z6860,Z3175,Z3175⟩⟩,⟨⟨Z512,Z4628,Z512,Z512⟩,⟨(R (R Z1444 u76 76) u84 84),Z5328,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2548 49),Z6326,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3355,(R Z7178 u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4888 u72 72) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1786,Z5597,Z1786,Z1786⟩,⟨(R u63 Z2815 63),(R Z6530 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3614,(R Z7567 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3848,(R Z7788 u44 44),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1150 u24 24),Z5111,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2105,Z6008,Z2105,Z2105⟩,⟨(R u127 Z3062 127),Z6747,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1329,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1329,Z1329⟩,⟨(R u110 (R (R Z2399 u102 102) u106 106) 110),Z6203,(R u110 (R (R Z2399 u102 102) u106 106) 110),(R u110 (R (R Z2399 u102 102) u106 106) 110)⟩,⟨(R u63 Z3235 63),(R Z7063 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4726,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1501,Z5393,Z1501,Z1501⟩,⟨(R u113 Z2624 113),Z6418,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3437,Z7230,Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R (R Z5733 u96 96) u106 106),Z1817,Z1817⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6560 u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3649,(R (R Z7633 u94 94) u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R Z7852 u118 118),(R u65 Z126 65)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96),(R Z5175 u106 106),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96)⟩,⟨(R Z2211 u44 44),Z6110,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3107,(R Z6791 u118 118),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z426 1),Z4320,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1366,Z1366⟩,⟨(R u110 (R u104 Z2491 104) 110),Z6244,(R u110 (R u104 Z2491 104) 110),(R u110 (R u104 Z2491 104) 110)⟩,⟨(R u127 Z3259 127),Z7112,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z683,(R (R (R Z4771 u20 20) u72 72) u84 84),Z683,Z683⟩,⟨Z1519,Z5484,Z1519,Z1519⟩,⟨Z2678,(R Z6456 u98 98),Z2678,Z2678⟩,⟨Z3495,Z7262,Z3495,Z3495⟩⟩,⟨⟨(R Z912 u84 84),(R Z4971 u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u38 Z1873 38),Z5824,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2935,Z6590,Z2935,Z2935⟩,⟨Z3701,Z7659,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4038 u72 72),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1282,(R (R (R Z5211 u20 20) u84 84) u96 96),Z1282,Z1282⟩,⟨Z2240,Z6136,Z2240,Z2240⟩,⟨Z3124,(R Z6830 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z472,Z4484,Z472,Z472⟩,⟨Z1394,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1394,Z1394⟩,⟨(R u113 Z2531 113),(R Z6276 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),(R Z7136 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4815 u72 72) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1628 u24 24),(R Z5539 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2739 113),(R (R Z6495 u94 94) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3555,(R (R Z7357 u44 44) u98 98),Z3555,Z3555⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5007 u76 76) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),Z5895,(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨Z2984,(R Z6623 u118 118),Z2984,Z2984⟩,⟨Z3759,(R (R Z7700 u44 44) u94 94),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R Z7709 u94 94),(R u1 Z5 1)⟩,⟨Z1045,(R (R Z5029 u76 76) u106 106),Z1045,Z1045⟩,⟨(R Z2001 u40 40),(R Z5947 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2990,(R Z6655 u44 44),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z207 1),(R Z4076 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1288,(R (R Z5220 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2285,Z6147,Z2285,Z2285⟩,⟨(R u63 Z3138 63),(R (R Z6837 u94 94) u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z483,Z4508,Z483,Z483⟩,⟨Z1401,(R (R Z5302 u20 20) u84 84),Z1401,Z1401⟩,⟨(R u113 Z2537 113),Z6290,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,Z7149,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),(R Z4836 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5548,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2756 38),(R Z6502 u94 94),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3572,(R (R Z7390 u44 44) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7747 u98 98),(R u65 Z29 65)⟩,⟨Z1083,(R (R Z5065 u20 20) u84 84),Z1083,Z1083⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),(R Z5988 u94 94),(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,⟨(R u63 Z3023 63),(R Z6703 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(R (R Z4202 u20 20) u84 84),(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨Z1304,(R (R Z5237 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2338,Z6184,Z2338,Z2338⟩,⟨(R Z3198 u46 46),Z6882,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z551 79),Z4640,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1453,(R Z5356 u106 106),Z1453,Z1453⟩,⟨(R u113 Z2571 113),Z6346,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3394,(R Z7197 u44 44),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z761 15),(R Z4917 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1796,Z5643,Z1796,Z1796⟩,⟨(R u127 Z2841 127),(R Z6536 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3619,(R Z7585 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,Z7805,(R u65 Z69 65)⟩,⟨(R u88 Z1159 88),(R Z5127 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2130 u106 106),(R Z6022 u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3086,Z6755,Z3086,Z3086⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4238 u20 20) u84 84),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1337 u94 94),(R (R Z5257 u20 20) u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6215 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),Z7095,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4738 u72 72) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,Z5415,Z1506,Z1506⟩,⟨(R u113 Z2636 113),(R Z6431 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3455,(R (R Z7238 u94 94) u98 98),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1834,(R Z5748 u96 96),Z1834,Z1834⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6567 u98 98),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3666,(R Z7642 u94 94),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z139,Z3885,Z139,Z139⟩,⟨Z1254,(R (R (R Z5197 u20 20) u84 84) u96 96),Z1254,Z1254⟩,⟨Z2219,Z6120,Z2219,Z2219⟩,⟨Z3112,Z6817,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z441 65),Z4356,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,(R (R Z5275 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u49 Z2510 49),(R Z6254 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R (R Z7118 u94 94) u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u70 Z702 70),(R (R (R Z4779 u20 20) u72 72) u84 84),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1526,Z5517,Z1526,Z1526⟩,⟨Z2694,Z6472,Z2694,Z2694⟩,⟨Z3517,(R Z7284 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z934,(R Z4976 u76 76),Z934,Z934⟩,⟨(R u38 Z1881 38),Z5853,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u113 Z2952 113),Z6600,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3716,(R Z7679 u44 44),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3771,(R (R Z7724 u44 44) u94 94),(R u1 Z12 1)⟩,⟨Z1051,(R (R Z5040 u76 76) u106 106),Z1051,Z1051⟩,⟨(R u104 Z2007 104),Z5962,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2998,(R Z6666 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4112 u76 76),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1292,(R (R (R Z5224 u20 20) u84 84) u96 96),Z1292,Z1292⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6152 u44 44),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3153 127),(R (R Z6846 u98 98) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z502,(R (R Z4527 u96 96) u106 106),Z502,Z502⟩,⟨Z1410,(R (R Z5307 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2541,(R Z6306 u94 94),Z2541,Z2541⟩,⟨Z3324,(R (R Z7165 u44 44) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4852 u72 72) u96 96) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5569 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2769 38),(R Z6512 u94 94),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3589,(R (R Z7439 u44 44) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R (R (R Z7761 u44 44) u98 98) u118 118),Z35⟩,⟨(R u88 Z1103 88),(R (R Z5071 u20 20) u84 84),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2084,Z5994,Z2084,Z2084⟩,⟨(R u127 Z3045 127),(R Z6711 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4209 u20 20) u84 84) u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1308,(R (R Z5243 u20 20) u84 84),Z1308,Z1308⟩,⟨(R u110 Z2378 110),(R Z6192 u94 94),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R Z3203 u46 46),(R Z7043 u98 98),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R Z562 u76 76),Z4680,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1491,(R Z5369 u96 96),Z1491,Z1491⟩,⟨(R u49 Z2596 49),(R Z6406 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3410,(R Z7217 u98 98),Z3410,Z3410⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1800,(R Z5662 u96 96),Z1800,Z1800⟩,⟨(R u127 Z2850 127),(R Z6547 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3637,Z7604,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R (R Z7810 u44 44) u118 118),(R u1 Z92 1)⟩,⟨Z1168,(R Z5138 u96 96),Z1168,Z1168⟩,⟨Z2135,Z6028,Z2135,Z2135⟩,⟨(R Z3095 u44 44),Z6767,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4246 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1341,(R (R (R Z5262 u20 20) u84 84) u96 96),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6226 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7102 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4749 u72 72) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1511,Z5427,Z1511,Z1511⟩,⟨Z2658,(R Z6444 u118 118),Z2658,Z2658⟩,⟨Z3464,(R Z7248 u98 98),Z3464,Z3464⟩⟩,⟨⟨(R Z886 u20 20),(R Z4948 u76 76),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1852,(R Z5761 u106 106),Z1852,Z1852⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6572,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3675,(R Z7649 u98 98),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z154,(R Z4000 u72 72),Z154,Z154⟩,⟨Z1260,(R (R Z5204 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2229,(R Z6126 u94 94),Z2229,Z2229⟩,⟨Z3117,Z6821,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z450 65),Z4424,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1383,(R (R Z5289 u20 20) u84 84),Z1383,Z1383⟩,⟨(R u49 Z2524 49),Z6260,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),(R Z7125 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u110 Z710 110),(R (R (R Z4783 u20 20) u72 72) u84 84),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5522,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2698 u84 84),Z6482,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3524,(R Z7292 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4980 u76 76) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1913,Z5869,Z1913,Z1913⟩,⟨(R u113 Z2958 113),(R Z6611 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3733,Z7686,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R Z7731 u94 94),(R u65 Z21 65)⟩,⟨Z1064,(R Z5054 u76 76),Z1064,Z1064⟩,⟨Z2029,Z5967,Z2029,Z2029⟩,⟨Z3009,Z6671,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z232 65),Z4152,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1296,(R (R Z5229 u20 20) u84 84),Z1296,Z1296⟩,⟨(R Z2318 u46 46),(R Z6163 u118 118),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3164 127),(R Z6854 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4576,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5311 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2545 49),(R Z6312 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3335,(R Z7172 u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4861 u72 72) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1736,(R Z5587 u96 96),Z1736,Z1736⟩,⟨(R u63 Z2808 63),(R (R Z6526 u94 94) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3603,Z7458,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3842,(R (R Z7768 u98 98) u118 118),(R u1 Z43 1)⟩,⟨Z1129,(R Z5104 u96 96),Z1129,Z1129⟩,⟨Z2099,Z5999,Z2099,Z2099⟩,⟨(R u127 Z3056 127),(R Z6738 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4216 u20 20) u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1322,(R (R (R Z5247 u20 20) u84 84) u96 96),Z1322,Z1322⟩,⟨(R u110 (R (R Z2396 u102 102) u106 106) 110),Z6198,(R u110 (R (R Z2396 u102 102) u106 106) 110),(R u110 (R (R Z2396 u102 102) u106 106) 110)⟩,⟨(R u63 Z3232 63),(R Z7051 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4712,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1496 u94 94),Z5378,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2621 113),(R Z6412 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3432,(R Z7227 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1813,(R Z5716 u96 96),Z1813,Z1813⟩,⟨Z2860,(R (R Z6552 u44 44) u98 98),Z2860,Z2860⟩,⟨Z3644,(R Z7626 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R Z7836 u44 44),(R u65 Z116 65)⟩,⟨(R (R u88 (R (R Z1229 u72 72) u84 84) 88) u96 96),(R Z5147 u96 96),(R (R u88 (R (R Z1229 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1229 u72 72) u84 84) 88) u96 96)⟩,⟨Z2156,Z6106,Z2156,Z2156⟩,⟨Z3100,(R Z6783 u98 98),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z414 1),Z4282,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1355,(R (R (R Z5266 u20 20) u84 84) u96 96),Z1355,Z1355⟩,⟨(R (R Z2477 u44 44) u46 46),Z6232,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3256 127),(R Z7108 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z669,(R (R Z4761 u72 72) u106 106),Z669,Z669⟩,⟨Z1515,Z5452,Z1515,Z1515⟩,⟨(R Z2671 u20 20),(R Z6452 u94 94),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3489,(R (R Z7255 u98 98) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z907,(R Z4966 u76 76),Z907,Z907⟩,⟨Z1864,Z5779,Z1864,Z1864⟩,⟨(R u49 Z2927 49),(R Z6582 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3686,(R Z7655 u44 44),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4028 u72 72),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1267,(R (R Z5208 u20 20) u84 84),Z1267,Z1267⟩,⟨Z2236,(R Z6132 u98 98),Z2236,Z2236⟩,⟨Z3121,(R Z6827 u118 118),Z3121,Z3121⟩⟩,⟨⟨Z460,Z4456,Z460,Z460⟩,⟨Z1390,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1390,Z1390⟩,⟨(R u113 Z2528 113),Z6272,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),(R (R Z7132 u44 44) u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4799 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5534 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),Z6490,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,(R Z7338 u44 44),Z3540,Z3540⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4991 u76 76) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1922 u102 102),Z5883,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2977,Z6619,Z2977,Z2977⟩,⟨Z3741,(R (R Z7694 u94 94) u98 98),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R (R Z7739 u98 98) u118 118),(R u65 Z25 65)⟩,⟨Z1074,(R (R Z5060 u20 20) u84 84),Z1074,Z1074⟩,⟨(R u104 Z2073 104),Z5979,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z3015 u106 106),(R (R Z6683 u44 44) u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u70 Z281 70),(R (R Z4194 u20 20) u84 84),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1300,(R (R Z5233 u20 20) u84 84),Z1300,Z1300⟩,⟨(R u110 Z2327 110),Z6170,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3177,(R Z6869 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z518 15),Z4630,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5329 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2549 49),(R Z6330 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,(R Z7183 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z755 79),(R Z4894 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1787,(R (R Z5601 u96 96) u106 106),Z1787,Z1787⟩,⟨(R u63 Z2826 63),(R Z6531 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3615,(R Z7573 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3849,(R (R Z7789 u44 44) u118 118),(R u65 Z63 65)⟩,⟨(R Z1153 u24 24),Z5112,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2107,(R Z6011 u44 44),Z2107,Z2107⟩,⟨(R u127 Z3063 127),Z6749,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4230 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1330,(R (R Z5253 u20 20) u84 84),Z1330,Z1330⟩,⟨(R u110 (R (R Z2400 u102 102) u106 106) 110),Z6210,(R u110 (R (R Z2400 u102 102) u106 106) 110),(R u110 (R (R Z2400 u102 102) u106 106) 110)⟩,⟨(R u63 Z3238 63),Z7067,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4733 u72 72) u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1502,Z5395,Z1502,Z1502⟩,⟨(R u113 Z2632 113),Z6420,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3439,Z7232,Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1818,(R (R Z5736 u96 96) u106 106),Z1818,Z1818⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6562 u98 98) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3651,(R Z7635 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u96 96),(R Z5176 u106 106),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u96 96)⟩,⟨(R Z2212 u44 44),Z6111,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3108,Z6806,Z3108,Z3108⟩⟩,⟨⟨Z429,Z4324,Z429,Z429⟩,⟨Z1369,(R (R Z5271 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u110 (R u104 Z2494 104) 110),Z6246,(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨(R u127 Z3261 127),(R Z7113 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z693 u6 6) u46 46),(R (R (R Z4772 u20 20) u72 72) u84 84),(R (R Z693 u6 6) u46 46),(R (R Z693 u6 6) u46 46)⟩,⟨Z1520,Z5486,Z1520,Z1520⟩,⟨Z2681,Z6460,Z2681,Z2681⟩,⟨Z3496,Z7266,Z3496,Z3496⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4972 u76 76) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1874 38),Z5833,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2940 113),Z6591,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3703,(R Z7662 u44 44),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4040 u72 72),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1283,(R (R Z5212 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2241,Z6138,Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R Z6831 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z475,Z4492,Z475,Z475⟩,⟨Z1395,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1395,Z1395⟩,⟨(R u113 Z2532 113),Z6282,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),(R Z7140 u44 44),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4819 u72 72) u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1629,(R Z5540 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2743 113),(R (R Z6496 u94 94) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3557,(R Z7359 u98 98),Z3557,Z3557⟩⟩,⟨⟨Z969,(R (R Z5008 u76 76) u96 96),Z969,Z969⟩,⟨(R (R (R u38 (R Z1946 u6 6) 38) u40 40) u46 46),(R Z5915 u98 98),(R (R (R u38 (R Z1946 u6 6) 38) u40 40) u46 46),(R (R (R u38 (R Z1946 u6 6) 38) u40 40) u46 46)⟩,⟨Z2986,Z6626,Z2986,Z2986⟩,⟨Z3760,(R Z7702 u94 94),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3765,(R (R Z7718 u44 44) u94 94),(R u1 Z6 1)⟩,⟨Z1046,(R Z5032 u76 76),Z1046,Z1046⟩,⟨(R Z2002 u40 40),Z5958,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2991,(R Z6656 u44 44),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z211 1),(R Z4092 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1289,(R (R Z5221 u20 20) u84 84),Z1289,Z1289⟩,⟨(R Z2289 u106 106),Z6148,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3140 63),(R Z6838 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z484,Z4512,Z484,Z484⟩,⟨Z1404,(R (R Z5303 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u113 Z2538 113),Z6292,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,(R Z7150 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4838 u72 72) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5550,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2765 38),(R Z6503 u94 94),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3575,(R Z7423 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R (R Z7754 u44 44) u98 98),(R u65 Z30 65)⟩,⟨Z1085,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1085,Z1085⟩,⟨(R u104 (R Z2081 u72 72) 104),(R Z5990 u98 98),(R u104 (R Z2081 u72 72) 104),(R u104 (R Z2081 u72 72) 104)⟩,⟨(R u63 Z3024 63),(R Z6704 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u102 102),(R (R Z4204 u20 20) u84 84),(R (R (R u70 Z297 70) u72 72) u102 102),(R (R (R u70 Z297 70) u72 72) u102 102)⟩,⟨Z1305,(R (R Z5239 u20 20) u84 84),Z1305,Z1305⟩,⟨Z2340,Z6186,Z2340,Z2340⟩,⟨Z3199,Z7040,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z555 79),Z4642,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1455,Z5362,Z1455,Z1455⟩,⟨(R u113 Z2576 113),Z6348,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3395,Z7199,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z762 15),(R Z4919 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1797,Z5648,Z1797,Z1797⟩,⟨(R u127 Z2846 127),(R Z6539 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3620,(R Z7587 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R Z7806 u118 118),Z88⟩,⟨(R u88 Z1161 88),Z5128,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2131 u106 106),(R Z6023 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3089,(R Z6759 u44 44),Z3089,Z3089⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),(R (R Z4239 u20 20) u84 84),(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨Z1338,(R (R (R Z5258 u20 20) u84 84) u96 96),Z1338,Z1338⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6216 u44 44),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7096 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z643,(R (R (R Z4740 u72 72) u76 76) u96 96),Z643,Z643⟩,⟨Z1507,Z5417,Z1507,Z1507⟩,⟨Z2645,(R Z6432 u44 44),Z2645,Z2645⟩,⟨Z3456,(R (R Z7243 u44 44) u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4938 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1849 104),(R Z5749 u96 96),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u104 Z2902 104),(R Z6568 u98 98),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3668,(R Z7643 u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z3982 u20 20) u72 72) u84 84),Z141,Z141⟩,⟨Z1256,(R (R Z5198 u20 20) u84 84),Z1256,Z1256⟩,⟨Z2223,Z6122,Z2223,Z2223⟩,⟨Z3113,(R Z6818 u94 94),Z3113,Z3113⟩⟩,⟨⟨(R u65 Z446 65),Z4360,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1377,(R (R Z5276 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u49 Z2511 49),(R Z6255 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),(R Z7119 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u110 Z704 110),(R (R (R Z4780 u20 20) u72 72) u84 84),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1553,Z5519,Z1553,Z1553⟩,⟨(R Z2695 u84 84),(R Z6474 u44 44),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3519,(R (R Z7285 u44 44) u118 118),Z3519,Z3519⟩⟩,⟨⟨Z935,(R Z4977 u76 76),Z935,Z935⟩,⟨Z1887,Z5857,Z1887,Z1887⟩,⟨(R u113 Z2953 113),Z6607,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3718,(R (R Z7680 u44 44) u118 118),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R (R (R Z7725 u44 44) u94 94) u118 118),(R u1 Z18 1)⟩,⟨Z1053,(R (R Z5041 u76 76) u106 106),Z1053,Z1053⟩,⟨(R u104 Z2009 104),Z5963,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3002,(R Z6667 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4122 u20 20) u84 84),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1293,(R (R Z5225 u20 20) u84 84),Z1293,Z1293⟩,⟨(R Z2293 u76 76),Z6158,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3154 127),(R Z6847 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4542 u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1413,(R (R Z5308 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u49 Z2542 49),(R Z6308 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R Z7166 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4855 u72 72) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5571 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u38 Z2773 38),(R (R Z6514 u44 44) u94 94),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3596,(R Z7441 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R (R Z7762 u44 44) u98 98),(R u1 Z37 1)⟩,⟨(R u88 (R u70 Z1105 70) 88),(R (R Z5072 u20 20) u84 84),(R u88 (R u70 Z1105 70) 88),(R u88 (R u70 Z1105 70) 88)⟩,⟨Z2089,Z5995,Z2089,Z2089⟩,⟨(R u127 Z3049 127),(R Z6712 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4210 u20 20) u84 84) u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1316,(R (R Z5244 u20 20) u84 84),Z1316,Z1316⟩,⟨(R u110 Z2384 110),(R Z6194 u98 98),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u110 Z3209 110),Z7045,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z567,Z4684,Z567,Z567⟩,⟨Z1492,(R Z5371 u96 96),Z1492,Z1492⟩,⟨(R u49 Z2597 49),(R Z6408 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,(R Z7222 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1808,(R Z5665 u106 106),Z1808,Z1808⟩,⟨(R u127 Z2852 127),(R Z6548 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3639,Z7609,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R Z7811 u44 44),(R u1 Z100 1)⟩,⟨Z1174,(R (R Z5141 u96 96) u106 106),Z1174,Z1174⟩,⟨Z2144,Z6102,Z2144,Z2144⟩,⟨(R Z3096 u44 44),(R Z6774 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),(R (R Z4248 u20 20) u84 84),(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1343,(R (R (R Z5263 u20 20) u84 84) u96 96),Z1343,Z1343⟩,⟨Z2454,(R Z6227 u118 118),Z2454,Z2454⟩,⟨(R u127 Z3253 127),Z7104,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4751 u20 20) u72 72) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1512,Z5431,Z1512,Z1512⟩,⟨Z2664,Z6446,Z2664,Z2664⟩,⟨Z3465,(R Z7249 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R Z887 u20 20),(R Z4950 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1861 104),(R Z5770 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2912,Z6578,Z2912,Z2912⟩,⟨Z3679,(R (R Z7650 u98 98) u118 118),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z159,(R Z4004 u72 72),Z159,Z159⟩,⟨Z1262,(R (R Z5205 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2230,(R Z6128 u94 94),Z2230,Z2230⟩,⟨Z3118,Z6823,Z3118,Z3118⟩⟩,⟨⟨(R u65 Z452 65),Z4438,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1387,(R (R Z5290 u20 20) u84 84),Z1387,Z1387⟩,⟨(R u113 Z2525 113),Z6262,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R (R Z7126 u94 94) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u110 (R u70 Z712 70) 110),(R (R Z4788 u72 72) u96 96),(R u110 (R u70 Z712 70) 110),(R u110 (R u70 Z712 70) 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5525 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2699 u84 84),Z6483,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3525,(R Z7296 u94 94),Z3525,Z3525⟩⟩,⟨⟨Z960,(R Z4985 u76 76),Z960,Z960⟩,⟨(R Z1918 u102 102),Z5871,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2965,(R Z6612 u44 44),Z2965,Z2965⟩,⟨Z3735,(R (R Z7688 u94 94) u98 98),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R Z7735 u98 98),(R u65 Z22 65)⟩,⟨Z1065,(R (R Z5057 u20 20) u84 84),Z1065,Z1065⟩,⟨(R u104 Z2061 104),Z5968,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z3012 u106 106),Z6672,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4168,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1297,(R (R Z5230 u20 20) u84 84),Z1297,Z1297⟩,⟨(R Z2319 u46 46),(R Z6164 u118 118),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3165 127),Z6855,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4588,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5312 u20 20) u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2546 49),Z6314,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,Z7173,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4876 u72 72) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,(R Z5591 u106 106),Z1765,Z1765⟩,⟨(R u63 Z2811 63),(R (R Z6527 u94 94) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3604,Z7462,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3845,Z7773,(R u1 Z44 1)⟩,⟨Z1141,Z5105,Z1141,Z1141⟩,⟨Z2102,Z6006,Z2102,Z2102⟩,⟨(R u127 Z3057 127),Z6739,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4222 u20 20) u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1323,(R (R Z5248 u20 20) u84 84),Z1323,Z1323⟩,⟨(R u110 (R Z2397 u106 106) 110),Z6200,(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨(R u63 Z3233 63),Z7052,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4716,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1497 u94 94),Z5379,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2622 113),Z6414,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3434,(R Z7228 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z4929 u20 20) u76 76) u84 84),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1814,(R (R Z5725 u96 96) u106 106),Z1814,Z1814⟩,⟨(R Z2880 u40 40),(R Z6558 u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3645,Z7631,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R Z7842 u118 118),(R u65 Z117 65)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R Z5150 u106 106),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6107,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3101,Z6784,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z415 1),Z4298,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,(R (R (R Z5267 u20 20) u84 84) u96 96),Z1356,Z1356⟩,⟨(R (R Z2478 u40 40) u46 46),Z6234,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3257 127),Z7109,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,(R (R (R Z4768 u20 20) u72 72) u84 84),Z671,Z671⟩,⟨Z1516,(R Z5456 u96 96),Z1516,Z1516⟩,⟨(R Z2672 u20 20),(R Z6454 u98 98),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3491,(R Z7256 u98 98),Z3491,Z3491⟩⟩,⟨⟨Z908,(R Z4967 u76 76),Z908,Z908⟩,⟨(R Z1868 u98 98),Z5787,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u49 Z2930 49),(R Z6583 u44 44),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3697,Z7657,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4032 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1268,(R (R Z5209 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2237,Z6134,Z2237,Z2237⟩,⟨Z3122,Z6828,Z3122,Z3122⟩⟩,⟨⟨Z463,Z4460,Z463,Z463⟩,⟨Z1392,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1392,Z1392⟩,⟨(R u113 Z2529 113),(R Z6274 u44 44),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),(R Z7134 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4813 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1619,(R (R Z5535 u96 96) u106 106),Z1619,Z1619⟩,⟨(R u49 Z2719 49),Z6492,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,(R (R Z7348 u44 44) u94 94),Z3542,Z3542⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z5004 u76 76) u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1923,Z5887,Z1923,Z1923⟩,⟨Z2978,Z6620,Z2978,Z2978⟩,⟨Z3756,(R (R (R Z7695 u94 94) u98 98) u118 118),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3814,(R Z7740 u98 98),(R u65 Z26 65)⟩,⟨Z1075,(R (R Z5061 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5982,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R Z3016 u106 106),(R (R Z6684 u44 44) u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u70 Z290 70),(R (R Z4196 u20 20) u84 84),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1301,(R (R Z5234 u20 20) u84 84),Z1301,Z1301⟩,⟨(R u110 Z2328 110),Z6172,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3186,(R Z6875 u44 44),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z519 15),Z4632,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5330,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2550 49),Z6338,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,(R Z7186 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1788,(R Z5604 u96 96),Z1788,Z1788⟩,⟨(R u127 Z2834 127),(R Z6532 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3616,Z7577,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R Z7794 u118 118),(R u65 Z64 65)⟩,⟨(R Z1154 u24 24),Z5114,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2108,(R Z6012 u44 44),Z2108,Z2108⟩,⟨Z3068,Z6752,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4232 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1334,(R (R Z5254 u20 20) u84 84),Z1334,Z1334⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6211,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7071 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z4734 u20 20) u72 72) u76 76) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,Z5408,Z1503,Z1503⟩,⟨(R u113 Z2633 113),Z6426,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3446,(R Z7233 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1821,(R (R Z5737 u96 96) u106 106),Z1821,Z1821⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6563 u98 98) u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3661,(R (R Z7638 u44 44) u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1235,(R (R Z5194 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2214 u44 44),Z6112,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3109,(R Z6807 u94 94),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z434 65),(R Z4344 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,(R (R Z5272 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u110 (R u104 Z2495 104) 110),Z6248,(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨(R u127 Z3263 127),Z7115,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z694 u46 46),(R (R (R (R Z4773 u20 20) u72 72) u84 84) u96 96),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1521,Z5509,Z1521,Z1521⟩,⟨Z2684,Z6462,Z2684,Z2684⟩,⟨Z3498,(R Z7267 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R Z914 u84 84),(R Z4973 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u38 Z1875 38),(R Z5839 u106 106),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2943 113),(R Z6594 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3704,Z7664,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z4054 u20 20) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1285,(R (R Z5214 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2273,Z6139,Z2273,Z2273⟩,⟨(R u63 Z3128 63),(R Z6833 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z478,Z4500,Z478,Z478⟩,⟨Z1397,(R (R Z5299 u20 20) u84 84),Z1397,Z1397⟩,⟨(R u113 Z2533 113),Z6283,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),Z7142,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4822 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1630 u24 24),(R Z5541 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2744 113),(R Z6498 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3559,(R Z7365 u44 44),Z3559,Z3559⟩⟩,⟨⟨Z1023,(R (R Z5009 u76 76) u96 96),Z1023,Z1023⟩,⟨(R (R (R u38 (R Z1948 u6 6) 38) u40 40) u46 46),(R Z5934 u44 44),(R (R (R u38 (R Z1948 u6 6) 38) u40 40) u46 46),(R (R (R u38 (R Z1948 u6 6) 38) u40 40) u46 46)⟩,⟨Z2987,Z6627,Z2987,Z2987⟩,⟨Z3761,(R (R Z7703 u94 94) u118 118),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28760 ok28760)
