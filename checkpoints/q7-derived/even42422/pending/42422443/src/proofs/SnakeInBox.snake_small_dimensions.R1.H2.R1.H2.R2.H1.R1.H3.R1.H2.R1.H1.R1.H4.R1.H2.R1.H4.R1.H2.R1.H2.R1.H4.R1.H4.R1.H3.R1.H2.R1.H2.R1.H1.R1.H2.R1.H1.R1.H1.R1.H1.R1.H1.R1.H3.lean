import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32406 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 114361557975096) (lf 90117)) (node (lf 10773348923201055662114) (lf 981877083783626776) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8781650092566125297806) (lf 1062972116733624328) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943823) (lf 114358336749576) (lf 16040943823) (lf 16040943823))) (node (node (lf 92368171745412) (lf 3482023) (lf 972891881070002232) (lf 92368171745412)) (node (lf 59927477723179) (lf 9150539909450900865052) (lf 59927477723179) (lf 59927477723179)) (node (lf 1098997070630109380) (lf 122609103093796) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1135043461982863572) (lf 1098971775351734284) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5570453523) (lf 107212853477404) (lf 115455700992082) (lf 5570453523)) (node (lf 66524279021593) (lf 9298086849239174463532) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827035) (lf 1062972119954849848) (lf 1827035) (lf 1827035)) (node (lf 68727329366109) (lf 14496727060) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 116559172075604) (lf 14698373275) (lf 14698373275)) (node (lf 15369543813) (lf 963872581281824826) (lf 15369543813) (lf 15369543813)) (node (lf 7047274537) (lf 6980100188) (lf 7047274537) (lf 7047274537)) (node (lf 3326211) (lf 1062957271447273508) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3359055) (lf 108864805060676) (lf 1204363)) (node (lf 127005875364007) (lf 113256140750872) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448465) (lf 122608834625548) (lf 14027448465) (lf 14027448465)) (node (lf 132507192107217) (lf 7674692286165279014920) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 24740957921293) (lf 3375485) (lf 7748569363040101335100) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 7600833269868454576168) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 118211661586583) (lf 1004413778718703654) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 101161244229644) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190542357) (lf 927836092177694764) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393259) (lf 116559910174766) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 107758515617860) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131196) (lf 7674755343157132083220) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914386186389) (lf 954842291477086224) (lf 103914386186389) (lf 103914386186389)) (node (lf 5436399685) (lf 9298140914424935563348) (lf 5436399685) (lf 5436399685)) (node (lf 109412288176133265261412394) (lf 74772964802568) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3326229) (lf 115454895603748) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 115462277578826) (lf 10000343173)) (node (lf 57728185999369) (lf 756690505747988508) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410819158163) (lf 14966489108) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 972891877848776712) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 107212047581200) (lf 118760409989188) (lf 9731956871)) (node (lf 133603213631667) (lf 131952670539816) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626206978131) (lf 12617244732) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905775554745) (lf 118761215098892) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1677910035) (lf 14227767363) (lf 1677910035) (lf 1677910035)) (node (lf 12685107357) (lf 119859250413626) (lf 12685107357) (lf 12685107357)) (node (lf 8929278100447367282850) (lf 1099000917913403462) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105595) (lf 91266444738596) (lf 2105595) (lf 2105595))) (node (node (lf 778255) (lf 774698307187736592) (lf 778255) (lf 778255)) (node (lf 12175328513094792527882) (lf 122606687084582) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 110016824881924623630630956) (lf 801715503818375176) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3227941) (lf 11140923430) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 134154512400466) (lf 13355901063)) (node (lf 102816082665643) (lf 102265050841116) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327672045637) (lf 1062930883168428052) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306045013) (lf 118757188075532) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10035389081661512712200) (lf 1597464) (lf 118760812544074) (lf 10035389081661512712200)) (node (lf 93696104730988573316399126) (lf 1134999473396383784) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718605909) (lf 15838576735) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599027) (lf 909808493555646484) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598984) (lf 16643981379) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12617973920) (lf 14362083414) (lf 12617973920) (lf 12617973920)) (node (lf 1892455) (lf 114356189388880) (lf 1892455) (lf 1892455)) (node (lf 8658034785) (lf 16375513124) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830173) (lf 9298113855443775946768) (lf 6509830173) (lf 6509830173)) (node (lf 15839396042) (lf 882780300131205128) (lf 15839396042) (lf 15839396042)) (node (lf 16980484325) (lf 93467615510536) (lf 16980484325) (lf 16980484325)) (node (lf 3408175) (lf 8707709972986590625834) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 12348883000) (lf 155659)) (node (lf 1368103) (lf 11543085080) (lf 1368103) (lf 1368103)) (node (lf 6510223439) (lf 6375637004) (lf 6510223439) (lf 6510223439)) (node (lf 16040714415) (lf 9127657480) (lf 16040714415) (lf 16040714415))) (node (node (lf 1006739467) (lf 3228021) (lf 9002956965054864048184) (lf 1006739467)) (node (lf 59926403915789) (lf 8855419025868775440412) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098997070629994644) (lf 122609640030244) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2023543) (lf 13153894412) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 11275624488) (lf 129756868477020) (lf 14161191059)) (node (lf 16711622825) (lf 9150539918246993887276) (lf 16711622825) (lf 16711622825)) (node (lf 12986944728738600452128) (lf 909830485197799484) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 114852675792889672658419804) (lf 134150351650836) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537051025421) (lf 119859854442586) (lf 33537051025421) (lf 33537051025421)) (node (lf 5839052807) (lf 963883576398102606) (lf 5839052807) (lf 5839052807)) (node (lf 66528037642281) (lf 666607512983797768) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260685) (lf 108857825738788) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 14497120324) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 119853210615832) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 122609640030220) (lf 1728595) (lf 1728595)) (node (lf 132507124990160) (lf 7305793433487435923464) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 9887652997286160605194) (lf 3473789) (lf 118759873019964) (lf 9887652997286160605194)) (node (lf 131403384938639) (lf 8855211866882985787432) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571222) (lf 122606687322150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 936852081955274764) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981044251920580612) (lf 1135001675037114412) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 138001260044443) (lf 138550143057966) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 1099000917779185732) (lf 1876163) (lf 1876163)) (node (lf 1153060609204256956) (lf 936830092528189460) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 846764701413228692) (lf 85771570872336) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5436399625) (lf 981902372954128470) (lf 5436399625) (lf 5436399625)) (node (lf 15906726059) (lf 666607514057605128) (lf 15906726059) (lf 15906726059)) (node (lf 3490073) (lf 14496366628) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3277149) (lf 129755928952906) (lf 2617319431)) (node (lf 101166412513416) (lf 94568469331996) (lf 101166412513416) (lf 101166412513416)) (node (lf 8929206034056162730178) (lf 1004411578487455764) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662515) (lf 945830694713180168) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 10939924496) (lf 1098986069003403332) (lf 13892706443)) (node (lf 1089971177395601554) (lf 819747497601056808) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357961242) (lf 13556768842) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641107641) (lf 115454895603724) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3691175955) (lf 14631067738) (lf 3691175955) (lf 3691175955)) (node (lf 139100906021021) (lf 138550948364346) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258181) (lf 118760812568650) (lf 7047258181) (lf 7047258181)) (node (lf 2056439) (lf 11945787428) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 113259361976336) (lf 1319055) (lf 1319055)) (node (lf 15772278987) (lf 74773166129160) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314358828) (lf 909801896485879816) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3162407) (lf 101166478721066) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541129293831) (lf 3211625) (lf 16376332404) (lf 22541129293831)) (node (lf 129205167038635) (lf 119857237147676) (lf 129205167038635) (lf 129205167038635)) (node (lf 12544200348022960848916) (lf 122606955348004) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13724918087124272316500) (lf 101158828146700) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 936836693155233928) (lf 756694358065217564) (lf 1062960569982451786) (lf 936836693155233928)) (node (lf 101717107859607) (lf 9297942734051098345516) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 1004410480989077554) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315739) (lf 81370034765844) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 837769597188259894) (lf 3959660571) (lf 3959660571)) (node (lf 17181376672) (lf 14630518874) (lf 17181376672) (lf 17181376672)) (node (lf 7047274535) (lf 115455097012306) (lf 7047274535) (lf 7047274535)) (node (lf 2105597) (lf 936849882931986468) (lf 2105597) (lf 2105597))) (node (node (lf 10805813393) (lf 1080943082923098128) (lf 10805813393) (lf 10805813393)) (node (lf 44535523139655) (lf 909801897895477256) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 7305676339897124077576) (lf 1957999) (lf 1957999)) (node (lf 3162419) (lf 1062968270724628522) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 111063291478076) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 13825064984) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750412305) (lf 778252) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913489) (lf 7231952413996934955016) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2885902347) (lf 3252619) (lf 7674728343549600366652) (lf 2885902347)) (node (lf 129754989961386) (lf 1116978477548699676) (lf 129754989961386) (lf 129754989961386)) (node (lf 12618104422856248573974) (lf 14966030372) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147447) (lf 14093533196) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1080956280485314600) (lf 1099008065946943596) (lf 14161240211)) (node (lf 67623924949019) (lf 9298122878036193493036) (lf 67623924949019) (lf 67623924949019)) (node (lf 843877) (lf 1004411581708681284) (lf 843877) (lf 843877)) (node (lf 139105067245805) (lf 7674692292762348781588) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129505521677) (lf 138549404860512) (lf 51129505521677) (lf 51129505521677)) (node (lf 127008023109831) (lf 1117005965339394126) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 801715503818178568) (lf 1925227) (lf 1925227)) (node (lf 3408145) (lf 118760812396580) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 134153572876356) (lf 2483101701)) (node (lf 22542605918217) (lf 138546787385368) (lf 22542605918217) (lf 22542605918217)) (node (lf 102157552558725185994768402) (lf 6980100108) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 8707745983091911983112) (lf 1990771) (lf 1990771))) (node (node (lf 1140973579) (lf 3383707) (lf 972886384317087812) (lf 1140973579)) (node (lf 130853629116558) (lf 7600842277067709333544) (lf 130853629116558) (lf 130853629116558)) (node (lf 136354006221012) (lf 11409285162) (lf 136354006221012) (lf 136354006221012)) (node (lf 70926621122617) (lf 107758314094604) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 117108525670533) (lf 13087653934) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126003273486385306) (lf 116560447045686) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1892547) (lf 1004417079401119814) (lf 1892547) (lf 1892547)) (node (lf 1056863) (lf 118757188665364) (lf 1056863) (lf 1056863))) (node (node (lf 270363) (lf 92368640737296) (lf 270363) (lf 270363)) (node (lf 7046995977) (lf 1117012562409160794) (lf 7046995977) (lf 7046995977)) (node (lf 16846250155) (lf 7305577260705321746440) (lf 16846250155) (lf 16846250155)) (node (lf 3473693) (lf 129749620686884) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 13959397456) (lf 4765048839)) (node (lf 101166412513416) (lf 774704904257503260) (lf 101166412513416) (lf 101166412513416)) (node (lf 8929206034056095482002) (lf 1004417076045676564) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 1098997065461956616) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 927831143100301328) (lf 118760544108614) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 927833888658145320) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126021967331868874) (lf 1769567) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445854497302812229816) (lf 14496366604) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429642899) (lf 786499) (lf 14429642899) (lf 14429642899)) (node (lf 1135011022429847708) (lf 136353267253326) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315693605) (lf 111057654505546) (lf 7315693605) (lf 7315693605)) (node (lf 2023647) (lf 13288128548) (lf 2023647) (lf 2023647))) (node (node (lf 1826971) (lf 131951059927056) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 74773166325768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484331) (lf 74772964999176) (lf 16980484331) (lf 16980484331)) (node (lf 3326247) (lf 111062083518506) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1677860873) (lf 3260781) (lf 15838576744) (lf 1677860873)) (node (lf 8633859947400709554314) (lf 138548935098396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311307530389) (lf 122607492284452) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905641320661) (lf 14495809548) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 114359947894920) (lf 10469531676) (lf 9002956978249003581520) (lf 114359947894920)) (node (lf 1107986675685277862) (lf 116559775957036) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12839366271999406669852) (lf 118759201955890) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846119099) (lf 97866467393556) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 102265520914490) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 16107044960) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 1099000918718709842) (lf 16040911015) (lf 16040911015)) (node (lf 3162371) (lf 1062950674377408548) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 10469212184) (lf 303139) (lf 303139)) (node (lf 114912858300615) (lf 945830694914506760) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 765686709618032648) (lf 7584210991) (lf 7584210991)) (node (lf 3359031) (lf 114361155321906) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 12617220156) (lf 1138823)) (node (lf 100616656707719) (lf 786456) (lf 100616656707719) (lf 100616656707719)) (node (lf 7583965201) (lf 103360468844556) (lf 7583965201) (lf 7583965201)) (node (lf 13577312605488510992464) (lf 828737105206640648) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13624500363) (lf 3473785) (lf 7674737350748855124028) (lf 13624500363)) (node (lf 15839232173) (lf 9298275991627431346204) (lf 15839232173) (lf 15839232173)) (node (lf 135804250415303) (lf 1004403883113906214) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130803) (lf 15838576652) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944596496403) (lf 11543273516) (lf 15944596496403) (lf 15944596496403)) (node (lf 94905178124557991190806554) (lf 1135001672419639340) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942183) (lf 945863680263340100) (lf 942183) (lf 942183)) (node (lf 141304224719037) (lf 882786897804951572) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51131384569869) (lf 702640708586242064) (lf 51131384569869) (lf 51131384569869)) (node (lf 963883583311200390) (lf 963886874932985940) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742763) (lf 891787497707765768) (lf 7315742763) (lf 7315742763)) (node (lf 3522833) (lf 118761215098916) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 13288308806) (lf 4630618117)) (node (lf 57727112241161) (lf 6715371533333206204444) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953392339) (lf 81370236092436) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 891787499989942280) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723147) (lf 3506559) (lf 972891881875308612) (lf 5301723147)) (node (lf 63225878470707) (lf 116559507521576) (lf 63225878470707) (lf 63225878470707)) (node (lf 16644776150) (lf 1062972119015325738) (lf 16644776150) (lf 16644776150)) (node (lf 13872496543863466164280) (lf 945866977925742604) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 116558232961156) (lf 12483584058) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723570860077) (lf 138550679928886) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925283) (lf 108858027245638) (lf 1925283) (lf 1925283)) (node (lf 974959) (lf 1098959680724336660) (lf 974959) (lf 974959))) (node (node (lf 221199) (lf 756683908678221840) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 1117024657037197408) (lf 1663051) (lf 1663051)) (node (lf 62129722712109) (lf 666607517815701512) (lf 62129722712109) (lf 62129722712109)) (node (lf 3490079) (lf 111061815083046) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 14497235026) (lf 13355786375)) (node (lf 32438613270539) (lf 95667980976156) (lf 32438613270539) (lf 32438613270539)) (node (lf 51132995624981) (lf 122610043224084) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867123) (lf 828743699054886924) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 82209907356971112272592904) (lf 89620666875928) (lf 7748569370736682729546) (lf 82209907356971112272592904)) (node (lf 65424767508503) (lf 981877084186689576) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956382669815962) (lf 1826908) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 134148204068876) (lf 2056315) (lf 2056315))) (node (node (lf 963870385950048390) (lf 16107044931) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685090977) (lf 14227865684) (lf 12685090977) (lf 12685090977)) (node (lf 16443613413) (lf 945870277333106768) (lf 16443613413) (lf 16443613413)) (node (lf 8658067577) (lf 1769508) (lf 8658067577) (lf 8658067577))) (node (node (lf 999887088542466190) (lf 927820694518611984) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15906513093) (lf 801715506838388744) (lf 15906513093) (lf 15906513093)) (node (lf 132507057823917) (lf 91268592222216) (lf 132507057823917) (lf 132507057823917)) (node (lf 3260715) (lf 129753781469226) (lf 3260715) (lf 3260715)))) (node (node (node (lf 92918464454789) (lf 3375473) (lf 7674728341350577111096) (lf 92918464454789)) (node (lf 33538124898341) (lf 8043708243428550230044) (lf 33538124898341) (lf 33538124898341)) (node (lf 134704738771141) (lf 122608700391460) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641205973) (lf 11140382732) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422724115) (lf 927831143905607708) (lf 114356189364304) (lf 3422724115)) (node (lf 1515577) (lf 131952938975276) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 1004411580903374904) (lf 794719) (lf 794719)) (node (lf 68727732084829) (lf 108861583835156) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12550627475) (lf 1135020366734786638) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 138554572243056) (lf 1728707) (lf 1728707)) (node (lf 1108016365720617126) (lf 14967046248) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260675) (lf 103361072824356) (lf 3260675) (lf 3260675))) (node (node (lf 1368227) (lf 774711497837576216) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 74772965220360) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 103363220307976) (lf 16175194347) (lf 16175194347)) (node (lf 3391803) (lf 134152364916786) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 115461069619256) (lf 155653)) (node (lf 88255274378863047984037892) (lf 92365419511832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781650092566125265038) (lf 1099000913752653832) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943791) (lf 115457848393736) (lf 16040943791) (lf 16040943791))) (node (node (lf 92368641532038) (lf 3506545) (lf 936849883737489464) (lf 92368641532038)) (node (lf 59926403964941) (lf 9298113862040845713436) (lf 59926403964941) (lf 59926403964941)) (node (lf 972894631594852500) (lf 114355585286180) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1117027414004498644) (lf 11945787404) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10134659219) (lf 1134996726765027356) (lf 1098993765584699474) (lf 10134659219)) (node (lf 12416639145) (lf 8043735273822407524396) (lf 12416639145) (lf 12416639145)) (node (lf 1827031) (lf 1099000916973879352) (lf 1827031) (lf 1827031)) (node (lf 68727329366077) (lf 9932865556) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618171440365453450) (lf 116561319559252) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026937276495052932) (lf 8043735292514105196622) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642341) (lf 129749620613212) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 909835981346619428) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3440975) (lf 111063828348996) (lf 1335435)) (node (lf 6715398561535624495238) (lf 981901273039798296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 132505178595473) (lf 111057050353676) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419347153) (lf 972880882732335112) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 972891881338437692) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 7895981175048344272936) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116066455) (lf 1004417077253636134) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 1062950674377408524) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182728842672787832836) (lf 981879287706239020) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001394393243) (lf 11677728814) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892581) (lf 107759119622212) (lf 1892581) (lf 1892581)) (node (lf 1153060609606975676) (lf 909808495569223700) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914654638229) (lf 79171279847440) (lf 103914654638229) (lf 103914654638229)) (node (lf 7047012421) (lf 1117009263874277460) (lf 7047012421) (lf 7047012421)) (node (lf 16040960235) (lf 74773770108936) (lf 16040960235) (lf 16040960235)) (node (lf 3375385) (lf 115455700910116) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 14497169482) (lf 13221568645)) (node (lf 10920724715757726105608) (lf 8855193845887406506012) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 133604958691475) (lf 846758100181942292) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577896691) (lf 936823495458422792) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745239183) (lf 734172510832263184) (lf 1098997069488488516) (lf 11745239183)) (node (lf 133603213598867) (lf 136350717116456) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626206978123) (lf 13154115652) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775325369) (lf 114355383959564) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1677910023) (lf 14228676692) (lf 1677910023) (lf 1677910023)) (node (lf 16980091067) (lf 12483035194) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 936859779543466058) (lf 1876069) (lf 1876069)) (node (lf 2105591) (lf 11408850980) (lf 2105591) (lf 2105591))) (node (node (lf 86441664369572614215221262) (lf 95667175669776) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328519691862294538) (lf 122607492390962) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429734148749317144620) (lf 828737101985251336) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3260709) (lf 129753513033766) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 1769564) (lf 13356032135)) (node (lf 96218878664843) (lf 113260167282716) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132995510293) (lf 1062972117538930708) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389332) (lf 81370034634764) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 114908697059465) (lf 119857706909720) (lf 118760812642378) (lf 114908697059465)) (node (lf 101717107957927) (lf 9298239969427482083368) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294557) (lf 16375513183) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599019) (lf 936830091722522644) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428900450345582600) (lf 16644595832) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 17181409464) (lf 131955757547606) (lf 17181409464) (lf 17181409464)) (node (lf 7449944167) (lf 1062963868517261392) (lf 7449944167) (lf 7449944167)) (node (lf 8657969249) (lf 882806686598234148) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214797329) (lf 963849491537641488) (lf 2214797329) (lf 2214797329)) (node (lf 15839346884) (lf 1004410478170505224) (lf 15839346884) (lf 15839346884)) (node (lf 15906676909) (lf 6567806576947399835656) (lf 15906676909) (lf 15906676909)) (node (lf 3457327) (lf 7305793452179133595690) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286739) (lf 3293509) (lf 129754720993336) (lf 286739)) (node (lf 30239724216359) (lf 11677319192) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965263) (lf 14965571596) (lf 7583965263) (lf 7583965263)) (node (lf 8855513644349823500462) (lf 129751499767816) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885787659) (lf 3277173) (lf 1062950674377703480) (lf 2885787659)) (node (lf 59927477723149) (lf 9150566931048665137180) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761367) (lf 14496292900) (lf 1761367) (lf 1761367)) (node (lf 8121147507) (lf 13288128524) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013723795) (lf 11274838056) (lf 134154915053660) (lf 12013723795)) (node (lf 136351858475176) (lf 9298113870836938735660) (lf 136351858475176) (lf 136351858475176)) (node (lf 12987084341976450695200) (lf 1004413780195098684) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658419772) (lf 6936804515414115024916) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129237069837) (lf 1117012562409111587) (lf 51129237069837) (lf 51129237069837)) (node (lf 47834057990151) (lf 981897974907617358) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584161833) (lf 74769206706184) (lf 7584161833) (lf 7584161833)) (node (lf 3293453) (lf 108858631045156) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3260753) (lf 13154091076) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1117012562409111576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63228026216531) (lf 14496292876) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011731837136) (lf 7674728314962298044424) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9887652997285959254020) (lf 3506557) (lf 118759873118268) (lf 9887652997285959254020)) (node (lf 96218677297294) (lf 9150359772062875484200) (lf 96218677297294) (lf 96218677297294)) (node (lf 9076798002144061472918) (lf 122606687420454) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 118759872757772) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046450943836164) (lf 11677319203) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 846779546229620890) (lf 963865984212058158) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1876131) (lf 909835982755938374) (lf 1876131) (lf 1876131)) (node (lf 1056891) (lf 936830093333495828) (lf 1056891) (lf 1056891))) (node (node (lf 103364831715482) (lf 7822122127965194256400) (lf 103364831715482) (lf 103364831715482)) (node (lf 7047012361) (lf 1080981565830070358) (lf 7047012361) (lf 7047012361)) (node (lf 16040943819) (lf 6272559592575707807752) (lf 16040943819) (lf 16040943819)) (node (lf 3522841) (lf 129756868476964) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764803079) (lf 3293533) (lf 134153975529546) (lf 4764803079)) (node (lf 12349415590) (lf 7600833263271384809500) (lf 12349415590) (lf 12349415590)) (node (lf 8043744303020015894674) (lf 909808494965243924) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880275) (lf 118756383358984) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 9664225296) (lf 7748542346939895201862) (lf 11745222791)) (node (lf 1089973376418857106) (lf 9297978760649094119464) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357895706) (lf 13959422032) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956054201) (lf 115455700910092) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5838659603) (lf 14631329882) (lf 5838659603) (lf 5838659603)) (node (lf 12684992669) (lf 116562057658446) (lf 12684992669) (lf 12684992669)) (node (lf 7047258149) (lf 122610043666506) (lf 7047258149) (lf 7047258149)) (node (lf 2056431) (lf 12348489764) (lf 2056431) (lf 2056431))) (node (node (lf 1826977) (lf 116557896908816) (lf 1826977) (lf 1826977)) (node (lf 13893197963) (lf 122604673400840) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091627) (lf 936823494652755976) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227943) (lf 103365502009386) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13745036271621) (lf 3506539) (lf 852060) (lf 13745036271621)) (node (lf 102816082649227) (lf 10469769244) (lf 102816082649227) (lf 102816082649227)) (node (lf 12544308438262509764628) (lf 516132) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13724936101522781798484) (lf 108856349065228) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 114358941237384) (lf 774708756574732316) (lf 1098989367538286666) (lf 114358941237384)) (node (lf 135802102669479) (lf 100067101294636) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 1004411580500721714) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315707) (lf 81370840072212) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 1080963977066709046) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 131956025983066) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 122609640112210) (lf 7986798631) (lf 7986798631)) (node (lf 17249018097) (lf 945857082320945188) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319069) (lf 1134986279256850448) (lf 1319069) (lf 1319069)) (node (lf 100949364644900102929465414) (lf 1004413776705437704) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211051) (lf 7453250292487068925960) (lf 7584211051) (lf 7584211051)) (node (lf 3277107) (lf 93465468436522) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 114361826410556) (lf 1204357)) (node (lf 100617059377319) (lf 14227767320) (lf 100617059377319) (lf 100617059377319)) (node (lf 62127843434513) (lf 1826828) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084186217) (lf 7453313342881852227592) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033517067) (lf 3375481) (lf 972885284268572732) (lf 5033517067)) (node (lf 15839109290) (lf 1134992876326617116) (lf 15839109290) (lf 15839109290)) (node (lf 119311441748167) (lf 6980100132) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986896951) (lf 1769484) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161436819) (lf 1134999476013858856) (lf 134148204068956) (lf 14161436819)) (node (lf 94902964506261946789871642) (lf 981879283209945132) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876645) (lf 909834883244310596) (lf 876645) (lf 876645)) (node (lf 139105067245757) (lf 972880883537641492) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33537050976269) (lf 138551552344160) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393151111) (lf 1135020364117311566) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449976939) (lf 828737101985054728) (lf 7449976939) (lf 7449976939)) (node (lf 3440913) (lf 111056849027108) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630585349) (lf 3293523) (lf 111063962566726) (lf 4630585349)) (node (lf 57727112241189) (lf 6346436651858344083484) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438002440724053245970) (lf 14966128652) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986913395) (lf 7674737322161552801800) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140973575) (lf 3408255) (lf 891820485338775620) (lf 1140973575)) (node (lf 1071952929991475342) (lf 100066832859176) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564376788) (lf 14966669354) (lf 14564376788) (lf 14564376788)) (node (lf 66528306077753) (lf 107759119400972) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85771907383428) (lf 12214255651) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126002723126591642) (lf 12214599734) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892515) (lf 945864779774967878) (lf 1892515) (lf 1892515)) (node (lf 1007735) (lf 118757188763668) (lf 1007735) (lf 1007735))) (node (node (lf 270351) (lf 6862945479326081286160) (lf 270351) (lf 270351)) (node (lf 7047094281) (lf 1135026961187078234) (lf 7047094281) (lf 7047094281)) (node (lf 15772246187) (lf 7453151213295266594824) (lf 15772246187) (lf 15772246187)) (node (lf 3490077) (lf 101166210285606) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 13959495760) (lf 9597689991)) (node (lf 12349415560) (lf 8855211860285916020764) (lf 12349415560) (lf 12349415560)) (node (lf 1744981) (lf 945837291984273428) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 1062924286098735112) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 89619862126608) (lf 118760544206918) (lf 1187857)) (node (lf 65424767508531) (lf 954855486422417448) (lf 65424767508531) (lf 65424767508531)) (node (lf 999919527894007962) (lf 1827032) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1121531563521802424) (lf 129756868476940) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12282159239) (lf 1597536) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 138552290541646) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 1062960569982378058) (lf 7852564549) (lf 7852564549)) (node (lf 1958111) (lf 13556596772) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 136349106503696) (lf 1237135) (lf 1237135)) (node (lf 14027415749) (lf 122604673597448) (lf 14027415749) (lf 14027415749)) (node (lf 15906726061) (lf 74773770305544) (lf 15906726061) (lf 15906726061)) (node (lf 3424553) (lf 114360618450986) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2751602697) (lf 3309933) (lf 16375513192) (lf 2751602697)) (node (lf 8633913990596238000266) (lf 8043600157037493141532) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134704470319301) (lf 101159298072612) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 6174310412) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1204243) (lf 13087506460) (lf 118761215197264) (lf 1204243)) (node (lf 1107986675685277846) (lf 117659287601196) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12839492374438441861148) (lf 122610043469874) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9298289549712696230074) (lf 101165002326036) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 1135009371618508858) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 16643981408) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 14496292956) (lf 16577781959) (lf 16577781959)) (node (lf 3187075) (lf 882808885621522468) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 981870486713761816) (lf 319523) (lf 319523)) (node (lf 131405666967755) (lf 1004418174752014344) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449960527) (lf 765686710423339016) (lf 7449960527) (lf 7449960527)) (node (lf 3424567) (lf 11946131506) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 12617318460) (lf 1204359)) (node (lf 127005875314855) (lf 16107044888) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192721) (lf 107758515421196) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132323242064) (lf 8707691939896383438856) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 909820593553129611) (lf 3506553) (lf 891816086486958140) (lf 909820593553129611)) (node (lf 1433647) (lf 6420241649148895789096) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 1004410480183771174) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 16375513100) (lf 16712130791) (lf 16712130791))) (node (node (lf 46730922074131) (lf 13087637548) (lf 46730922074131) (lf 46730922074131)) (node (lf 103916399648939) (lf 9150666019036560490540) (lf 103916399648939) (lf 103916399648939)) (node (lf 843811) (lf 1004418178778546244) (lf 843811) (lf 843811)) (node (lf 141304224653501) (lf 7453376399873705295892) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85835946946058649289785356) (lf 756683904919994384) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1035941177349128326) (lf 981901273442500692) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960523) (lf 936823494652559368) (lf 7449960523) (lf 7449960523)) (node (lf 3178773) (lf 114355383959588) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 13288407110) (lf 2483200005)) (node (lf 31338833158153) (lf 7600815248872875294748) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605092925651) (lf 122605478903828) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986896979) (lf 8707754990291166740488) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301723143) (lf 3539327) (lf 936856481612562500) (lf 5301723143)) (node (lf 11289920813158002606098) (lf 117659019165736) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16644776148) (lf 1099000916034355242) (lf 16644776148) (lf 16644776148)) (node (lf 13872528070710259417144) (lf 111056849027084) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 954848892909928580) (lf 13087752250) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723570860061) (lf 113262180548666) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 108858631249990) (lf 1990851) (lf 1990851)) (node (lf 974943) (lf 11140382756) (lf 974943) (lf 974943))) (node (node (lf 778267) (lf 8855193839290336739344) (lf 778267) (lf 778267)) (node (lf 50033081278475) (lf 1135039055815114848) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930661) (lf 747672307484622856) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522847) (lf 114360350015526) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 14093615186) (lf 11208351879)) (node (lf 58827831894059) (lf 7600842270470639566876) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327135158341) (lf 81370236551188) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306159701) (lf 909808493555515404) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10035389073414974177288) (lf 286744) (lf 945866978596896842) (lf 10035389073414974177288)) (node (lf 65424633258023) (lf 9298140890235679752232) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 852031) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615707) (lf 765693303332306964) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759285257) (lf 16107724912) (lf 31337759285257) (lf 31337759285257)) (node (lf 17248526521) (lf 131955623329876) (lf 17248526521) (lf 17248526521)) (node (lf 15906676933) (lf 118761215221840) (lf 15906676933) (lf 15906676933)) (node (lf 8658067569) (lf 753700) (lf 8658067569) (lf 8658067569))) (node (node (lf 1318945) (lf 8855364976076177129488) (lf 1318945) (lf 1318945)) (node (lf 129756332376260) (lf 1004400582565707784) (lf 129756332376260) (lf 129756332376260)) (node (lf 16980517101) (lf 6789149491433807593480) (lf 16980517101) (lf 16980517101)) (node (lf 3309867) (lf 134151828045866) (lf 3309867) (lf 3309867)))) (node (node (node (lf 756683911430455428) (lf 3408241) (lf 882806689014251576) (lf 756683911430455428)) (node (lf 24741897609229) (lf 927827291588378652) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 108858027065380) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461525) (lf 11408850956) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570207763) (lf 954870333855924252) (lf 1098992666073071696) (lf 5570207763)) (node (lf 31339772715033) (lf 136350985551916) (lf 31339772715033) (lf 31339772715033)) (node (lf 778331) (lf 1004417078461595704) (lf 778331) (lf 778331)) (node (lf 68727732019293) (lf 111060607123476) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698111123) (lf 981901273039798307) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 138555109113976) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 129756868477023) (lf 66528037642343) (lf 66528037642343)) (node (lf 3285391) (lf 891820483057057828) (lf 3285391) (lf 3285391))) (node (node (lf 1400995) (lf 11274616856) (lf 1400995) (lf 1400995)) (node (lf 131405532684431) (lf 74773166784520) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194343) (lf 107761266884616) (lf 16175194343) (lf 16175194343)) (node (lf 3440955) (lf 107764488110136) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 14497022008) (lf 90119)) (node (lf 10773348921001831055364) (lf 1080956277062172696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092016033906830) (lf 81370235961356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 14496628744) (lf 16040911055) (lf 16040911055))) (node (node (lf 92368641532036) (lf 3539313) (lf 936849884542795832) (lf 92368641532036)) (node (lf 33538124849165) (lf 8043744272225569259548) (lf 33538124849165) (lf 33538124849165)) (node (lf 1098997070630109332) (lf 115454224359460) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1135041812513980628) (lf 12348489740) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10403094675) (lf 774711505823563816) (lf 1098993765584797778) (lf 10403094675)) (node (lf 16711622839) (lf 954857685445673004) (lf 16711622839) (lf 16711622839)) (node (lf 1827023) (lf 882808887433527356) (lf 1827023) (lf 1827023)) (node (lf 68727329235005) (lf 9932963860) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 1135023667417153620) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 954876377143345230) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 134155384815708) (lf 8121032805) (lf 8121032805)) (node (lf 3178765) (lf 936857579513495588) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3457359) (lf 114362363281476) (lf 1597579)) (node (lf 8486322024707362447522) (lf 116554675683352) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16174948497) (lf 114355585286156) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731837136) (lf 846751502910849032) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9887580933094851559428) (lf 3416479) (lf 936852082760745020) (lf 9887580933094851559428)) (node (lf 131403384971431) (lf 8043555127638289121320) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571270) (lf 1004418176765280294) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 1098979471933243404) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 94568939520044) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102816351084699) (lf 131953073193006) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 1062957271447494724) (lf 1925349) (lf 1925349)) (node (lf 1153060609606910140) (lf 7748569341049868779540) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 846764701413228692) (lf 1134986279256260624) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4765294601) (lf 1135023662652194900) (lf 4765294601) (lf 4765294601)) (node (lf 16846266603) (lf 1062924286097981448) (lf 16846266603) (lf 16846266603)) (node (lf 3424537) (lf 1098993765584617508) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3178845) (lf 13556744266) (lf 13221666949)) (node (lf 10920940888539839889416) (lf 9150341751067296202780) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 120410953375891) (lf 882786897200971796) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 936823496263729160) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892722831) (lf 756694357259911184) (lf 107759119597636) (lf 13892722831)) (node (lf 837769598262853778) (lf 138549740404776) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398212635) (lf 14966882372) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956283609) (lf 114356189265932) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3691192343) (lf 14362001475) (lf 3691192343) (lf 3691192343)) (node (lf 103916399599773) (lf 131953878499386) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315726437) (lf 945866978798223434) (lf 7315726437) (lf 7315726437)) (node (lf 2105583) (lf 945849385739436068) (lf 2105583) (lf 2105583))) (node (node (lf 1319067) (lf 100065222246416) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385788735498) (lf 122608834625599) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314407980) (lf 882780298319003656) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3309861) (lf 828753597881057318) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3309923) (lf 1769576) (lf 1122313)) (node (lf 129204361732267) (lf 116558702215196) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045589) (lf 1099000914557960212) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250681444) (lf 81370839941132) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 114909770817673) (lf 138549404860440) (lf 111057654480970) (lf 114909770817673)) (node (lf 101717107957911) (lf 9298275998224501112872) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 1004403883919212594) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 945837291111481364) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 16912769148) (lf 1269787) (lf 1269787)) (node (lf 140750106329248) (lf 136353804124246) (lf 140750106329248) (lf 140750106329248)) (node (lf 7986815079) (lf 118761349439570) (lf 7986815079) (lf 7986815079)) (node (lf 17249050873) (lf 891813885987192868) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509830169) (lf 981863890047156240) (lf 6509830169) (lf 6509830169)) (node (lf 15839396036) (lf 891787499385962504) (lf 15839396036) (lf 15839396036)) (node (lf 16980484269) (lf 6936741458422261956616) (lf 16980484269) (lf 16980484269)) (node (lf 3506479) (lf 882798992432857130) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 134152767569976) (lf 77978150488493595035746308)) (node (lf 56628540137479) (lf 12214255640) (lf 56628540137479) (lf 56628540137479)) (node (lf 5436465169) (lf 122606686879756) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 134149546344456) (lf 1974385) (lf 1974385))) (node (node (lf 5033271307) (lf 3309941) (lf 1098979471933538360) (lf 5033271307)) (node (lf 130304812884139) (lf 9298140883638609985564) (lf 130304812884139) (lf 130304812884139)) (node (lf 12617996332616565440534) (lf 14967046180) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147495) (lf 13556596748) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 837761900606865448) (lf 129756868477032) (lf 14161207443)) (node (lf 1531963) (lf 963864884700430380) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095471648) (lf 103360469106748) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 114852675792889672658288700) (lf 828743701471100948) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18143888187405) (lf 1135026963804553306) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687883271) (lf 9150566958536455831630) (lf 56630687883271) (lf 56630687883271)) (node (lf 8121032745) (lf 765686706262343688) (lf 8121032745) (lf 8121032745)) (node (lf 3326221) (lf 936859778536783908) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3162451) (lf 13154189380) (lf 872488965)) (node (lf 1384489) (lf 1135026961187029016) (lf 1384489) (lf 1384489)) (node (lf 50033618214931) (lf 14967046156) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663541456) (lf 972885280778911752) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 9887652997286160605188) (lf 3539325) (lf 103361073086524) (lf 9887652997286160605188)) (node (lf 130853629149350) (lf 9297933724652820332584) (lf 130853629149350) (lf 130853629149350)) (node (lf 9076798001593970114710) (lf 1062972118746890278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393785) (lf 891820483057057804) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10182981046451145187332) (lf 11678277678) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1126003273486450858) (lf 102266795671606) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1925351) (lf 1004413780866187334) (lf 1925351) (lf 1925351)) (node (lf 1056887) (lf 972892978165727252) (lf 1056887) (lf 1056887))) (node (node (lf 103364630364308) (lf 702640713149677584) (lf 103364630364308) (lf 103364630364308)) (node (lf 7047094341) (lf 1135024762163822678) (lf 7047094341) (lf 7047094341)) (node (lf 16040943787) (lf 81372987424776) (lf 16040943787) (lf 16040943787)) (node (lf 3375389) (lf 6980075556) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764852231) (lf 3342685) (lf 115462680232016) (lf 4764852231)) (node (lf 11342758024) (lf 7822194192156302082076) (lf 11342758024) (lf 11342758024)) (node (lf 8929188018558074372242) (lf 1004413777510744084) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 118756383457288) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 13087408144) (lf 972891882009526342) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 8855274917277769089064) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 14966980688) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315284696) (lf 1098993765584617484) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5838921751) (lf 786467) (lf 5838921751) (lf 5838921751)) (node (lf 16980091053) (lf 13825212494) (lf 16980091053) (lf 16980091053)) (node (lf 7852630117) (lf 111057050501194) (lf 7852630117) (lf 7852630117)) (node (lf 2056415) (lf 12616957988) (lf 2056415) (lf 2056415))) (node (node (lf 1269911) (lf 119856431841296) (lf 1269911) (lf 1269911)) (node (lf 14698504331) (lf 666607518017028104) (lf 14698504331) (lf 14698504331)) (node (lf 16175177963) (lf 945830694041714696) (lf 16175177963) (lf 16175177963)) (node (lf 3260711) (lf 107763548586026) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1677795333) (lf 3178861) (lf 15838576732) (lf 1677795333)) (node (lf 6862972516324592599178) (lf 131951865233436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311307530437) (lf 778276) (lf 119311307530437) (lf 119311307530437)) (node (lf 13724936103172250566740) (lf 111055640756236) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 114359947894926) (lf 10469269532) (lf 972892982192259152) (lf 114359947894926)) (node (lf 135801968418983) (lf 102266124582956) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556701) (lf 1004413779524010034) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250203) (lf 91269397528596) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959644179) (lf 1080971125167358006) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 136354072559706) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 115455701016658) (lf 6912794663) (lf 6912794663)) (node (lf 2105593) (lf 101161244229668) (lf 2105593) (lf 2105593))) (node (node (lf 1319057) (lf 756690501989793816) (lf 1319057) (lf 1319057)) (node (lf 100949364644900102929465358) (lf 936823495659749384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211047) (lf 7674611221371986198536) (lf 7584211047) (lf 7584211047)) (node (lf 3309875) (lf 101167015591986) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 115461338054716) (lf 1335429)) (node (lf 96218610196615) (lf 14362001432) (lf 96218610196615) (lf 96218610196615)) (node (lf 7584096337) (lf 97862910623756) (lf 7584096337) (lf 7584096337)) (node (lf 62129722695761) (lf 7674674271766769500168) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476787339) (lf 3424633) (lf 882808887232200764) (lf 11476787339)) (node (lf 129754989961386) (lf 9150666010240467468316) (lf 129754989961386) (lf 129754989961386)) (node (lf 135804250415315) (lf 134155384815652) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986798647) (lf 753676) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 11543085091) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 8855419034664868462636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 1004413780731969604) (lf 942181) (lf 942181)) (node (lf 139105067180221) (lf 7674728321559367811092) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129237020685) (lf 1135039058432458864) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486173319) (lf 9150666037728258162766) (lf 127007486173319) (lf 127007486173319)) (node (lf 8255283307) (lf 846751500762972168) (lf 8255283307) (lf 8255283307)) (node (lf 3457297) (lf 111057654333476) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 114362497499206) (lf 1409392645)) (node (lf 31338833174537) (lf 6420223628153316507676) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020455122562727954) (lf 129749620613132) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255348851) (lf 972886380290555912) (lf 8255348851) (lf 8255348851))) (node (node (lf 3154255887) (lf 3441023) (lf 8707755023276515573828) (lf 3154255887)) (node (lf 1466419) (lf 102265856147496) (lf 1466419) (lf 1466419)) (node (lf 136354006221012) (lf 882798991828877354) (lf 136354006221012) (lf 136354006221012)) (node (lf 13872528070710259515496) (lf 108857825738764) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 954848892909928580) (lf 12214362166) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548349) (lf 131953610063926) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 1004418178912763974) (lf 1990891) (lf 1990891)) (node (lf 1007727) (lf 1098997066267262996) (lf 1007727) (lf 1007727))) (node (node (lf 778273) (lf 7600815242275805528080) (lf 778273) (lf 778273)) (node (lf 1477237857751449608) (lf 9298239996915272777818) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1941613) (lf 7674512142180183867400) (lf 1941613) (lf 1941613)) (node (lf 3522845) (lf 107763280150566) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 129756331606096) (lf 10134560903)) (node (lf 1400875) (lf 9150359765465805717532) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 1004418175557320724) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 81366276538380) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361898509) (lf 1080953530431176720) (lf 1062968272603676742) (lf 44531361898509)) (node (lf 31339772698647) (lf 8855392010868080934952) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126021967331868826) (lf 753727) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153058410315055288) (lf 6980075532) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14429642887) (lf 16107044899) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 117661971955796) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 1062972121162809418) (lf 7852564517) (lf 7852564517)) (node (lf 1153058960071049438) (lf 13959299108) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1826967) (lf 138548129792016) (lf 1826967) (lf 1826967)) (node (lf 15906513099) (lf 1004393985495842824) (lf 15906513099) (lf 15906513099)) (node (lf 139104396091621) (lf 1062924286098178056) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162411) (lf 14496907306) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2751668233) (lf 3342701) (lf 134156257230956) (lf 2751668233)) (node (lf 8633913991695749628042) (lf 819740900531290140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 117112149942421) (lf 122607894986788) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028069) (lf 6979616780) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1543675923) (lf 819744752848519196) (lf 118761215295568) (lf 1543675923)) (node (lf 1107986675685179542) (lf 119858310889516) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12839492372788973043740) (lf 1099000916571226162) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2072701) (lf 103364025614356) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 113260637192270) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 16912449632) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 14967046236) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 891816085010481188) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 85768349646872) (lf 352291) (lf 352291)) (node (lf 131405666967751) (lf 118756383383560) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927727) (lf 8707628889501600137224) (lf 7449927727) (lf 7449927727)) (node (lf 3522871) (lf 11946229810) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 129754989428796) (lf 1335431)) (node (lf 127004935774343) (lf 16643981336) (lf 127004935774343) (lf 127004935774343)) (node (lf 12396716473473078771728) (lf 122608700391436) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13577380161132323209296) (lf 7231970428395444469768) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 15944059559947) (lf 3539321) (lf 891816087292264508) (lf 15944059559947)) (node (lf 11142112669538808283150) (lf 94569274638376) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804250415255) (lf 1004411579695415334) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130775) (lf 846777889042399244) (lf 16712130775) (lf 16712130775))) (node (node (lf 46731190509587) (lf 819749701120606252) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916399648923) (lf 100067235512366) (lf 103916399648923) (lf 103916399648923)) (node (lf 942187) (lf 118760409915460) (lf 942187) (lf 942187)) (node (lf 139104664527037) (lf 7674737328758622568468) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280084) (lf 774698303697911824) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575395639430) (lf 8855419056655101018196) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255266891) (lf 945830694041518088) (lf 8255266891) (lf 8255266891)) (node (lf 3277077) (lf 114356189265956) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 129755660517446) (lf 4630683653)) (node (lf 57728185999397) (lf 7822176177757792567324) (lf 57728185999397) (lf 57728185999397)) (node (lf 118211795902611) (lf 1004393986301149204) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986896947) (lf 7748542312855034740744) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 92369916026920) (lf 972892981386952772) (lf 5301985295)) (node (lf 11289920815357025861650) (lf 119858042454056) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1794139) (lf 14966734898) (lf 1794139) (lf 1794139)) (node (lf 13872528070710125199416) (lf 1098989367538040844) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 116558702747780) (lf 13825761358) (lf 116558702747780) (lf 116558702747780)) (node (lf 68723570745373) (lf 116560715481146) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990819) (lf 1062958370959122502) (lf 1990819) (lf 1990819)) (node (lf 909407) (lf 828753594659684388) (lf 909407) (lf 909407))) (node (node (lf 188431) (lf 9297915697060171284496) (lf 188431) (lf 188431)) (node (lf 12175328519692063694914) (lf 1135043453861691488) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930605) (lf 765686706262540296) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178789) (lf 14496874534) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 14093713490) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 783712103512260636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 122605479362580) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867109) (lf 936830091722391564) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035389081661512728588) (lf 1335320) (lf 945866979402203210) (lf 10035389081661512728588)) (node (lf 93696104730989123407855638) (lf 1080956277062631464) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 852063) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615675) (lf 9932406804) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330320810210796666888) (lf 16643981347) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 17248526497) (lf 136353669906516) (lf 17248526497) (lf 17248526497)) (node (lf 16443547845) (lf 122610043715664) (lf 16443547845) (lf 16443547845)) (node (lf 8658067553) (lf 852004) (lf 8658067553) (lf 8658067553))) (node (node (lf 2214830105) (lf 8043735258429244735504) (lf 2214830105) (lf 2214830105)) (node (lf 13960298692) (lf 1004403881100640264) (lf 13960298692) (lf 13960298692)) (node (lf 139104396091565) (lf 972868788104249352) (lf 139104396091565) (lf 139104396091565)) (node (lf 3326251) (lf 828755796099006506) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79174032212100) (lf 3441009) (lf 909828285973217336) (lf 79174032212100)) (node (lf 59926403964965) (lf 8043735265026314502172) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704738771093) (lf 122608834625572) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298276040563618513108) (lf 945849385739436044) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5570224147) (lf 981874339434151964) (lf 118761349414994) (lf 5570224147)) (node (lf 66524279136297) (lf 138550008840236) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 1004418177973239864) (lf 778327) (lf 778327)) (node (lf 70926889558125) (lf 114359142055956) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550627467) (lf 981901280086278228) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 981884780768084022) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584161895) (lf 129757339123820) (lf 7584161895) (lf 7584161895)) (node (lf 3293443) (lf 118760409694244) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 927833887449874456) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125297862) (lf 74773770788872) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194319) (lf 108860778528776) (lf 16175194319) (lf 16175194319)) (node (lf 3506491) (lf 108863999754296) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 12348784696) (lf 155655)) (node (lf 10773348923200854310916) (lf 1134999473395925016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1712209) (lf 122605478772748) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 9127559176) (lf 16040911023) (lf 16040911023))) (node (node (lf 1138699) (lf 3178869) (lf 945857082992246840) (lf 1138699)) (node (lf 59927477723173) (lf 981870487116922908) (lf 59927477723173) (lf 59927477723173)) (node (lf 1098995421161226388) (lf 115455096930340) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1135043461982748884) (lf 12616957964) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12013707411) (lf 11274616867) (lf 14496366684) (lf 12013707411)) (node (lf 136901614297257) (lf 8855392013067104190508) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450695248) (lf 1004410481660166204) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 68726792364093) (lf 129752305074196) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944730714125) (lf 119857706958938) (lf 15944730714125) (lf 15944730714125)) (node (lf 5839118407) (lf 9298113889528636407886) (lf 5839118407) (lf 5839118407)) (node (lf 8121098345) (lf 129749620686943) (lf 8121098345) (lf 8121098345)) (node (lf 3244301) (lf 945864778902454308) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3490127) (lf 115461874925636) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1135023662652096536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131955422773392) (lf 115455096930316) (lf 131955422773392) (lf 131955422773392)) (node (lf 140753663541484) (lf 846751503716155400) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9887652990688889487364) (lf 3441021) (lf 936852083566051388) (lf 9887652990688889487364)) (node (lf 131403384971407) (lf 774711501327269928) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191327264458147414166) (lf 122610043371558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 882808885621522444) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046451145187346) (lf 1080958479508570156) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 138001260109995) (lf 136351119769646) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 1062972120760156228) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703804) (lf 972891878654083092) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 87971467575444) (lf 6198808649475800924176) (lf 87971467575444) (lf 87971467575444)) (node (lf 7047094343) (lf 9298276022413756923988) (lf 7047094343) (lf 7047094343)) (node (lf 15906726091) (lf 1098953083653816328) (lf 15906726091) (lf 15906726091)) (node (lf 3473689) (lf 14496268324) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1105927) (lf 3244381) (lf 13556842570) (lf 1105927)) (node (lf 101716168335497) (lf 9297915703657241051164) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605092909203) (lf 1004410478975811604) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 972892977360420872) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 774708755769425936) (lf 1062957271447568452) (lf 11745222795)) (node (lf 1089973376620322978) (lf 7896026211044618059816) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 67626072694859) (lf 14966898758) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956283577) (lf 118761349333004) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838675991) (lf 14362894422) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021037) (lf 136351925076026) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852597349) (lf 1004418179181199434) (lf 7852597349) (lf 7852597349)) (node (lf 2105567) (lf 118758664650788) (lf 2105567) (lf 2105567))) (node (node (lf 1319063) (lf 102264245534736) (lf 1319063) (lf 1319063)) (node (lf 14698537163) (lf 14967046207) (lf 14698537163) (lf 14698537163)) (node (lf 13429788191944845590572) (lf 891787497707962376) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3326245) (lf 118758396723238) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271623) (lf 3342691) (lf 15839461484) (lf 13745036271623)) (node (lf 102815948431499) (lf 117658213859356) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135043605) (lf 122606686879780) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250681428) (lf 294924) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 87970662170760) (lf 138551552344088) (lf 1098989367538188362) (lf 87970662170760)) (node (lf 135802102669491) (lf 95669054717996) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057749) (lf 882803389875388466) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980598971) (lf 118757188206612) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946378259) (lf 16913031292) (lf 1946378259) (lf 1946378259)) (node (lf 17181409440) (lf 138552827412566) (lf 17181409440) (lf 17181409440)) (node (lf 7047274567) (lf 122610043732050) (lf 7047274567) (lf 7047274567)) (node (lf 17249050865) (lf 909828284765110308) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830161) (lf 9298140877041540218896) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 1004411577682149384) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167084) (lf 7231889363602151653384) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3522863) (lf 891806191687614506) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 107764756545596) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 12482723864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192783) (lf 93464864047116) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 7674647250169005228040) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033287691) (lf 3342709) (lf 7305793462074738245692) (lf 5033287691)) (node (lf 12617883818) (lf 1080949679992864796) (lf 12617883818) (lf 12617883818)) (node (lf 12618104422856248672278) (lf 6376095780) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 13959299084) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 981877088682983464) (lf 134154915053672) (lf 12013756563)) (node (lf 32439015923739) (lf 8855401020266358947884) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450596896) (lf 891820484734795844) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 114852675792889672121417788) (lf 7231970434992514236436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129505521685) (lf 131952334995552) (lf 51129505521685) (lf 51129505521685)) (node (lf 98531217821735768159698950) (lf 1080977167783559246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751488355205487820840) (lf 9126903816) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375377) (lf 945866977925742628) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3227987) (lf 129755526299716) (lf 1409359877)) (node (lf 31338833174565) (lf 136347495694360) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438020456222141603906) (lf 6376095756) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663525072) (lf 882780300735184904) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 1171471) (lf 3359103) (lf 7674737355146901635140) (lf 1171471)) (node (lf 130853629149326) (lf 95668786282536) (lf 130853629149326) (lf 130853629149326)) (node (lf 136903762043093) (lf 1099000915765919782) (lf 136903762043093) (lf 136903762043093)) (node (lf 70926621122665) (lf 118760409694220) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 117108525670547) (lf 11677491246) (lf 117108525670547) (lf 117108525670547)) (node (lf 1126003273486450842) (lf 113261912113206) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1990887) (lf 936857580520210502) (lf 1990887) (lf 1990887)) (node (lf 1056879) (lf 945837292588253204) (lf 1056879) (lf 1056879))) (node (node (lf 103364831715476) (lf 6346436645261274316816) (lf 103364831715476) (lf 103364831715476)) (node (lf 5436383241) (lf 1080983764853325914) (lf 5436383241) (lf 5436383241)) (node (lf 16846250187) (lf 6936642379230459625480) (lf 16846250187) (lf 16846250187)) (node (lf 3391773) (lf 134148203970596) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 14497218640) (lf 4764917767)) (node (lf 101166412513416) (lf 8043555121041219354652) (lf 101166412513416) (lf 101166412513416)) (node (lf 8929206032956583854226) (lf 936830092729516052) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 1062968268442927112) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 837759150552727568) (lf 936857581124190278) (lf 13892968591)) (node (lf 1499191) (lf 9150422822457658785832) (lf 1499191) (lf 1499191)) (node (lf 138003407855771) (lf 14966997074) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153058410315284664) (lf 14496268300) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159251) (lf 1335392) (lf 12282159251) (lf 12282159251)) (node (lf 16980091037) (lf 131955220676686) (lf 16980091037) (lf 16980091037)) (node (lf 7315693637) (lf 122609103241290) (lf 7315693637) (lf 7315693637)) (node (lf 2023663) (lf 13153894436) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 9664462864) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 1004384089891045384) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057873069) (lf 118756382900232) (lf 132507057873069) (lf 132507057873069)) (node (lf 3309863) (lf 108863060230186) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 16375513180) (lf 22541666230281)) (node (lf 8633913991695816810658) (lf 136349911810076) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 134704738771155) (lf 1826852) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028083) (lf 115454224138252) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936836693155233928) (lf 10940022812) (lf 945870277131780176) (lf 936836693155233928)) (node (lf 828762948696850582) (lf 113261241024556) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12839492374438441861204) (lf 1004418177570586674) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846250171) (lf 93468420816916) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 927843788759089210) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 138553095848026) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1062964968028889170) (lf 16040911047) (lf 16040911047)) (node (lf 2105585) (lf 101162049536036) (lf 2105585) (lf 2105585))) (node (node (lf 1335331) (lf 774704900767711256) (lf 1335331) (lf 1335331)) (node (lf 100949364644900102929432590) (lf 1004417075240370184) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 7748398197666958622728) (lf 7584211023) (lf 7584211023)) (node (lf 3326259) (lf 107764085456946) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 14497054780) (lf 1597573)) (node (lf 127005338443943) (lf 14630469656) (lf 127005338443943) (lf 127005338443943)) (node (lf 6510223377) (lf 122607894986764) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279995991999184976) (lf 828737104401334280) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11476885643) (lf 3449251) (lf 882808888037507132) (lf 11476885643)) (node (lf 129754989961386) (lf 9298239962830412316700) (lf 129754989961386) (lf 129754989961386)) (node (lf 119311441748119) (lf 1004400584578973734) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 851980) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 11544059948) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 9298140892434703007788) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 936856481008582724) (lf 876647) (lf 876647)) (node (lf 141304224719085) (lf 972885281584218132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569877) (lf 1135043458626453624) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575865442498) (lf 8043744303011894837332) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742795) (lf 882780298318807048) (lf 7315742795) (lf 7315742795)) (node (lf 3490065) (lf 945870276460675108) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 14497136710) (lf 2483134469)) (node (lf 57728185999399) (lf 92369446043676) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020456222074355730) (lf 134155384815628) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 891787499184635912) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 3473791) (lf 972888583340376132) (lf 5301739535)) (node (lf 32439284424723) (lf 113260972589096) (lf 32439284424723) (lf 32439284424723)) (node (lf 136354006221012) (lf 1004410480452206634) (lf 136354006221012) (lf 136354006221012)) (node (lf 13872528070710259515448) (lf 108858631045132) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 116558702747794) (lf 13087719478) (lf 116558702747794) (lf 116558702747794)) (node (lf 33539064438813) (lf 136351656640566) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925315) (lf 122610043633734) (lf 1925315) (lf 1925315)) (node (lf 1007711) (lf 81370840530964) (lf 1007711) (lf 1007711))) (node (node (lf 221207) (lf 7822176171160722800656) (lf 221207) (lf 221207)) (node (lf 1477237857751433224) (lf 9298276025712291807322) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 68727060930667) (lf 7748299118475156291592) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359007) (lf 108862791794726) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 134154378182736) (lf 11208302727)) (node (lf 32438747504683) (lf 9297933718055750565916) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045651) (lf 118757188689940) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 9932275724) (lf 2007157) (lf 2007157))) (node (node (lf 44531361882121) (lf 1134996725959720976) (lf 1062958370959196230) (lf 44531361882121)) (node (lf 65424767508519) (lf 9298113868637915480104) (lf 65424767508519) (lf 65424767508519)) (node (lf 1126021967331803290) (lf 778332) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153058410180837560) (lf 134148203970572) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14429905047) (lf 16107462768) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 119860995244116) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 1099000918181838922) (lf 6778560549) (lf 6778560549)) (node (lf 2105473) (lf 14093533220) (lf 2105473) (lf 2105473))) (node (node (lf 1826959) (lf 8043708236831480463376) (lf 1826959) (lf 1826959)) (node (lf 15906463941) (lf 1004396184519131144) (lf 15906463941) (lf 15906463941)) (node (lf 16175177957) (lf 1098953083654012936) (lf 16175177957) (lf 16175177957)) (node (lf 3244331) (lf 11409358890) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92918464454791) (lf 3285391) (lf 846777891189915704) (lf 92918464454791)) (node (lf 1417261) (lf 7822347314543632957468) (lf 1417261) (lf 1417261)) (node (lf 134704470319253) (lf 107758515421220) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028053) (lf 134148203511820) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1812111379) (lf 837759151358033948) (lf 1098997070293794896) (lf 1812111379)) (node (lf 1107986125593821334) (lf 11543511084) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826911) (lf 1004410481391730744) (lf 1826911) (lf 1826911)) (node (lf 68727732084845) (lf 107762072190996) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698127515) (lf 1080977171206242382) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 136355548954736) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 14496366687) (lf 15503777959) (lf 15503777959)) (node (lf 3227907) (lf 118759872757796) (lf 3227907) (lf 3227907))) (node (node (lf 417827) (lf 1134992876326060056) (lf 417827) (lf 417827)) (node (lf 114912858267791) (lf 122610043125768) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 101164197019656) (lf 7449731119) (lf 7449731119)) (node (lf 3359035) (lf 129754318340146) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3342667) (lf 134153036005436) (lf 1597575)) (node (lf 100617059360903) (lf 16912449560) (lf 100617059360903) (lf 100617059360903)) (node (lf 16174948559) (lf 108858027065356) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132188991568) (lf 7305757404690416893960) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 15944059559941) (lf 3187075) (lf 7674755365147364638780) (lf 15944059559941)) (node (lf 11142328850567594852366) (lf 6715389554328785485864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116164807) (lf 909818390569893926) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 945857082320945164) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944596496389) (lf 837764099630121004) (lf 15944596496389) (lf 15944596496389)) (node (lf 103916399583387) (lf 102266258800686) (lf 103916399583387) (lf 103916399583387)) (node (lf 942115) (lf 122610043617348) (lf 942115) (lf 942115)) (node (lf 1153060609606975724) (lf 891794097059708948) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85837127663781805736280076) (lf 9663873040) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 9150566961834990714964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 118756382703624) (lf 7181262891) (lf 7181262891)) (node (lf 3293461) (lf 118761349333028) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 114362765934666) (lf 4630814725)) (node (lf 57727112224777) (lf 8043537106642709839900) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605361361107) (lf 9932890132) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332435) (lf 909801897694150664) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956875) (lf 89619861536784) (lf 118760409890884) (lf 9731956875)) (node (lf 102816619585683) (lf 11275075624) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 14966784056) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554777) (lf 945870276460675084) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1237015) (lf 13826023502) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 117660227125306) (lf 12685107373) (lf 12685107373)) (node (lf 1597603) (lf 1062972120894373958) (lf 1597603) (lf 1597603)) (node (lf 115457138689183988937637950) (lf 118758396182564) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778263) (lf 94567664025616) (lf 778263) (lf 778263)) (node (lf 12175256455500754599946) (lf 9298276037806919712880) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314408036) (lf 9127100424) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195173) (lf 11140825126) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 129756465823826) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 100066027552796) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158293) (lf 81370840555540) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 945837291111350284) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035389081661512728584) (lf 548888) (lf 9002956974950468698186) (lf 10035389081661512728584)) (node (lf 93696104730989123407757334) (lf 1116985074618466344) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 1826920) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255135803) (lf 891794094777729044) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345598996) (lf 16644333688) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 17248493729) (lf 138552693194836) (lf 17248493729) (lf 17248493729)) (node (lf 134156258156740) (lf 114355585384528) (lf 134156258156740) (lf 134156258156740)) (node (lf 8658034801) (lf 15838576676) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830097) (lf 954842292282884112) (lf 2214830097) (lf 2214830097)) (node (lf 129756332376260) (lf 1004406080123928584) (lf 129756332376260) (lf 129756332376260)) (node (lf 16175177901) (lf 747672311913824264) (lf 16175177901) (lf 16175177901)) (node (lf 3359023) (lf 972880885014036522) (lf 3359023) (lf 3359023)))) (node (node (node (lf 756683911430455428) (lf 3457393) (lf 8707773031077955321912) (lf 756683911430455428)) (node (lf 33538124898317) (lf 954848889352650780) (lf 33538124898317) (lf 33538124898317)) (node (lf 134704470204565) (lf 111057050353700) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135043461982863588) (lf 118758664650764) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570256915) (lf 89620667432988) (lf 1098997070428012626) (lf 5570256915)) (node (lf 66524279136281) (lf 9297978762848117375020) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 122610043519032) (lf 778319) (lf 778319)) (node (lf 70926889558109) (lf 115458653700116) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14698111115) (lf 116554675683363) (lf 14698111115) (lf 14698111115)) (node (lf 15369674949) (lf 1135007169977778230) (lf 15369674949) (lf 15369674949)) (node (lf 8121032807) (lf 134155385634932) (lf 8121032807) (lf 8121032807)) (node (lf 3318163) (lf 107759119400996) (lf 3318163) (lf 3318163))) (node (node (lf 10773096719422698307588) (lf 954855485616750616) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8191291231262545068174) (lf 1062924286098661384) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194287) (lf 111059801817096) (lf 16175194287) (lf 16175194287)) (node (lf 3522875) (lf 111063023042616) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p32406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xffe28283fe87fb14141fe44038a0a100a224c379089108a60fc8228844b07e4112422b83f208aa139c1fb04e50b160fe82c4859307f4164445186f21142225c3790895088e0fc8222873b0dd41ce44ad8a0612b2255c503095512a628184a8a253031c89442cd83fa0b32163c1fd058d0b2e0fe82ca84eb07ec13a439f86ea0e7a1cdc37507350e5e1ba839687330dd41cc444f86f2113a252c5030949129e28184a689b3140426c44d58a021352269c50109a5135e28084d6a4370dd490d51f986f247e28f4c1fb23d1472e0f591caa2d7140c8b551a183fa468291bc5ff0c5945a627c835302d245a405780e6a46b057c919c8550f4b225c3d25231844608a42b882aea45f042409d522d83ae1d52915c2ab0196030c03d52298a5e19fa3e9c8970fa51fce44b87f2a44f488c33452258bfe189a911c80b111948863cf888ca43f15d4367521d8b9617542a042a98eaa0aa40ec521b80c615dc1cf52198196031c01452178a62007c11352159e0640640c98e94a427484c22f845b1e2d484e7968467217911361bc844ca423030c2e4520f82d20672906c1e110ba06743dac8030f69482e373832c8a1f13e4287438380860e0a904c5fb0bf21502903c855112b225c44a4e2589f20784274850a9b5f36bc712819703323622712cdb9032636826d7cdaf1b2a065471252058e861d2438f444d8ca61132901d0311e121174830444d82261132900c5990116148412e88670fbb20043ee51ff8212113a8fecf9f08aa3df225ac503096947ee02b8228a3f314042818448a3ef15d42b88754857707dc15d51f58516399a8f9c37902121132725c6e7065d391e72584591c8d46963b391a4a3e31da41b251ef86f211328a8c04101011f7e8a887de8ad702d415042db8ad618f416d852104221e0c43351ed83d20d248f5c175035547a62d9809904e5479e0f58360a3cb0ab48f1c6070c0615028f0c1f50116097a8efd1df21820eac85847d585061f528efc3b1074a434a8eec3d107e60f928edd14f0f0947663a487410da9475e3ad870ca3ab00e48ce51d383ea024c12f51d18d02191c241519d8a9e0df23eac54f0b320dac0fa808b0072097c3ea837c9017213c405479f909e1e7a899c5590e3a19fa3ebc36b032a45cc8ce880d0f4320043d047cb8a5a14bc37947958aee44ca349c7690e49052620d81e70ec613e42f88357016a0c344288857116222043db87df115e1e5443f91cf0542037406f861b0c3a09542b48049011600b42cc854504be1f6c3eb884f11221df443087cb001a148410881490d26070c39f81650db20cc28e7c5f106ae02d414f51cd818603b28e5c34f23931da41b351c78be216f430d51c589f21d8c20d850ca38707b41b348698a9a21a28e0c5510b3207d4045917d04ba453c3de51bfa36a1d943aa47e986ea1414281839e81e3227c3f440eb81e2072407551bd8226114216ec35505b946ee45887dea373214c3d7c8a50f5d46de8a88820a36b1b8c3708540a3673d547dd82311c01089e0fc8226a26707e489951b18eda0c141b451af837203728d6c5f10c39100628280cf080146ae374843f09a946a606180ea90b3216c42c51a7869a1c82377c6ef234b17e43aa51a38a021bc43aa51a18ca6044c164519f818606be0f680e6835b06b40e281aea31714848c585c6a33b119c07c812aa337152c10251998bfe18aa36bc6e70ea91b4e36b87430da5465e43787c0a32b1b9438f5193847e080a8c8c7010b8d463e294852307354636290918b90da227c42f51898e021194335518784aa0a4a8bec1f1006e45f28c2c2890c2a460e2cb85c2a303166414185c2a2ff0c7c0ec5179900e21be448886e8fab45e43ea477b8ef6222c335517d8512081a8bdc6a902ae0bca40ac81522f3227c40251778032004403e5175902a227c3de51738aa600f4233837ca2e3194437882caa2df117c07d812aa2db1554103516b8d52055c254516983c2070c28587b7116221428b3c12b22cb1f0c3cec8770f39458e0559161902a227c3c2515f82c2226e35d87a98f52216c44d515d88fa02128adc41f0fe317f431545c98bfe0ac209ec355028a1a4416f86bb0fe222c444941378dca1352042c13d002604da041c085001e020a2e2c5c90a261712317d157026518a631487450c5d45662cb85c6a2af041408181d8a2ab1fa444f88868803182420047298a0a182420247278e4e1d04394512183fa44823e8c50508011e0e3c187d09023213c40851538e7e18744579151916221e2407c89f10291dce3b9880ea29f227c3ea48698e06171a418c77b10611dd63ba88688fd71dec3f5514d90322244417514b8b8e207640a889f10d91dfe3bf881ca2931d7c35b514788f645123e4c89f0f9145161b98382a2870424238813aa283038489fc857227b22043ca513b83d2069a89cc15102aa00a289bc153029e00a289ac0b501bd44ce0318228a2630d04897c1eb06cd22863fb88b1114144b608382c8a25701dc03c8028a2531d14343c263055d1a0634385270d01449e73d82891fb144967338f5f05063d0a891c2891d35448608386490591447e0e381cd035544760e481cf0355446e1d183b11c69080e0f88202a23307e429782c10455445e02d805f03b1445688a9117005a00c472a5117a22a36a401b8d88a22b00bc01a803b1b150a0614082871e85) (ReplayFast.packedGroup 6 0x1864441887b104e222c38784e709ba2d745b6817709aa135c21c83b9078e2d945a883870bde0faa93ecb7314de0784938875716ee1da45bd84eb082a1434954927ca54b05ac27286db099549f619a9296a4e349c41a7927ca5430f1c26b528f8aa20a248be9289a32e171a93eca6f15862ddc9388335069a0d0c57d8b4702d22dcc3b181e1254249f44e980a12512137c5b686e50b1601cc070928f25494a260f09288a4fb2ddc5618b730b16414c0f0927ca5570f2c04d527195862ddc5bd92ab16e61d6c19a834b06822bec5a385bd0dba4abc2c5861910f6222c938870ea4df1b7444f85f104ae21e48dd87f724de0a7a957c1eb080e106c20789d324f22d42956c1e314394aae5bb8b7b0eb60cd453792a116e613ac0f0850d252e4aa62de92a7a4ba2bea952cb510f2e17bc951c8830c394a865bb841516e54a7e1e3929d83021bc426b529b8242067294cc74f09551cbe92e850c8c3f0c5c12a82ae8c33187c3978618a52f214c42b888b10fe1c3c39a861aa4f30314076424384860d3c93c52958c12100a935c407084249aa949c0af01862c9c2f88257053d4a4606182aea51f1d8c1e384d7039e143c42a8857102621fc1da861d070a17a4202528d8bc219ec38f528b832a3c12944d1c5250f46e40cf52838822106c9415285882a1024941cb7716a24a062ed915aa4f32b0c50e927913a601bc0418dbea4ff02dc1f6527994de2dcc0f08ac31eb613a426f8b5d16da49f412192790bb62ddc20a8f54a4f3090c37292790e3e11e47ac527d880e10942108b7716a2162c3b185ef24a6187293dc87f0c3949e612186e512c6257c38f83db0cf619cc1e38f5516a2103c5bb92090c5549de37284d6a4eb17bc1c383eea4e7045c0d35253a4ce143a121c24324a62dec5b9927189ce13745ae8b6d0a0205dc3ae8ac3143a01d40f2927113a6105c287885510ae1e9489e80df037a07ac1b482f902c149c650e81e50eba07a40d3811702620da417c81630f4a2154287840701d64804040526f83720c5a936d20100fd090e92981eb16f62dcc3ae8a1d03ca48ec42887f710aa1f4c3d28ac300ea494c19a8341168e1b741b48a1d15860be41858161027e06dc0a3831516ca0ad4354824304120bda935cb510b1617bc30e52698a1a499e42c8882a4cb471c06f526390421e3a930c609055d497e2868407082a10245bb8b510bbe1fc292ec853111621443fb8335067e2d1c0b486dd062e1c3c92dc2550b6a0a4a92cc7b1033d495e06f91c70c39495607087b1a27a1ec2929ca6f16f63d6c2758b72a4a3480403d924f8262069a926c70f2497222c4295249a38a491e89f80dea48b08e47ae47dd8fba1eea921c17716d949063c08850a47f01bc05080e0a46307ac1b4520180a601540ec51f58efa1ee28a0c41b228247128eec1c310cd471e3cc8884a38317f420151a5816e037a8cecf4f0aa63d828cdc75d232313ac91d518988b63bda8b6ce9720e20a0c7eb48bb90fe186a45cc5ff05591ffe3ff885c916f044c32982ca916b003c00d813a91671c342a6870e916307d490048a586ee4772451c1f924610b6e0f982da8a171d84285489f8eb6471a44bc54d231122462a69190827b0bfc09e488183d64732371c6e323490a1e14391f48ad70d5c2b5485b86d64672427c28923811f5e01e87d6908700ec8b6480383e2466a0ffc1f103fd0a7e1ab829e84bf07d412f425d83ea09721e2c36f0789143627c850c85bf0d5416f421183e60842107c1f3041d0a861ab82a0853b0d5c14e43c186de0f02170c35505c108160f88204840307c4100420783e2081a15ec1f705790df61b5837c88670dc4219438f86da0e3a217c371085d10de1b8843688630dc421844cb89f6132a1f6c4ff07d91ede40187b68fff200c3ff47f590061fd23f3c8030fcd1eae40187aa8f33200c3cc41c390b6070a3d9c85b0f65209e42d88269003216c421479790b61e5a006c80100191f1e40087c68f1b20043c647ef90021fba3bec84f0ef9212e427884a8f17213c3c54833909e20ca43fc88110fd209644088248fc722043f14839912e20e241ec8971079204e44b8812911722944514841914a210241bc8a5106d1fe645287f890c722c4431478191621e0241fc8b1107d20ee458883a904322c441047f791621fda43bc8771115212643b8848908f22444234819912220623c3c8910f0d217e44f885e8ee3227c3b8482d913e20b239fc8b70e7d22be45d873e90d722cc39f486791721cfa432c8b50e7d218e457873e8b4321ac2d0452190c61482430c8610a41217e42f85208f77219c29047b990ca14820e1c7b903851ede3dd81c28f031edc0e1400d8f0200323bec77d00191de63bc800c8eef1ddc00647718ee2003291ec3d107e20f9218cc35306310c4e1a98312862b0d4c18a431786a60c5a264c4fb0991123e27e848e891b13f4246449189fa12421f5c4ff07d50fbe27f83ee877f0dbc1df43c386de0f0a1dec36f077910d61b88434a47713e4285450789f2141a284c4f90a110e0e1b98382826f140409b51fb83f247ea8ffc37923fd47160f391c4a3a7167c8e9523983da47328dec653237945ce1b59172a2fb15448be518f80b2463a8b8c1fd22e146ae28091aa880b1414202426d83f609b2138c1fb04e109be0fd826e89a3140426843d186ee0f42896c1fd2259)) (q (ReplayFast.packedGroup 6 0xbe41048213166e28740a282de86330c645b949618bca0a624aec74505610c665bb876313a6227c0c5806d12c225740f591cb06ce2dec3a292bd24862d1c8e286dd10a2214c42b87f7107e222c43f81ab223a05940bb82af16da095426484cb0632190404692cb0c361c2430c85eb0bde17b42a383c10efe1ee2965c5b50531227e44f8b26a58f016403e52b38b6209d244fcb7713a6062c5b991cb16f607ac3b1806d2486471442b92b310fe227c57d524380da137492181aaa56717c44288857237621fc8e7861b04aa0a562da82948beb473c12a829084870cec2fa418b96e629bc0c589d303be4b1c959913d10ae4b245bd87670bb6090c28452c989d61d7428652b3a5662b0a963cb7316ee274c537818b0ec62b0c0ef806d143a01bc04192a91bf2066470352bd84c21d043a28331039e22b2941c85710fe44f442891bb016a17c48d6856b0472037a0c5cb730316274a121c06d09be1c943728b6c831713e40ef806d143a090c5bd876906c60be41818b3706aa05149418b77083e2d4403880b702c21e8c3d387a50f0244f442a80d903161422941cb37028a1d8c92f4243848628740e481c5045a077c03684eb0eba143442a87a525062ddc3b7836300e20be41819285a57a0582941c06d12c22574942833d06762bec5a3814925062c9a942c4eb00da4062941c26122d322b45aec74b0661258e36e8316848701b41b383610eae4a12036c243080e01b494181e901da03145a8840916e5257e2d4826e848745a4036928303d2090c4b1895f01d603b403b8079039e02fc01481a720a204bc0848b5d209a115c22a9057204a4ad62ae9144a2d345a4212928396e64ad494152c58ede18b2941c9d325062dca961c257062d4a0e8b4806d04860d3c3b781eb06d22dec17c8303143a1d7494152c190ca4afe41e8490a56f01c406f461f815e06e430f516996ee2dcc20a806d069e2dec5b98b7722d201b41a58afb0b7a0d045a38763066a49bc593888108422d4450e85ef03ca4a5e929861aa2d32dec5bb8b7322d2274a949c5b507c545a63b1806d04860cd44b1895f06960d040f58afb168e16f436e926f164e1a5427384dd16ba2db40bb924f22d20da4942ca1d05f20c0c941cb37028a497e0f38071249b143c9198160a2d31d043a284d709aa47a42209219055d1a563b1924d238916e605092b680db2dcc34a806d0b722ddc3b392848b731054036c69500da2ddc94185db07d7109431440ef85560ac4301827280db29bc34a929703c24a0c92f8afb04860d0c0f68b47143a0da417c8303166e051403687630a1e215442887a523760584949806501dd01b60b483530ec6078427c896112ba10845a885ef0a1e215442888570f4a20843c0887f02c2057c05c80bb0c361874032806d023216e41d59169001a0fac26f881f07854a0e9418b72a57b051459b52bb8f4a1e4a941c9d30d2a4aec5bb87672506274c34a92bb16ee1d9c2ed915b16a202dc34a84f914de497c57d80a103be090c19a80dd0f1e44f43fb885706862d1c50e835302d21e0409f8147028a2d9459b850f0d520c0c179872b056a0c5295dca6f24be2bec3b1841b0142077c95cca1d255301c495480e0a56f02d412b80dd239e4ac68dd878ea52f1da434a528d80f203aa93fd13705e9497e1a68694a4bb106c287469596f629bc5b9869515f649745bb8a1d24be274c21292b115f649745bb8243143a497c4e984eb0eba078428688550f4a1dbc0f6836906062cdc17c8a1d028a07840b0806501d549c637884d8a4bf13ac3ae84170142078419a850d10a6215c3d7913d033e06e403880d8a4bb105419a84eb0b7a1d740f092970a191cbe21292508bb317642a046958e5e29bc5bd869516e546be34b814d09211a565bb827709d61d740f0833512c225743b7833f168e497c2fac6dd02d20d4c275875d03c213e442888530fee1ebc4458317062a06740cf870f0e1a22cc04585990c7203e42e1886d229e03c442f825d05761a542fa88628e5f29bc5bd8b7309d61d740f0925d13a607b48d7872ea4bb13ac3ae925d238949662f7927e915b098415747b58f6a22b28d7c40701da03142058b5082df05bc36f8316a33339fc1448fe8848746bc121834f14dd090e8d792710bb61d9c5b9896312be090c27484df16ba2db437292b7251a18ae904862684872dcc0f091af24e2176c95c876704862b0c19a834d06862bec5a381690c5610944e980a124b24aca315d055233218ac13e85f904de3f4a95cd271235e1d9c9428b72a56f13a438f867316b94ace20f8b5100e6469293ec16f099549462ef8628a35f2dec93e92b3235e0d04561834b03d62dcc95b89d320a2139c26e8b5d16da05dc50e8ccd00de494470052b783d62d1c57d923901da2c9c05f825704da3f4a8d7d2b316f629bc8d789d316e62dec9598a6f03c21d74275850d24e21dbc121925d15f621448dd927d03da49e45a89239164e02f42fb829f04f63a3a959cb7325664ad620b89d2a56749f45b992b183da49e42048b50a4fb2dcc5bd875d24e22b0c203927d13a6079c20f8b5100e602dc957c0df255344f442b850ea54f493428651af96e6079c3ae833509d6143442988570f5e44f48d780a1254d46be8d7819ea4fb1094938d27d16e649c43a0875716ee2b0c19a876906960d045bd8afb168e16f436e92af0b16) (ReplayFast.packedGroup 6 0x19a29f2c6b300d94f8e23e86d4a7c314d433f53df8116029a9eec5b3013209d29edc03110054f669c98896a7af166442f53d58b3e0f029e9c55504094f462bb806304554e9e01d815b274d4f3e2a88207232e45629e6c6ab09754f2e04693baa79318542e153c789264f1602c839ca787024c2cf83c2a783023405553bf892612ca9dec80b06f94eee3e2878b015519963e188770cc90b3608986530599170643785c0a77307fc9dbd3ab014d4ed609492210cd14ece32482c6a7630c6405553af811602aa9d6c02102714eae3c387c0a50b01149425395a72a08129d4c04127394e9e094916510054e9601d812922ca08129d1c49323e54e86320810108654e7e0208477273b042409c539b9432285e50b84dd143d4e662ae847907054a162ae9284a72f081c9cac669272721dc3e15391808a45129c7c55d07054e3631c8668a717191c8ff538980ae088a8e0c5f10c35108e21191c0a70f0d4c36e8862a70b07ec0fc82ac8ca31dac313464d8ca219329c1c6dd0e1d1a1e01492190d0d4e0615782b104ca085c2a052b9817a4ae29bfc7430e9e189a983c1e7016e4c1c287537d83d206aa9bdc1810de2135297ec75d25f94b360f28071082e4b329bcc0bf018200a29bbc16926eb1b7418a53738d4e0bda9b8c75d09ba14329b7c1df10a2215c3c0913d030e03629b6c34b06cd29be0f3841114dd4dae0f384170a1d4da60f6936786124d729b2c1470d1e123a9b1c7c70f754d8681d83a520592b5e2758ad6a6bf08ec7ae535d8eda0da29adcdf7201208fc7a5535990aa215c44a887f0d761ce430b53578a1e4d4c3fa885ca6ab13942718ba4972b10545ca528783c205ac26f928724754d365dd8a31269a2dfa99dc2ff26754d4e17f81450d220b7a9a8ce9705123d729a7ce8505123d2a9a6c58702794d2e0cb81991cc14d265278b1709be295a527c4dd09d6293a9a3c58715c94d167ac906705123a4a9a1c157095927de26e89f6a6831b6c953533f83ca0582891cf61224641d299ec68f0d6d4cee0a2932ca67305c40d24111822204340ec53378b160ed299ac04301014cce21c84a4a66306ac8f5817304e54cbe008801901014cb63b0924d83ca4932995c17506614ca63a0862c99ab01c466a4b9188162e425cac40917294c9e30480cf08054aae0b980c925554c967a68e8704f63f2a991c1a322ad49f62d482708dbf1b7c93e53218c921a0a98fc0b703be104498ed2c9263744fc06e53198196087c158531783ce4aba92ac4390951066e92a819aa48313e40a392410a1d4c2e985817b05894c562ac867ea627012410852f58c124bd2988c07102c14c2e8d0930b058d4c3e2d88272a61b1b6c387530b8ca21352925c4e724954c26020807ca60f0fb4412c82510ad4c16104824aa60705c409781a6a603041c16252ff82ae12aa925d1d72496471297ed23b24961c3297dc451090d4a9e3ae92a6a5f30ac410a821f06154bb697684390e92135297bc37906ee134a97ac0cf05614bce12b91cf25be0c5a978c16125df06f406f52ed8872134c25483cd22714bae1e6817f09ad4ba6020807d25cf006c09952bf878e4b9a411d2bf10454b9e3a0874525cb135c971c1cf0fa14b863da819ea5bf1fe43f048bb8b7a106c3ae91c50d2a215c39a88baa5bb1ed438652db86a61fdc3c08315027e0ad417952d9839e135a96bc57700c60e725a8c33f16a149860679260a5ab1e3440652d384be012495ec77d0fb54a8640c8776a4db019410482509c4b0104900802896ef01049364b73a49648ea4e9c5730739062637292a080db2dcc0c489d300da2c9c20a8b7682c7078409081631c49274e4e98189082e2dca942c47f228949d60838138857f099c15f526b907a2152420c84110a5490e03780de94df02dc06e4189831229ba5bdd0131eaa0a14747418983d6472c5b98b7b2486062482851698bfa4b125a8d2bd04c20d9c0e281c922d129be0368189202629bc747819920a1062e41d88510a1d06260c5842503110afe15f8028964f1dbc8e14afb82e205cc8954ac38286050415d87eb0ef1258e0b48962943b05c40b9802883132dcc0c481e5143906260c48b7292c70cec4b14189831610845a88b77031202bc05e8b2715f629bc0c581e901ce1d8c03691e723960d9c5bd874524860ac4286824710ae2b0c43f926a95f72ddc0c5842116a217bc3b1806d16ca2dec964885710fe186c2da85bd05322bea0c4cb770312062c0f4842116a217bc3b1806d23ce472c17c8b7b2486143442a885110ae1e94410887f07de187493583ab15860c0c9428a1c99ab05140b04b6583da47220c4cb77031629bc2108b510bde1d8c27c806d23861d0c3b48b7b09d64b2480c8e9519aa4854428885710ba06243db882110fe04fc93a83ef0c362d941c287030956457483752d182ee06aa967c58b00e618648e380e0a4af162c0399256a59b143c0b1d23302c5227e2f880b510a2215c8dd913d10fe473c44f80dc86331e3443a418b83160c6403692aca5971a843aa52b98bee0fb2326c64d0ea94ab60f58b6d8ede0d9a5a3c5f7053d2cde0f591ea86330c645b98b770ec6274c95692b88633062c18c91cb16f5227e141861a86330c6457d8b770b7a274c5b98763113e062c03681eb23ce0d9c9218745238a215442b84270fe621fc067861b0c320ac439c858b1586))) (q (q (ReplayFast.packedGroup 6 0xdbca01881b0efe21dc41887b90cc610bc21a85630aca159c37c86ff02964b021a2cd2928d6346c22b863719be151c04687470ea20e2c36783451a220eac2b38be30fd2326c0f980510ef233a44bf85a08ef31fa464d81f3008202340e581d1020e04cc0c281ab0ef20b143ee897f806e31e23bcc36f0ef11f7616783070106034c63c80a504661e143e482108ef30c3418d8cb718f209ec3ee4345a8d6346c25f808d0a06072c0e885010a0a486c1cb8399193614bc0078047003601640f98be3005a08e42d08ce9059644b4099830703560d1418d8aa518f209ec65b45a186de528c08087788693347c3a8800d0e8e1b3466c8cdf0a9200e42d0837d101a1f1c6bf83490d6633fc4bf8c8d0466200a4bfccdf1156329c3f4897b87562fda455c5030a0a329c90d8d368fd301042f9c24728d916862308d7e8983140c2828caf243635021a4cd7f007215243a687470a0211841be880910ee13042408b9f1746137426f8663174e2a0431886390c6e1c8c1a4949f19dd130623085490a06140408484510c6219a2216c05922a10e2e28184b88323011405cc55b22890036a1d8cdf294e52a400680bb1ae9003600680b908aa02ec68f40b9a8d2140c2598d66801b02e4a34800d097e333a07ec5a90bcd0036a348ccf07c602e40e581d10a0203f400681ab1a0e066453e400d8a02140c5cb897b0a0a2e0c2ac808d06de1c7463c8685006e14bc3248ce92946040441a800d008e0e2c3f48d1081fb14142808b8317360f8c2ac85b50172023432b81cb03a213dc2a4803906fa20144068809101e20b43c688492806528c28e859d086a03f407f819114fa13d405281ab0dea1d7405b81e7066a1c2c34288ab0c922f0c0e141918172166c2808b9b07ba101c1f185b5030a0644275947d0bb62e741f6c763252d02e6a348d471a9e34542a4803908aa0df4402882d252635542ac83dd0172507467686490d0a1c7452681991a1502e62038d4f28d2351c22a8d55007215241be880506e2140c28284c129562e645c2897f085610b405c94af1a5a159c1c5885f0ee217cc04583ed104e1682a57c5030a0a0e6402c94ad87622faaa55cd4f09ba137c5af8a4d839607442f2871d0356342c6408285149952a62ae939081d312fc0eb81cb0a0214145c18b9b1aba0fa42088d3701d22772a53c0bb18b152962a58037040d50eea1d8c40a94712fca0e54a18c92527e08382caa87711f46694a858c9250ea432c89510c929e625f8a79070e2a123bcc8310ef1527690386baa9370a0c9d7404d809a1dc2a35c47128d5526631c866aa92f140ca4ad4610cd1524e40a885aa2c7458c1e140e9a90a03a2a48c7011741523e22591f9291b004c2939144a91711cca3454898d9212d2a43c55d08f24e42a42c5030a0a517aa41c52f0591520623a946aa8ff11b41c1540585065012a3ec50115062e8426f8ba4a8f714042829479813216cc1e854778c920b2aa16d42d101902ee28184b2817302e405d8770a8eb140c2809464a8e7140c2808505072e0e64296801907a1503601f940ca737011423d8138946348843354a2d8a024e6a4f9c9f3146228a42758a2c9463137c2728a30a8e31b3c25c4b47817a2d1aa37c5db084d35e63c1850c98671d8c20d91c50f07499c30e47778f0e1dda2c2c5030a0214146bc8bf70afe16141d983b10756357468f8d3724360e641cb8ca7008e006400d852d0a5e07cc1e884511a96359c1ec836f1aea35f461684bf0b2e00b404683c3103e1dfc3c1800d0f724c4c07d81010c6e0b3c62c8cf3224235fa610cc21186551b602b8080a8d7140c2809466a8d3191c8fc54678212112aa32c3792379518e28194618d5612e2a2fc059073130862818505074630841d8839900b22f2aa07ca8309ba29f24fbc54f281d27d60fc824a8a1713e4273865f0a16481c35b49f393e627dc4fa545d88e60e0aa2dc76b0da91b5e3b386d6a8b3014410754578512210a6fac27b1be9515628e8434a88b0a14a22478982561e743c45453863647a2a28c0a5077e1044278544f8e961342a26c8330fd9512e380944b0b890b8e18d82e30589512e43a93c98f8e45f28c6d18d279151261428206a88f1b9426854458326459c103544381ae02b2a20c3e7287150fe04680a6a87b12ec34e84b2a8770c6c1655439811a50de2cb83c0a86b166414191e0a1ab0eac86a543385c608a2a18c6e70e414c4e2b49312a85f0b8c164542d8f4204a2a15c63701f607c414488430f7a1f0c4168877285310cc334848b0d5612daa13c6a92685452e046859722960f02a12c0370062365aa11c7c5101600fc2ab837ca843155431c8205057603c43de541d82025072a0fc557277b00fc9de541d8c8210d2a0dc5590d094ef69de82068fdf16642e347bb857a1fbc3dd541982561e74404837ca82f14d433e5415897e10d2a09c669244204aaa08c5990b85502e01f940aa81f0df48bc85c2a81b4ef4101540ba77a0812a04c6b30cd14ef69de87c4a80f0a2410154058b322242a01c08d097e0f0aa00d1970b854ffe23786d4a7fb02ac18c9158a7f7015c98453f98f0a203c1e053f78fb61e2c9d753f58c8e47ba9f9c701279d4fc625c86370d5619a28e9c299051e16a413a47dd8b3e1f748e953ef8eea163a9f6c1010ee11ea63d4815ea7d708ac02b8252a7d3202431c93e790ee) (ReplayFast.packedGroup 6 0x30b46b38007022e069c0038d75032a140c28085050e9a0f4c53c8d4a974703eca0a4b0f81762c3c1a24a7f81f603e4677497f8a061404408c64708a1168602b807c8acb192433f44c18076459c10244b5a81e29fa05dc4b5198a11e405d414b8296001c606414b868a052c260444b897e5154a01414b829632942258ca701d2159423c8caf1952151c31b85a1181a0f4c1ec8ca1195a17ce2cb87788b430d141d38ca28acb02ec653414b994e0d140a584c18746326a225c44b198a12d61d18344889712d4229852723f2157422544b588a60e0c1a28453075602ec5fb444b8896361422f8d6a8897119422c8d70869320443e24345868a140c2828348868b25fc1a28bdf0896130431b8ba317aa00c411f854b0a06114c45582050f8621dca4a444b97462f5411f844b176a2f04455847d096a094c55c444b97822e8c5ea823f0be64e9c5eb88ab07171b241c54345868a159426043458a0614041bc91bd068a2f145ed845308ce112c8fc948d0b412f6e5d18bd5047e4f6c3e18877115618e42a59496978b2ed4a3588aa8b43140c28285a09783114c4bfc0bb115517ce07d80f90be62f7c32983448df310245b845f38a06140407980fb08a22f7a2c2c58d0cd115fe22f86688acb51a423788aa8ac71f1410143458a0614145f340e98ace15a42b08585115615fc37c8bdb193a14445ea80e9068a2ed2288c0430be503a62b3856918761304455857f0df22f042b285630a22146428184f70a0200bc4bf8bc50f7a1f143e1882d0f3e21dc61e80e917bd30f607d845f086604a421a86690cd6051c35786db258130ee2bf86f90ace15a4455858508f252225e2c23f040915fe2b38569187615fc229846708ba1304a348bde8aff16142b38569115615fc26086c90ace15a41c588aa8aff30ec01e857f12fd2f062818505178a486c5e04c3b8ace15a44558585176a25fca3584b5007e2f7c260845b0aff144428c857f0b024e52610d3930409301e01d81288b0b159c2b4858511552f9e675921b192d2f7e2818505194a486c69a458597be16145f3803b12fd2f9e4bf85690ace2f5c11e8511040a1f1440585110e8e140c3a884b909661b3c229847906fa1be25eac5030a0a2f9c90d8bd497bf140c5ef847d09652f7e3a385030ea251c25edc5030a0a0e5a5ebc5030a0a33e490d8c98979f08fc9ed4bc7848e47ea4bfc5030a0a25fa25ac6c908fa12d25e1cc2118392ed60038c06961f0e8c68f4a9783ce450253ec1f50a8a4f5a215cbb5152d001e003842b161e0f5c1ea8cdf14fa31e2587cb0f085630ea587cb0f0856001c6468cdf28f631a46488bc3068a31e25e1c5990506022c2a2836b00722f0c64a8c8d28d6322422a91d50faa20144068807061a20b43c6886f294202ac2e38c7109ca5072331c7010cc52f0e1b58461280a45e48ea4b0f99be2c3c0034b158c6e19a2215c00719be2f0c2158b0f98c651cc69f83a31afa0d14693442b98822f3c003947b17862f1c66f87530e8e189c149842b199e51ac669442b83e2152c2159473198d10ae2cc8567085633341e983a3198910ae1b885030a0218548c68b0f08562c525dacbb509be2eea5e7c00728f632ca5e3c28904f632e25e1c00707aa337c53e800707ae33125d3c10702652e8ea428cc6973f040415e4b9d86fa4b540554b978176334a107c569009208e41074b8d8a96464a5c1c54b04052a062d4827294fb0ec41d183ad1a6252145f7498b8b3e217a4bfc5690ace0d26633921b18f900363068426800f337c006800718ba31341a48c4712fe3124a4283b1179d25fe1d18c468b0b140c28285690ace30f490d8c488693319466f8c590a8e052c62a863708ae0d244bf8c490ace16124bfc5030a0a0e5c2b085858ef20f642cb8c62869331441d38c49290a0ecc5e7414b8a061404074c46d291d001e0068cd9000e0d2407483452902337c3a387510d9a13dc2808505178e35fc6b384bf17622e344c5814b0b2e10246be83d91ab903a666c800d000e0d24a408cdf12fe03a46bf85471ace18dc2298cdf0afe16343bc85850b2e52146be8d3707b21d361d38d5c81d335fc3a687470a02359c22b84bf01d20f6438f94911af929366bf86b319fd25fe355847b09690d266a5834588f602ea003ccd9001a337c1a4946b068a0dac2a48039000e25fc6a38d5708aa18dc1be8805149a217c0f88c80949b140c28285690ace328490d8d2c92ff337c2a48a4d076225fa526c03908aa500c40a837c92ff337ca35897e800f33640068349068a337ca358007076225fe5f99485074634d2003ccd9001a0d241a28cdf000e52b4006800719b20d241a28cdf290a0e8c696400799b200341a483450072337c2a4845506fa201441687c90a3a145c3a38503039607443a8859f097e528c21a800701e625fc65d8cf5192a0ec4601804109721b3c3f48133195e06ac119821106360b3c162497f8a3a003466c8349068a115401c8cdf0a920df4402882d097e10d4079880f011a0efca51859f0b2e20244248877101a1e342c88a4d28c6198c38283b117b62f7c5eb8c0112fe0c6c146801104e52936046850300ca0104a30897f8cc61bfc0998185014a13c43eec411016e4c5a1a2c3451a291de625f836f2806206c3bf88310f72002c21a46f98a0614142b485670b43326c90d8d108297115c25f86370a8e)) (q (ReplayFast.packedGroup 6 0x53960ab94f1284d527ea72949ea9e3194c17b54ef8cc2462a0aac4a9094a05541cd54ed86f20dd425254eb83fa0de43298540a9d30b1432a54e78606084a9abd35724da4cea7c5cf8b074a3dfaa72c68f1076224c35d54e3887612ea98dc587263552ee0fd81f925251cb6a5d8a088d7b191c34146b98d7a1cb435c54e18cbe1c32a6fc5d707d54d06348876126812c3e5878508a95312aca5484a4a9bb025413854db89764d1285cd0f521720e8c86654d9839a12b25c7c145171d535e0908a58a46b07940a29234a9ab1ebc5e043ef817a05360a683ee8f6b1ed40ce4b7396e64e0a1f7c3870d2e0fbaa64c4b9299212eaa69c271012a039aa68c1450eba4932a67c0fb0981533623684aca997102457754c98872509a9afcc9126be09323bbc761259902ae3bb80aa8f531ea435b54c7863609baa62cc650abd530e3b0850ea8e351c40365235a46a1422a60c15705ed52fe0a6848ea97b29b40908b5aa97729240908af0a41b48342864ac7828a051c56342138426092aa5cc3050d9d52de0f281e3137152d652f812116612c3e8dc8b0ea553161c95454b38c2e4a5c35e548f80b20ffa93cc415291d208e20a927887df208c1f754b183d231a2a57c40f24f3079493c54ad885252ae08b8486a9530544227549f828e527aa53c1cd05ed0b760a282dca9431d849ab549f870e1a3c248535783ca4d5aa4bc7630a1d141e3b18506a3bf06f41f74e2da3be38b209ec58702793dee1d883ab1ef552560aa822aa6ab4d540ec5491807e0df2a47c58724f1523634882ff0d7549e63b192790a1d522608781d8a9031d8c20a924ca8fb105457b547b828a1d8c9265471a6762baaa35c6f710c551a625d84390971518e24584b8a8bb055c17a413d8ebe04f2a2cc03f0409515e02185a0a27f331c86bc01b00f9394e72990c7074a435a4e0c415083227022e0c5c10f8103660f3850f227e0362a2ac56d28b15116087831ca88700dc98693dea87700dc000930da756080a970c16b25c24c32a12d3a309ad50768ba83c2a82b06dc0ce540f88ce507aa04c39b01960aaa8fcd3a700c647e2a03c17922554f6e0368b3505fe286a9ebc37f0abd4ef602a84aca74f018c113536d80be4db244dc6911136335288dc6910a1538b6726911b1c594d560e7935505554e8e0c0817706a13ce6030849b07390c7618e82ca9e333c6464b8f38a72b4cbc138538b8d2205148ee53858ec24e060f2850ea6ef0514926536d85d208a29b2c45301094d7e031839aa5531d7c9545355863e025c0775343863e09ca97fc76125fd4d060f092fea67b48d4287532986860b2a98dc58d15514c4e0e980e6a16b0eac1d890b4a60f07b41b451118d6644420c5c18b15e54bfea4e850ea5f3225435a40ad8d9212ea054c6910d750006056800101514b261d790a6a40f481c28752c1810e029a432c8650d754aa634886170d764a5e44a887ca527030c155527990ae21fc30b526f854a182a92fc58700d9464e8c98aa8a48307140e780e6a47f051c926521b80b20e6a8fdc63901f20af28fcc609195147561fa8ca8a37b114c34051938b0e2aaa8c6c12b001202aa8c2c1e901cd459e07c82baa28313ac55350cf854a09ba343d3850d0d42ee8f19380a1671d2c99450af83ca49027cec0cb25f139160f192a89c73077c91f48b1850622c2452c5ab114938ce2a394089c5f10940754e2b8aa24612331c54d0cc538a601b94448a171d642854d85805a510a6bac4dd268135c620893069ad74d448384cd583c633526abc33924dd355620b925e9a9f109493c4c4783ce311a5e2c4df1789351e01b94069a8300ec1024ba388b22e8a69fc1f128ad34d601c837c9a63137c9aa4cd38506334a696c76f06d131963548c64971b00c45c64d2784724c4a688c55d28b9342e01f94249a0f0cec9bb4cf588e24e8a677c1e1259133b61b591d4908707c44214cab88ee4e2a211c0c50845052e0a58caa99d707140e780ec99d3155c23193bc99a7022c2cc825c999b03bc136413ba2ae04ea663c0410271331635492fe997707c43b887bd03fd1a562758694997307ac9b642dd8d220b7265bc439196705dc26a49d793ae105c2068b8a93af279420489d6995f010c03e4b8f80ea0bec99f49e980c20e624edc1cd038e069a4ecc9db13b2103420c8b8e93b3276c4ec840b13d132b62d583d093b7105c20a840913b532a62b7839a994f01740ec4ca584824d7a651d04f1c0a035c7494c9983d203040ec4c9788c2119c79b4c919946324464c83ab192d32466518c911c560e9c7174ca3994a32646518c96994b32447144ca399320ecc8574ca19f3a0ea47c54c97992e42ea64cc3af1931327607c84c0993726fc577841115ed32661d883a5219d325e1d983a9216532466488e45074638ca648c3ad074238e2640c64d059531a628280c503b1319e0fc83750aee46d2632d34302ae11bc2554c63897e528c27a8c5d908e20ba62ac4e91e6131461a68b64989b18042a04c498e961f42623c0b508364c6c8e24c418b7a1d6c30d4c3d816e104c2f783ee801b50e42cb83e7001a170a61dc7450e961c7a606c7650d992f9e2108bdf818a2f6e0f680ec97af07ac1b24bd58bde30ca5e2c16b161d2f060f0819c961f07840cf4a798ec24cf215dc6390575062e3b081e503164d9205dc3450396074405d8b0f2916) (q (ReplayFast.packedGroup 6 0x13945205599a0d640e41d1902aab2f162c30c55659d2e09ec7eb51998b5a46627d8c5571f61540e350950285bb0bfc16e54e58d525392867c5ad219d351e2a88d46a8bb1aa4a2e53a78aee4e9aa15c45f28551eee0fb87baa5db4bdc97652578832495a561c14515853ff68048ffb07463ff29dec05927793f06ab29496845f3f041178f5ca3f315c48fc559580b2015425684b89f6708cc7d955938ade1502919c1e52465449e009801b010144968928fe9224e09ec74c5591802a0074040558f80b232a27decf5920ca08cc7de558d87420eb484e558ba72619b2ac4d06b074e40e2ac3c56f07f2486aac2c0572afd560e3a5874f095a073426a557789de201e4238806a4070654095800901494626abb91892405560674b82331cf14f569ea8f0908c23bda9eac46508c640c27d5cf5520a608cc7dd4ed39f563b4a937c571044949a63b192690c3546662b8926e9bbb39346ee82331b9d3fa6892827d224d3756705823f1ebd36f66de8dd49f5746647a382831ce136f614182891b793b4e7f48ed304f63eaa8fac56f07ea182a7efd0091ff60ec46fb4fc59b320e8c6d14f7781264f527a0ceab1eee09ec7ef4d8d84f2363279ece671dba06547ad4ddf88c2507a6edc05123e936ee0fd82908483155483a4235846a09046e98dbb046e370a120c241047a08bc6ef42419bb6386211acf3d048208d411d8f409e7b3f1479e82391edd3f1611f82311f893ec62a785491f61431e2a585510aae431aabfc571044d376e1198ddaa33b4674abec5550aae40c2abdc4a109b1491683484671e0137669228e091bb236fa922d57b248a3ceaabdc23f04623f02abcce09047a36faabbd20308be119c8134dd9847e08cc6ec55758c6e19aaab4d569209d55ce81b8e0507564192587c1e1161d55c6a1384b8aadf40b4a0f8f5ca5934b24ab6ce0120a64d861d89024a5934b241d683b31bf54b2670483af205942168428e091bfa0e8c6fd5085a6c20eac1d89020a0f338147ac823f20c9388683c8e15076242126facdf51c4e38741d68e209beb37d41d983b1212137d696490969bab363413e8d8a9b4b36946fa8dd4a33309f48cc556b854a548aab4ce05075e40a2944c289251154fe329953ea773022c13d93b8aacf154410255559ff63ff41d28df6a0773d541448e8e85030a047e54fd99fb2555481683a120753f6681290350746414a140c2811fb209e47af4fcb9f96407413e8f4caacb1d8c3c14e6183c23982ab1c8252571558625d94cda99a12e23d4c2ff0f51557ea4b85870f0555762c3861caab740dc83283a320512f060b584df1781556674990651eb23f542a59442aaaf3a5c3598e9aa84303e4a105189a3123bfaaaac3a7075a4082933d2670c3154ce80290650d6641a275bc3a51d6d31560908c54aa0f0f1c1ff544384f6510a5dcd20b2a0e392a5cac6db02d6139426447b58f6a1c3a3ffccef0ffe258a5c8cb9517222ee2903c5590ac929e63b0920714f11d4e3a985ad04ea54cc04a81d8aaa7197c27392fcaaa30d3414c554fa2ee0932aa6c5df2a55552e0fd828eaa930cfc14c5547916e509aaa2c05104214a6e08b92cca32313b494d50f78eb24642450c8a112c5420684090f70d6643d2aa1c88b0e1155061a685e50d2552763b0949caa7f044c227553da3be12b29a0c409268103663b08071082e35540de80d8a34f1d2c3a291a6aa770424240553986d2071c17a552f9c8254bc8405537882e10345a649c988122722a7ec40d12e952264e8841716e12e7e31c8b9e9dcf1d2c3a294fc9cc305a4587431d9dce00dc73042f78ea61d3c17b81d929120c725b9c4eb16e5457e5998a6b0d2205142c381dd22bd52263a9810b2911501e0be9406aa6b0bcc12382f6aa67025ca9854b389764012866c5870ebe52ca855c6490591424e06283fe9c6b433484983b3074e38d2849ce4d0752434a711d0ab21260ec471155318b5a09d2866ce4121ea0eac866552f82b63c9aa96c56f072d4c4e0e39312aa53148ca9454d58e9e12b4a6a8379189954ae0fd8292aa53149430555278cf630eaa8fc74b0ea61d14a8f53558ea60a941539354a2ff1d4ca8994dd22fd5496007801101a126d64dc84091369477e02e839a870f1a3c1c391df0921548e2d68270aa43025c0ec551fa3ee08aaa8ec4830912191c33f4d9f8762367aa88c2ff2a21546e09084ed0eba057aa82c1c72a0922864509382aa3300641cd5517830246aaa8ac2ff1639544e2d6826e81df006406580eeaa231d640ee81210cbe1ea2a71c12115715356a7184aca93b530c347949c8c071d3c0ab8603284e0dd48f181f903fa0bda301c6030c0e1d3c1bc94eb23c607e417b45098e3a1a120dbc4e90242078c03884170a1253c442981b729a9053600e839a817b02f4204814caa1f07e4124550d83ce1044287550b8a5e14d430547a9828a1a443d455098bb630ea0a9c2f305e2054c113550782fa09c2981c0eb01da33ac98181a700824de2a82c1d301d9538ea7184aaa6af1d849ab5503887612a2a80c1c506cd1c963a587450e4953fe1cd9426a9f707a4a7d54fd8ce61c7aa7dc0c5084203b221fc43f078e1342a7cc1e50a1553de20380eaa9eb168c2f3541583f207f4178415f83ba48ec42a88530f4a1ebca0a815ea9e70c0c9834c4d8c0a3132a78c4e902421424919d23302b9) (ReplayFast.packedGroup 6 0x13e45d4458589fe13f427c83c71711150e27c854309f62da22a1c4ff09f20f1c5a6400599a22eb42a18ce30a8e16fc002846d1ad216146474005975a16fc002838310e916fe1d9800519c616fc2298465070620d22dfcce30a8e150c30a87012bea21244258871111a16fc28e866a97b3010c9634bad97b233446718543075a18542a38d2109de1c0468c8bf11a260ecc5d68be097b333446718543075a00141d383b31a1e34e45f284ef17b20e0a5e6c3a71a1d150e1d6854319852eb627d84fd09f2124ca2f83c7175116062308d728a87001467184fb09f2150c1eb8581185635cc6a4882b103620c442483b317ea0e0c22984f118ba06546b2847518ad1606002858108a60e0c671887508ca0ecc41a487587662fea2c0c00519c6101c2c0838310ea0ecc5e44875870621d441583b317d121d61c1881b10920ecc5fd838309f613e42788195106b4e445e6458189f613e423d846d0b0220bc62e8c271ad2351462987b990561ed60ca881b0eff2124278458189fe13ec27c8819108e16046178c23180a13c41df8093032e021c6078c19051a49f45408401253a2e2a2c0c847103213ec27c882b1a9a579c625454399c613ec27c8d7b0b0230d46c1854308f611b46308d6f032a57ac62e4543800a150a2c0c00508a6150e1c183b317fd112609087b4883b169c2a0438190662232049c4ff09f6024c2cf83c4801713f427c8b81161a0ce45d6400599c62ff4002855b19c100160058d770016324c293854309fe13f41bf838118623604144803709de1c046b6841d0f7a1f143e087730f16212c43795f50b8e171423285170832317c0538cf5000a0e3c69d441d9a7e4e7462f400b8a8613ec27e83a70766185422488350c6e0e04277837f00162fa463f8d2b1a9201646118289006e50ac20e8c4b106210b421b822d00fa03cc0698135030a50ea005c63706e213ec27e85972be2207c40d877f0f8e20c421b800b00061ee42c09567191d20d62918875106a34ccaf8880f10da38ac60f8bc9278e30aa699cbe91a924f1c6954bf18b2e57c440e85be906b3514af8880f10da38ac613416dabe205b4afa444987660e9c41a844897b311b469944498a4621d4293854306fe0e04224487597a231ec64593c7190d112630a91ff28960f1c224863917b24f14afb88751aca54fc6784bd997e254fc5ec544b872e486c5fa849317e147fe60f8d390512512a224d1ff17ea2fc42498448a3ff185402c93c52bee21d46158d65051200dc8ff841d18ae21dc44b48758e02016430a84fb09f2124c6138289006e171420e887510921f1c2798843030a021462955f79ad2124c6b948358c2a0ecc1d3852b0a52150c29184fb09fa18dc1c084ef185e323c5fd8d39051200dc02c921b083a0f2c41895f700511616229863718ba20d441687c7110e13bc2c28d7308f6316a2c2c03b0b0957de079843697fb2ff4671482b89fe13ec41555f589f613e4afa4c5d89f613f431b842e97fb150c29184fb09fa330c1d783ad07422ff46bb8d3b278a124c6b6845b0c6e10bc418880906fa00e461845858b0a200a277c4fb09fa18dc22b84ef18ba10ba277c4fb09f21c0422b84eeabeb1c0427755f3807e3022af8c4ff09f6165c1de55ef847a3502415c08d077d107627f84f90f8620ac101841d045a034c03f55ed832a10c4af5cc5d09e1579e0ca84f0886313ec27e80fb0861097e1df816d901e2112048d14f0122097c0b68770a4d71da41b151178b2e0f0a7f2d49724d612427f1c7630a193e2e33786751899176634f87548b9f173c2ec4f7b80c6579a75ac69d0d9d379e88b822a978f3f8c7f283ab1bcd0ab65e3917715020ab2758ced51d6a0eac1d18da1195e3ac26e2cdc51ef63e2aaf4c9b100e227eaaf3c577073537166e98dc50746371aaf2c07500e6267aaf1c6a509554c3e190930eabbb17fc2e495dd0559578632682c6a72f15549cb55df8032031c11485c88c9f197c036464b8c9e192c3aa46a18d421d5432784acabbb031c13955db8c8a190c3aa55d9848e020aaebc1df067a02840cf443f8dd210faaeac12f0262486267fccff03b1574e34d86990a8148763b5921d0d3219bc36755d18d3a12bc36655cf8eda4c1a929d25323594c460f19310a4bb1d8c92e55cd8eca1c7aae5c75f0836497442a8857112a21fc35a95c98e72187292ec1e724b930363378c0cab8f1a7425555c58be202d492b4fb39c0a41941d89028845f3ecc117823d046e3ceaae1c5a707a157061cb952d2b7f15cc3aa55bd87c202e41ee55bba5ae0ac4304952cab73161c56055b783f20acaadad1e9056556ce1bb837307c520462448811090555763af955c90fb179c1f143878bde1d7c2c3861d10fa220c41e83869e2b3c547954123807608148b28122870f209c1c354178ab2505c2f35245a48a40a20a6c533029956c629791dea7ab4f54815906f08ce3c0aad7c463204d56b6291852d0bcd3ece8048fb31e9556ae2318f0480bb0e5c1ce805d0fa156a681583b11c0d569e815905b08ba3c0a970c1df067a028497055a58b4a179aad1c74b0e82189aaafc75f082a557aad0cb472572209c3f2559f8176337a096c76b0c59049e0968003024d35e63b181e11af14a2e0ca81991de93c769458e969e2b3c541d18f1cab270dd4ac9559d874e3d42547cbaf17761394547559b95c2))))) (q (q (q (ReplayFast.packedGroup 6 0x5cad985e70266250c47949838ed20d0ca808e4a9287250c050891a92870dcc1bc8e951d223a2469984550e3a121c4a149018c1a14a429b837306ee1bd443e837306ee0f8c1ee85b5080e24045a8875b11e6077c4a9850d10a6222cb1f893a920323cc275895291f723ec27684eb130523ee47d84e71201590612a87feac7f0cec9c1563d83ce037cb1dd13d10ae4972b1cc37706f2511ab1bc60906ea0ddc0678404ac6b007c00b807ca1fb43f485f845b221558ce1b9837921fa42fc22e8f30ac6317f41fe52f782ee4bdab17ca6f25622d1a394c0cf0e5158b60138017027206b2b15d477116e043c09b5629860a1a7c17981c72361589e291852f0c552ffe5ff82aeac4b107c7bd5623884e0f72b10d2f519520ac2b0fc755099a5862b0ec55918a9586e0f691b0ac33192c22753a3a7460c8c3e5552587ee5492b0bc493090d58561a88188a54f13ac0f092a6ac271d9436786d50cee12cab08c5730d3a4f12b07c5b1064209d2b06c0592669582e2fe958e8b4b168c2d28754a67f051417f933eabff57fc1b356098ab252f63238684a7c3178c2e9854098ab478c2a085a9055d2b56a5e8a1a940b2b7456a8a0518aa290a863c7410ca922863ae84eb11413ec629293e09f034c3c1ad87549eff431c7d88f810a8a3dfab03c66f0cea1502b02c34b23cd4446888910cac071aa418554318ed250c21cfc5730d3a0e7a41ac76b106957ee2d495faac030a3493e55ff83920ac2afec7430e9e18b2afdca8104de025415855f99cea065477555f7a3423fc2af5c0c305612096412925cab93078426f850ca66f1054a4b885510264cdaae1c9812ba1494e2c58763082a494a99bc415266d530e0f394c2ab6f176c3b39224850f0a1c7af82851d312676adb89af00ea2672adbc07300e227e2a60c6a929814fde9fb9434aaf70fc47bd55678f3e049a954c2ff2551551e0b4833b033d4b3e20c92ceaa43551c8bd51d1a3a219fa15dc4611a69083607881f30c7203e442f8771041a0aeaa83c34d06cd53b6acf95daa597140c96554a98ffe101c076544988724dea9dac453010a4f52189c169062513de0f584f6888318dc07d93b482f705ec22084d28367455c09c40e18aaa512206dc0db03660382420d5c90d751c261aa81450f6d197632e85bb0e1120de0e6832e88d748ec235883710a5132e28688410995512e2fe841f0c5950ae05a80dc8fe3176c3f853ab8ede0d8a97ec6e70d254b961a6926aa5c707b46a752dd8ede4c1a96cc859292d4b1e7069073076240c295fd26f0c594a2e291852f0d09499e20d926723890fee3b683faa50309b404a95208417082c05a85f10ad64ac406f52718be21e0e3b1925d08361e0a44fc76324ba106c44f45b983be16e2848d09721220e9c84751ff87ba570c1f24e2ba5aa0002051c037040e4eac0514ddb83f656da6bbc69f05e535ce2a894011a8d35b60108d65802204ca69dd157198d0fbe2fb83ee9a674a2c72b81971d0d34960fa808b0ee133c624384b298af07cc6ed4c538762337a610c555184255d2624c0fb08be310e31b8434983f1dbc3134bffa74e033c7bd4bad89d6078497e4ba980e205725ccc1c706d1262634e84a4930319e433885408c0f181c3aa4835a41218b2312c64708e619f2300c17f189100160028bfc89ef0d2c5b644379a1a34142318c42883b2fc420e84d6800b20d40028407257d06260f68360800b20d421b8189000a13e420383c7183e314c1bc864708720e44249898109ee4b943768bf117fe15641ed44f7800a18045ff8d72886f062427c84fd173213ec27c84fd17520f1c27d84f909fa2ea40028407183e11bc2398d7287f70c145eb43cf97e215041e784d687f30604378832e8313315c1fc80c503120fec00284fb09ee13e42038989130e27945d8869d08322ebc2fe95db0eaa18942ac85a50a820e445d683d707f90fee27d84f903120fe406289e508a600142038419175e17f41fd85590c490fee27b800509f613e406289e508322ebc2fe95db0d564a0433e418987f60fe40e7818909ee0014aed8453086e19f425d8d76886f0fec20383c707fa0e441ba84f7000a576c229869d0eaa1bb45ff83dc87f70fe40e98453000a1d3c302860107f612b41bc864717fe2eb21fcc835080e34ec41a843719e2124c1fc8407183d33c6203950699bb13b496e919097ff15748a280150a812f36302839108052eb65d683ad17991366692939917fd10de00284fb09fa101c26c8cdd1ada18c432486471a660fe46a48d6519e2040421b882f103220ac6154d6d8e9e18042298005295235cc2ae9145002a564a66ec453000a13dc20387d10806576c1c88d7306ee15748a2801519b910761bb8559083913662038d3b1c56001420384d90c8e1d3ca7686010c0a35b42a04e2b800a35de2ae8d739a3a0eb46bb44d98e9e34cc25483f909b135b63a584071ada07341e3957b07fd35b600a874f08a6101c25583f9228a0f72624c17b005113660e681d31892136269dc3c70fa134ce25384a503a61d3c201489b85fe226a66ec3c90a8133461fe83ff0e9e317e0e984ac98af13f427c8b6098a70ff41ff874b25b1307e26884d30e964b8a5fec4ff09f22d325fac18124e100160028cdc97e31ba4376854097cb17f43e84bad9a760e846914875818a100a41ac4fb09f22da22dfc4fb09fa) (ReplayFast.packedGroup 6 0x1d0c5cc4531865607146ca832c830306042984c5783c243da53cc015003a01f24b6c3090105259e24992d692b708e411f8f3e8d7f1afc362875492a7188431195da9297155c2a48f5c928f2d6420d89ca927f1d3c3a286cc92771a6c2bc456d8ada315a48dc91300e6235a271c4e309da13a45d947779a664852378cea9214a0654788453183fa07ec378833286e70dcc70e83ab212d0dce1d283a31c4d007e00086710cf242ea00bc58b24e1000600b83731236000400f85310eee08ac498493786124b92498c309049517de3b59224817b17dc05e491b8002246c183801706e70dcc00f80812b65246e000876d0eee246c90b8b990a7d246e1298001003e005cb1b936900f923ce2ef829091cf101421348e1816e1044923950c919b028412b8e7a918336f46d2489f8e961c8a35cc3b11fcd14fe34f82f48a771d7491d453786822f5a1bac76d067e0d8a000c00106e60dd4aad43db8d220f6a294c7490e450f6e17f94f886ef1d3c25640278836186a000c4bb00da0004013837306ee176c1f1437984560932013c37506f20f6c0008377004e33449af402786ea0de41ed942712a61d84000802706e6005c20387690a76109c294853f0d72215444a85370cae121c44f8723069e04ca44fc37506ee0de43a4874b18bd1ae69c294c3118114fe3b482f906d114a629f852906ea0ddc0e381c929aa101229dc0010a76009c1b9801706ee0de43b481ed06ce472c099848722660f8a29bc6b70d721a444b643db928e0f6c00b80270266122c25c853691271da4983453786e60de424143db8002238429b8893080e254c44f88cd08360f6c4ad489f880e0dd41bb909326bd224e4a9814706e60de43b081e514f24cf432b94aa8a6f0be48f8442387463bda1edc37306ee176c1ed40018002259a1d0c341074100960f3889e800301b4012827700020dd41bc88e10eee24c421182ff2ae224da211c8e100da254c25c84f90a6e1d647cf837506ee0de4a138937028a355446688930846218c9c386db12762fd44a5442386ea17c42fb895b084624fa449c7a310a2224c99f938507661aea29bc37506f21a3c3488f16804b0dcc29d85290cfe0de400b8027004a04cc243449d860201b2068cfc91e9609ec742402581a207ac01285370eee09c429483690ede179c47340d1804a14dc3bb8271265623cc1ad88e70a7614a433f853725ee0d0437981eb0eee007c012837306ee0de42f3933b090e0f740d08621084a12e4068850303b212743aa48f391e6009429b877704e251647e5891aa8b314a429b92ad0bcd4cae29d85290cfe0dcc1bc848091e7009429b83350eee09c448d8339067a24ec479932b0e8244c2a06c5f12abd4d8e19d920e92db161c4b651fdaa86214a869c7692a0d42de14c8293067e09d2105c06f04153e7e1ab877712613e467ac8fd504f63a4a796c1d10ea93c5e49b9427128d3b1e2ab9458930b1a7c178497d8da601b21d0c1750655023e85c83a1075a434a026c08f009923ee0f885510b2e4d8c1034001aa02007c00b800100f904d62ab940c800358cc1b9837706f2034c0008f7d1f223e7c8fe8e710072023405387850f1a203c40696231a69000606996332a02009c00f8373002e0ddc1bc8081045a04d485b90bd097e3b1c47d848302660614757943b0002144c3c2880f280523ee4be963925ee23ec4c24ec786f20dcc85e8027002e114c22c81391e2d04d6a808017003e020411680d3004e0de42ab803f04061f14405837d08a611542318f2d026a0614a1d8ec6ac67009c1b9801706ee3e9c85f90e10aae00fcb1a80d31d9e0234053878d101a0df422981392c6558d6b1a9500ac8b1db48e15637803e005c0405171a2e21342b16c14908364a0ab11c51328063e9aaa2c76d06c554061ba83731c594db62ab8202a42715b4aa24f35a426430c79a845d21fd35d66ba8fe98b6a3fa29afd639004a0dcc8ff4c5f98be101299dc41f06ea0ddcb1847778eee005c0f6801f26764d9c040919ea67701b4470801f002e467c91c8065080e02044a994e7267624da916c4b3287a12b24cbd60519721db4185499383c6490a4b0c2eb045124060f593668f631ec45e248e7a24a246a43ec34d12c11dde4668901239658dc97b922d03d64d9c43e936d06e60de429d85290cfe121c08b8777003e0dcc2988017084e01f49af477783d64d9c17c85ff0ede4ab419a92250b6a18b420395011326265c3bb88e6aa03254c0f38d75129548b643e92f70a76007c01285370a6254042ff876f09ee44c413986f32bba0abc11482eb24595406b1b837306ee588a43ec1eb06c207ac69685290a6e0dcc1bb834b10f94d760f5935ca3e307ac1a791f0a6db591cb1692f703d614ec00f80250a6e14c48e596450bfe1dbc898836904e61bccaee936d055e08a40e781d72a015916b1685290a6e472c2f3963706e60ddcb225647ac5a472c0f593670a52539c29b83730a620dd41bb83e30bce17fc3b78d2d22620ab425d8e2cac5b0d2cb165645884e0f6ab21c1e707d956ce1ba9084a63f028498f4d958e820d9a450c33b114136366ca8d8d1b15540617582a89d631b74953490186e60ddc1f195011202256c2ed801f06ea23cc4b3891b12a602842758eb0aa032404ad985df12b5250e1218cee92030dcc1bb890107c6250c2f289669287183401385290a6e)) (q (ReplayFast.packedGroup 6 0x1ec648b81e7002e0cd446a80a10f6250aa14bc2972a9a255a3f0c75d0a1d0a5e14b81b1002e0cd446a88c311a2234c46381e102d2095c5a387e50fc221643fc92c30e56143a14bc1b111aa0a5c4ba892511fe095c0ef80a1168e4ac4a15429783620c3446a829711de0b6c48b80a12c5d0a5e46a81fb11f2233449041b1802e23541a58341069e06c446b892912e625e44c8825703ce2d1c3f28797234a01c447241b1802e0d041a581b1129e005c1a0834b127224f446a8fcb0fca0a5c5a34fcb8eba3f2a0d8c017066a235446888d3118e233c3ae86dd04ae2d1c3f287e110b21fe496181b10a1d3f2e42c950c920b09344824d579aae25c2284c5590a113f260bb913a994f01846534f9f89ca4b827c5cc83034d3cfe0f48f17943a069a788c0990b6609c2722c0cd0051389e0f39552899705ac0f084ca9c4b106c0f392489c3b155411e8e33272608026f6c0fb08693796a908f7b28b914ee36d84dd10c6214429d4ddb8e9e1d143674dbd83c601c4932955c9b7701140848475027120d62b795be8887110c32481148003000441a4c55800231526d2c0012c39363600096069ac700049f04d618002589a6afc0012b8526060008980883b000420e43cf80020f3a5f8c00117e118ae000862a8c0300043004d5b8002575250ec00114393566000921c9a870004ae94d33800249fa697c0011f15173e00085ce857f000415f4d178002501a57dc00115f531360008c4c99a30004981468780021a1a665c00126f1330600090ba994300048f14c838002389262fc0012411313e00091e4984b00048df4c0d800246d25f6c001226d2dde000913896e700048954029800200a22a0c0010a812db638085c4958700ec31c939694f332846e9499587ba134423695bc8f7703e431c87ba85e30bc4116959092d713548ff46d983c21b624b4c1e524a50d969aa8364867310ec19c4949807e4db2070c03701c10aee2a982ba925b152caf749278d32303248ec005189d246e0028cca9227001468b490f800a2fb2486c0051ac123d60028d5e91e7001464148e9800a3092471c0051ac523760028d4291b300146ac48c5800a34ba45fc0051ab51fd6000829b11aa48623f1c03524051cfe0f0920c8db31d745b9469583ba53c230dc1f7158514e601b93b8874307748c843658b5a45fa19cc52f29fd0cb62f794ae8657105c722431185fe3352178d4f705e207ec212830f99a23f4a178d54d122d0b6e46a8939052f095c48b4295818a1f420a4ce7b04f2399a00bc1492396005a0a4c149002e17946dd8149922e07f40fd8017241634cc62f40238046052447e425b862a096c18b416580724eba0a4c4dd11fd008e27584e5130d005e2958539002e2c9caa585e7122e07ec140401791aa07f4295853903f6005c0b2896502920a544b58297074225a401185e7123a16f419c82571fc1008e0fe81fb052e0e8446a829b0046474a14bc9650292005c0b282952a9623d4295853903f6179c48e833d1f950a560b292ad11e623d414a891c82930a5c9d5896512ae1d6c46a85f11192253c05a81e708360d8c3b6806d11ba0524188429792ca005c46a835706120a5c2f8875b119201b446e80b50d22078c16d814912721b7417881bb0e7e22bc3f187f5239e0c3c16e42f191aa17c405a81e306ae33049c5414991aa0d5c0fe81fb03020cb4195814912910b6e4b282db11de0cf4aa5891685b7235414d81fd004607ec1d091d314f10a5e4ab92ad11e623bc48b8295867a317a0b2c1fd03f20c0c17882ef0e86071c1b241498db2059427d938a80ff0c24aa2401791aa253c03f88f302920a5446b801713290a5603f88f312ae253c03f8149119223543ae81e708364a0c677937111aa02d42f881fb052e16d430d88830f2e264c47188d9035307ac968414980fe23cc13b894f11aa07ec46289111226079c2f8841b029224340d488e903d60b6c14a926885b71374968890e83531b740fd833b052a1a520a4c41b117a23540fe81ef03f60e840a48cef11d101fe4a788d50a5614e40fc81fb00fe179c14089051252231c493875d03ce106c9418cef26e223ac49181eb0a0205dc0d48b771bb101fe03f88bf05b601cc48242db85b601fc45f8073125a317a45fc8bf118901fe4a782db0eba005400e807f03fa07ec6de891b1b4a36346ed832b038a2db26edc8f70142233a6dec8d5118e02d40f38417255d36960fe81fb0742005400e807f1272246e46a81fb0672095c6f242db802a007403f88d5129e07f40fd88d71252246c0f38417226a1e3c8dd82db074225cc12b8ded168e107c4bc42db9252235c0fd89030142363212dc25b05b524b60fe81fb120a0cf419c890d074223a2479c1fb11e5235649681f903f64a4c46a4d958b121872699c91712720cdc4774a79922e24e419c896492ef1d140e4836891ab24b469988d512ee109a188d38510aa1fcc42e885109f20d5434882dd0e1224e4188886291ab24b446a94bb1191235646a890903f2034c53c824c92ef07e40fd88b891ab24b40fc81fb117224b469994bb1b4a36f46ca88d5082225da6dec1f91f55369649694bb045a07e40fd8015131e365491591b29b2b24b46998da51b2a234a6d2c92d1a66106c20989749b2b103c46848bf80e601d445f4d33819e18246ed4cd19d1e09ec7aa4c5f83f64c925ccc2f105de) (q (ReplayFast.packedGroup 6 0x1c2a58453047a24b43e2879f024e06544148c36922f2e5c3a880bb0e8e1b3c66f847b11f3293403641d78ea202ec3a386cf03ae337c5ee93e5180523461d38cde824b02ec5cb84530a0614040ca8035024a245c07d88d119c9001e49181d719be02ec5cb845317a631d463c8925192a23e46058007032a38ccab3888c924b4e64646492399be075c5e9948512430e8c63e4917972e114c07c812884732e5c241947519e5075e0eb8bb511c2140c25c81d719be2ed411c881d11c202ec5cb84530a0229345158a2f191a35fc26e958b179d08e666f8b972b3e11f411c851091c302ec5cb87470ea24f8c36741d781762e5c3a38751022e238448b81d727fe1b3a0ebc11711c2245ca3a81cb03aa02ec0178cdf172e114c0eb850303a212e46798cff01f204a41d8879f1a3e2234a458d7f0c7238ca48bcb9711ae314c68d84791acd238603280bb022e337c28187510852235cacf823911c212fc48b89212c2628b2490ccdf0a0612e4a3983ab1a6d245e5cb8c531a2a11e441348e18176567c104850104a2280246bc0bb172e1d1c28187510d9e12e424248c7901e20b42254023804613ac26e8a68915745cc40280f101f218e48b3855322e6239440482ff27cd17ce60380f3059229fa13ec27d0fdd14466468b9708fe052e5cb8453081e347a074c1d703aa072c0e888d68177052c10480e9017622aa1c5c04102650d161828133001e08a205dc0e9029602ec3f4897b19bd02ee66f814b01d208245cb80bb090a51d41a28cdf103a2ed40748b9708a633cc61688c701f206542c684c0868b3234074c14b172e072c0e885010a0a337c07482470a22015caec87e9265e02045da91ff249e10945e1819514da162c51b40e98296082466f834507162e5c470846d0756052c104834501d22e5c2298c0317e6151c31b8bcb074e2fbc1ec83d3180217cc5f548e18296082466f834507560e8c5f1438b8412567a0a5c14b071632320a5ccdf02962e5c05d8233122e11e4a458d6711c235741ec83d31afa30b46a585971a8e45d4a0148e187660e9c470438b8716052a48bc14b017608cc28189170d9212e248fc2cf0591245e2a58b9708a6502c68f48e191c22fda482c4dd147d240e2d4871d051a179a47fcaf515ee137457e48c7972e1214a3a8c59185a06544634009a22e002462148fd8aaa526247cc6370c7223e46444829972e045c01d82050f8621dc414846d185920a65cb84530a0612149f88c28829720a40a548f9a8ea31c247bc233281520a666f881d172e114c281850118de304c1198007032a130407c80fb105232f2477c5870b162912475c549007a0df2472d173007a50b2470d4851a6d235e67f8bf702b63162207d4231d8d009e2f7840f0ec649648db802691a713845b448d1a8ca33f2467c4dd16ad23262a992272921231e6bf8c8d19e611942aa803b01f218e4a0948c39616137458148bd89ce136c58b487993ba139c4f34829a8ca333a413cd4b097e359a412c02316e920762a3854b19291ec63ae8d548da31a5ca5f45b98b9a175c2a044c58ba217846a142db8ede192a0f7c24b010501ee0ad8440804729ac2728b68803b008c116801d03f2005403d8dd8830311947ad40239192008c00b81fb0302245c4b28343069e0b6c47780a11cf5060601189650bca54aa011c8c9121207bc0118957129e106c0c04023a2d2008a0f7c4070046107c46481818dea07bc0f381df030107be0f789568987028498e41ef929e23542f8955f03de01b21ddc785275d095e34e86d083df007400a830900fa543a0c0c181131d03760f380dc80971d8c30e40238096008c20b802329fa012e01188d10812234a011c023129e095c412802303de095c2dc894f03ce23542f89259187a1ec440e83ed11aa02d40258e2507562f52025c8d50776079c26f84c3098a012c537913d10ae525a025c36f03ce235405a876309f217c400b833506ae49c4a4b88e10a8a2144941802d009646ec3fb886327ee096c15043bb8776079c05a87630be2473cb1787e5237621643cb88792b92037c8e0861d005a15149fe481d929e095c011802511a91ec612b802303de16e492c894f11aa1d8c2f881b10fca220c8e791c10c3a151401287ef103a4f0a2dcc01711aa25e41a6834f0686248447c85b912dd095e0f78023129e005c46a88d111ae0d3c1a683431186231c46781e104ae2d1c96c87e483df23244a781e7004623540f782978be20fb20f7c1ef0b7a16d446a84eb016a389403281e70ec633bc94181f92a5624120f7c5bd11aa17c405a8763052e1ec495188d5016a17c40f387b10fca0a848e785b70b7616f43b184f903f2209c414879901be03740328239009207bc12688bc904f30f41d581e70ec623820f7c7fd002e0cd446a835703de00b411c93f7275e1b743c288670122096a3d8c5b70b7a079c42c8797104e4dc406f80dd005a49640469162852f005c47c834b124106c642c925c8303005c46a899111fe0d2c1a08d571249008e14b8023002e0cfc49c402391920a5c0d8801711aa1ec4492897111fe02840c0834303be50ac4c389910f2205ac01188cd8f5e575a3d8c1b111920a5c00b833503f6079c3d888eb11ee06041a188fd1aea240a3d8c1e711aa1ec446680a1285644f442b8cef11ca25bc16d962e91cb005c0c083431319233648f81811245) (ReplayFast.packedGroup 6 0x389e50c8e1f85fe2cca6f9cb3905fe287a6f4c53504e5125624a84868a17079c71387330a15379e0368b3129422d626cfc8550fe627860368a1f26a62ce243cc87909b613744f041598caa044421d81588c97192c2434d7fa5221d149834d7d9b1a376a6bac46708ca42fa6b3c8350735357635386a30a81355e30084d69a9716bc3aa4b0b96160f8a69dd233270134de36086c70ea934a67b18f6f07463d9268fcdcf1f520ec47be4d1b8b52150268ac02102b1340e1ec80ea9a030c7c04b8a8099ff0c7c0ec4cfd8e2a1c6c3aa4cfb8d861b2c3aa44a3a2f612e2030c061094533e65b98ccb013533de25c9617097533ce848958d214e0e8c84c4a31946204aa5e3ce53216a38c41d18e3a8d732f1c67986b91bd133ce1d183a51be532366a186ce86e70dcc646908e99cb3b446cf8eae92bb0d841b181c912b9337e3a0832e99b3376c3284cd18d3e1b3a4b0c0192a4515d62ba8960999f193417685a50a8132fe0ad89f2997b12bc96b4ca78e921d043674947928e2d6a652c0591ef6588264cd2f5084d32560ac81d8991b42741d88e1e99131f447bd4c8385861502640cd43104d31f63b495fe98f3126c1cc4c75883e0e5a638c47d0d0131be997927c98b3118ca054c53a2ee49f2621c829045530dea2d86d30ab2350a616d17704a530a673a86b31ced1c1e3808707203d3096029948e983b157423994bc982f272c4cf81211351304e0f48175034d302e03695151415301e7a98f5b1eae1e6c7334c03a0da412474c879b20bd300681d905497ff41547aa90511d1e351c0ca8bf797d61f125f9c60109a92fbe5f884d097c701545f145218a420b325f5c0350f3e1e2c8c64183830607621f0c42707c107fe9dd81fe97c7541403e4bdd8bbe1be25eac5551a812f4e9a7900a961709dc8928b0b23d12f2e8cb8b6c978700dc9868bb492f316a44bc4bb5806e50fa5cbc289046d055634e815496d30a242cb8d7296bb165ca0e4b179ea23f3c13d8e8a88132adc2048abe96234f7c6928784939327244e74b0ba6f651e2580d4cb15ed2bfe32682c88df32bfc20586f895ff2d3c20a8b4c899f133c7964ae996222c045748b19017a2bfa581cbf109ad2b46372818294ff419c9a28e932086418c7ac9069006e4fca3cdc0fb032a00d4463879b025508de046823693a73d847a98f5f1e763d6c7ab81f30011218645b8521a53a5192004c54d0b2e0dbc25f863710c2148440c8831001126d61e684d2822b03b46758115199510364da840d082e2b4232cc5190cb2163a251c4a313a529f67ec958f259129ceab18cee94df079403a9336949b17f420f92c482fb09ac0be8b5d055d28fe18d88b68e8f13b43a3405f80be016c0ec4a2f8226194ca174a2d806a06548b7414fa6e6053c2284a2ba3f22ffc9d34a01808218ba4f3c6e706861c8a4eed3a727a20c1c8bd47d18bfa107c3e8840129b9264617582e91252263e04b81d8931b1a7ca5c497f8dba0cec5d6497b9ec241cc11f8e0c92f30a34a634975854a54c24b9c1d9143a18ba4b8d071205e0ec41d18e0b2b1e40f24b7ce971d120ec41d18d8f2b1e3a2a16dc74f0ae60a541cd4007800e0b6a4b2c007194d20d6003883492af001c7c54953800e254a35fc0070d7d253e00395e08b4b001c2d2493d800e587a49cc0072c3124a60038f808367001c0d94925800e4a02303c0070c0d248e0038d3a8d43001c3504921800e3202325c0070c95245e00395da9207001cae048f9800e379a2ecc0070bb104ee003813a91ef001c64c46d7800e1b5a326c0070c99238600393228223001c08848d7800e320a468c00724010aa600382a88dc7001c3714829800e47da413c00718491bbe00386ee8c5f001c317481d800e455a3aac0070ea9076600381d88ea33294abc474d83d233423a3c75929c117ce09087a88a23001c653839a8a0b001c0fc87110e2e17448fb854081ef03dc0c3812a8a0716a4146826f1e224a72280d2d522e508e69db94a48147064c14280a2846f45f40ebc037276d075632082bc83a318e4168916722aa38ca0e5c63714f9052e1218c56800f001c66c41258ab2240a074d45f0af102ee00792e6800f001c5cb80e908fe567c66f80bb08a6049463a8cf70a9623da092c0e92b3e001c5cb847d19be08dc28840e9800e238428184b9000e238405d88f919bd001e00380e911ae1d4405d87470d9e075c66f8b9708a6207424e806d0d66293464a846d281634a2074c007176a075c0ad8cdf172e114cacf823701d211e42378125290a052c63c8d1b0a9603ec26081951839052e66f8b9708a61524a058920824b337c5cb845317c62f4c2a4940a81d3075c66f959f046e2ed400380bb172e114c281850501d2049468f823911d60b4440287c92426517c69b4125800e02ec074875103aa567c10482f519be522ca428d370e9a02ec3a387510daa2ed400381d70396074428083d3034e30b4413819515160bfc5394007824a567c66f800704662e5c2f98bb508fe11f40a545f381761d440ea81252b3e082417a8cdf000e08cc2a58b9708a635049d287c501e61e7c4bf8a7f0c9217ca092ccdf000e075c11e81250ea202ec3a386cf0a962e5c229940b27ca34a20ebc0bb197d049600380bb03ae521448b8bb51052340c67c8c17024a23443ce8cfb0f860f6469f8d009053245c5da8b9719be)))) (q (q (ReplayFast.packedGroup 6 0x1ffc5675227989a100a90ecca10561486674480351ded406e74b8f5d050a406a864c0391ccd43168648465218929567448ef71e9e00d411c4a33835a1ddc5298a550b1228ca90bcff5205a3c1474b87d720e548567b08e670fae3d22451c0572712030c451521184421502906c4210529400e8018e851ffe401c3cd8ef2a4173d647498285202d4826178808287d7114c1f54e71863a00d473846a78d8216944c045cf8d461a9c2e7937ea40702347e8519b860a54e232cc5470cb117ce0ee85f28a0b1784282407b88be01ea265c4df0995007e900801e809b0db40264c55a40231526d2d2011b4923e615188f881ef00d407b427d8aa209f21c3c40b070d33069008cc0989f48046274bbb8ebe2eea718c1e1233526d60bf89b482fb031c0be49e78ed2279a2dcce310b7134061468d009c6338c400e5201a976007266ec1dd19b947f63af93588883117c220409183ea02428fcc49d158147de14193f68cbb1d7c32e4d73851235ca15fc1fd057d42ee76e8eef04f6395a7eac2711f212b0e7a7902f05123a22134cedd1e0e0a2472b417982f209a23ead06720523f543ea8e928e5f40c47f78f4f15863bda178c72f05e10bbe85d81f905dd0c8e191828ea3cb0a4c18d8298a3c712e425d8f4129890ce625c8339097534cea0a8d329c3b18dc70e4269802e09a419851bfa87e0c648c151b788764ef2641cd171e8d09a61348c83065d110e340844326290b0e00b8267065e0b0c5b951b5a7a20932858cb7709513f1e03c8b7316ee04442564d618ece358431385f91b1a24fa7a3c09704e938c6aa682f08ea71d4c1494939822224e26a7d60f05252c9e3ae91fd0a190bc617892dc884b039407181d885e310941784ae99c621d5217bc76b1ac10bc617b82f1048e03aa17bc2f7049a0bc236cc33b0db10bde0f68ae906060bc617b82f115392ba6212921115d257f431482f701a6541407680bf24fa537c962960b2ab212e4256947f1fb12ba69b48425216633ac6a788d106161dac0408d6700863f62527c5ff24dd28966a190910e221d523a6c05f044d0bde21280eb0e9a2ba459381ed149e582c51285ff045a56140718fbd0972055ca7282f6944b07b411695911449062e57b806d031628226eed029283e3d62580c4b9097611c4a134ae9884a4b12527c42501d61dac31685fd05e248dc116958516023eaa3a6c74d045a42c23a6c4250c52176c1168ddd164e3764ac88fbd1f5648443a682f115ed1d363b5862d0bfa17ec90d82f10c52537c2dc8f47095e1d3457483512a2e293cac44f47870629f26eec76b246e4afa4adc6e50ea908c66ee895b1f8e08c47d44f4189721aa4ab04ee7aa4e3b9a79ac82904493b9e7738c5e91f70dbc47d4e7f89c22c4a6e5cfcd0762378256bc3ab1b95289e00b81ab035a010450e46018c02134a3cdc4590f35242656b8a3c8cfb0c9c4af43eb889a3cd213fc5590cf909e67a0827f1cfe09e4738427f84fe0a147a342f1944e0fac1788908944f1094075842503da0fac512d127144a010c66580ec944b109496292e314f90456a8281149447288c51284dd144d00063b595fd000215643675039a07241aa64ac8d1192946ce27484e7148d465e3a8935aa173006493e50b18ede0c2c98350399c0e0eac81c408fa172023c85883a72181464635285789fb73a6c7b0827b1fb541ee7448f4f04f63f32710c0171b1a1c82546c4db15190ebe710919107660ebc83d51919c220eb470c518d8d9e4e6436a4dd388f21a026e3c3b31b8d0ea61d383a91ba501ee017807aa2ff530425c456d86da15b255dcd931b860a2470d40bd95762acc5578abf017a2ada63cc96518f2076218fcca71d6a240a136c081265e234418f826ca28f3df441a9147063e14428bacdc5178e0a246cb51638762382a8abd01b1bf20ec48075155abbe09ba8a3c26f04da14b4a8c51399d2e3a241d18e8aa2573d747a883a31e9d05269928149050a09fc7a14f4d980e3b7277cd065075a40a2143c2871e9a3a1c144901c87d74da41f544239e0a108c77c4e2f890e12ea1f5ce2f084a42cca82807707d607b43b792c51a9e44ac1eb8a7ca26f578c11551358a92151481743eb87d644922b0c5610ad2159c1cd8fb687d738bc13b83eb25ba16a4123921129ba10945ed5133807a3b72895c62d1ace1d3c8479037a0ca40dc1d3904ea1ef3a0c1448ff6848315441204b9f9fe641bc5cf905a935b078c4d650bb9aba0bca003c007122e121a85ac0972685429eb0184b891cb119c472464b922e192a84ec1eb1a59426604b82728d771d7c35d4bbb8ec21d645dd4b63964a2cd45a783ef16c538eea6b8a0a951327cc879442b885613ac26e8a8899ff125ca7446ef8eaa1bbc71d4b9f973e51349d043338dd60cca492ccff124942466a186cca11f12eca6683dca07716942f34fe7a9f6486a7bec5b11ef9125625c849509753f863b386269f9f15644a986849f9715647d885e69f8b17842e88d5c9f17245c98a4d15803234527c0d17b25ad3df6190826e9ecb0284536498d8eda26327b1c05f04453b1e25c8ed29d6f520c1cd48f98392537429688f88247152c0914eb39aba1d526cbcd971f8a0ec475b4eaf92ca0e624c8c35913213ab602291469cf7124ca964e53905208a262cc55718b1365e7568eb30756365a71dc6eb0a8138c696586a50a81) (ReplayFast.packedGroup 6 0x1c470248238b6a0bc454b8abf13f6255c5608aaf0be2208a54bd1a9151b0f647d949ef8da627bc546849d133e01cc7024a8d8da6292c4f7806d13622afc4fd8761151927be36982f113dd2a36038832b1b9e0a247274a7f8d3216e252dca09153a0bec5754a53941201d454e4a4b9412127454e4a4382160b2a51dc76d17ad28ce27184e7151924e629a8a4291ef06545f548c98be217bc52d48a38ec61d6c5d248618e2e1c44759472f8dca5502363c72f2492507c8994483928e120a342d53300d91286291922884db01b4136806d15660bfc4fd43d1832e2a5a1c5c5b90bf615e2187cab5061e2afa196ca1f13e21ffc5074323832a3fd217ed281130109b618082fc846f2bdca388a08845f1d7ca4f4181869606b2087c1ad1491028e2ac85a50e22179a040d32f021e0104893813907160204ac880a3010603940c0847111ee06841b387430eda56520c0c10f224e0e2c051808301ca0104040920911a206841b3876d13dd043e041810f2b9e028c117933500aa449c021946d07b2043c04180e501c6034c203920900ca0be41e9826d27321b0c36583d106ce234419a832d070612cc29393bd0646113c3a58c3b1f92509413b848324a6060411b8a37157e27eca8d8ac4865b0d9c229846d065a0a4c1a58fb9289e060a196c0d3065a2a7492c82371e990cb6892828706ca3ee2136c0a3045e5644021946d07b2043c04180e501c61db41b3832d0aba0e0c338921d04da0a4c94090b684db028c072804328da034c13692be865b028c11783d307b229fa117c10f010612841968083021e573c04180a308421284117810f01ca1b1c1b3955b00b247548c78d67122e1c4c34245019dee115477f44cfa0523c042319062894308bc08780a30106101c904806507a24f54ae782f90907284c5ac8b3128f62d6a191c4cf127108be0878083045e0c8c196c6c92b9d0c8e0518083065a08bc893810f095e114c35580e501c6034c19183d1058a3254192850087a3043cb0d8082865b043c04195cf021e08bc25780a30106108435583d5090e218422988c9224e0394071840724121b2cb0d8c9506ce3404451929316c6162c05e4329a53a22da191c97721ee4922117c083014610841918083021e573c087869d0146020c2108329045e1b1c1e8921b0a5a120c1f1843924790ca687f822f8146020c210822f0647517caad422f8106043cae780a30106043c244848308721a7421086772b22482436386a70b4a56b4aad80e501c601648ea8ca5094220d419481d906461f2a087c10f09760cb2087d209045e043c9cc89ee821f08bc22992090106034c196846f1466255c0874a33814648241ea89571d2e3c14572906a865b48244f7410f9efe25dc8168e971ad63c148358e2b06f9042e087810b03b108be904832d008651b4519830b045e01b44ab89fb15660bfc8044a33865a5644b06920917da27be4ab9064865b0cb4229920913de255e4ab806c93df35acab7432d8912020c2da80a3241203940718421090e12e424b84930876076451d88b7288a0c946098777051e05245288a4b13de294c519832c947701b4acc921712af1634adc43d1a6660f8c2d583d091ef07ac4ab418386b20cfc0c1442da24a0c6c14340a3a06e4abc21690510146020ca828ceb1802010c9cc88f728da415c77e8fab08ca2ffa051c42d07ae028a51ac64f15f910b60418bdf03da48e467580d3255e409405183b91eaa155c7ec90511eaa3a3c21693a71dfa069c7d58195288628ecad08a34a4d71d9436750c58e3a49aa78cc99f1432106c50d43478bca0a4c14c834727b9325e78c8c9721894b4632486849c570654715495b8ed2256a6a5d50b122d16ae2d58d4aa4330d2c0d4501393622b0420d8abe8b5f16ac2d78cfa92ef486401e80391cad0f7e29690b6861f2b1436c8a3684730ffc4bb83fc8147020cac8932f224e034c675923903da295446b802b00864abc8298e8f204a40fc77e8f550a9202340519013047258041ef42399d1e02347aa830f04714abe041950519d607b463492ae91ef449c041915111ee0e2a961d45f278a181414a52bf9f7a5562958c10907154abe90486f8a06f3be4b0690369df33be482752a38eda32e28cdc76d0d3e466a948d1e505954a062d885ad1a6d49fe8f2947685fb0bf450652658d3e1692353c6c70d4d49268ce9248a4b3300c7834c979e32325c2319112a4771d946464ec3a14a3b0c0c98f289d9f3b3c0c98f309157119c455521184ca4842864d26123d21ca27a0c03f21912fb60218bed1e81443ea3c944927b93ee63aa95eb2c1d3cce8608f3308ce443a194c2750eaa0ca4212417582ea3d1a0c0cedd03023d8211bd581247608ccac082371f71494e83a8f0708ca41b2924c72f283e0df47b093e91e9148ee11b9046a4673bf42329056a1ef46741349123158645cc4048877271a43dc7a4522b80b2475287fd245268a3772665c7490e821b3252acccb17b519563a7874b0caa3132280d1250a01222622a90fe8f0f1e1c4444501aade14047448fcd01162952834c55b07053fd62a5943a95cb41743cd90468a03507c7338f611e863b7401c850127bd2b76834902908c2418a512c76514492a5667e81489487149c2f348c99eba40b48398ff50c722322477c8ef152a16345214acd94862b8c56e86d915992b3e5228adf15ca)) (q (ReplayFast.packedGroup 6 0x4b2484282c101a64c4c92085e51bea0a344509209274e37640f6833f18d225941cf4df585823ecc62b86cb2385367e7208e8898af4b242038c5721090e7e2e983d5073e365c6e286b91b3e510a1cfc51107320e7c6b3852f0de6134c249843925161b326cfcdc50aae55f42a586c92181315e16081ed262649046348c511ef64afc8cf85b505f246d46ec8abf00da255c51b8ac1158a47f462b4c9191424f42627c4b928d23fd24d3cedd283e3bda160d2c9210a178c2f2840705820a3419a85b5134e47ac6ec833f06963ac24d3d1b505820a344d3445189024abc2284105820a06b2567c69121a9228693088a0819756ec06580cf07312b367bd8dd885830b0496446eb97da0602160c6eb05823ecc3658cb88dd70b0488f81ad084e00748428fb3097612e424c8131217a28740f581aa85830b0414745318a620cc437582c8937b56a483549a7a4c2109c64888a1989e3dec291940885834b2416085e5060a0c248d98dd90b6a26f2160d2c905f216d412a85e51142367c2038df51bb2269c213801d210a3ecc18584b9072253041608d62934f2b3c8ab8bbb157e2b344d34df5a74e42126cfc8a1236a4212450c8a106120c1496a92c89143228413085e50b6a367a566d36b159a161c8fe4d9f861e255caf28e08914309842f282550b6a0934181820925b237d46cf88a10832208a96cc5b5080e455c6cfc06d24a62eec4ef833b1b3e4d3296ac42723664bd295fc34b26f93d1e1a5828f197207ac3a2911d05623d1a80ac02313a940468089019097e405272ec19703323972957d53b09114a5e6ae82c1294e392a8d9c795084e485c1ea90c29d6328dc55f8ac51d622ad26cfc9eb0db2367a7e4c73524d126f64de8b51061d38ae8d9890893bf297c4f894a114d524ee7e4893a8feb1fd415544e189c2277a5dece2b177927ae0f0850e89c327ac27089e4a4cb17c45915253965a283ca508b429bcf379c50951eb989e4e9a8dac303236922864ea89cf135222844e346b78ec21ada7a3c1ab23d63d1a924d0272062115c8155229ab4e1164ad7414f8a5e51940a74105827204140d55217884e0f543945209849a0c1c9e84bed82622fb2350c52f292a1a828d6cd4b0d0546a61ff83fd019a55fa899d1f328ce14bc58150ff89261132627d2611ef6313cad882aaa1fb3d54829823f1c0143de7ad906b047e381a86ac5870c324a5c35d50c3a74e088c937805b080942f625c8471072612b2722c8c907d92efe5dd875d0ec62efa305c60b0ea903260648e449a17016c201489f8e8a227a4d9cd0b0aaa081c9c988fc8a531d0c29449a79366269a558c5f10bde2ac2105c1e3041540de00893ac8c1720a4305409b81362dda606c5550cca081a391cc0d0e453fd6a6c84d295c74d1c5714889911243f2467c8cf16bd24ee5ac8a6509d617945af48899112118449d48899112430a569c4db09ce2dba484c90915a526163a189849f933f2427484e70bca29c27e4ca6b09da17945ba4fb98b1218627cfc589235935660bb84d298f32a4c2708a8691cf0f54473414b96e229b44ac8b79168a25540a549bda0262b0455f89b1155e17c4b2149b3937a0cec4d94ad18ab217948e8498f96ea29ac19d8b42930b1d243a78ae892c327f43ca87289277115c85e482394da2de419d8b448cdb089441486e7044a088c7b188290032006c56844c380da2bdc5759357141109262768a408487079c2614095812a263a03dc6b30a8e01ea000c249048626143b5869f0d9e192429f81d30daa071c0e6945d05e2007433692650ab2000462f85411276107c63c466d8ed61a7c36786490daa0bc400e862b0cf212ca121c66d0bbe09243b586271f3e19b413b825127560cfc65c82350c1a090a336c66d04920bc400e93ab10463e7c6ac869b19f9208e128866d232e09243b58369039217242c692c910463f3c25788c1883e02f2336c25104921dac8cb82f10c4e3e7c2fe922506d207ac4d88a9d0cda42140388ca912c22302411c8230d9d3eae38986be9f3f0bc400e85f90bf635f2727c1450f6132561c884b28b6301c40f3924727010c9e19385b084872b1455a8abf120e242c1218a368b9f407c80e870120310bd62cc8c9484933f7c128824905e2007469681c704da173c17a4e419d2e0ec46c7424984923f7c2c684b928ba09b26adc493232216e24fbc03913ed29162cc89f69473291417f8a388ddf07246ad81a6867b2a7419e8ac48af315e437749a383be268a4ccc1e703c22662715c4e517610cf619e8a36920b13ac4824dcf8ce619ec2a04c958aa250041034c1384aa2ffe55f8ac5146e1ffc55a4bed825e1a1a5e5c5511796080a2e0c5c104052c6e2c58b1a8b6316c43794beb90521d324f4cf7b13d12e9608582c880c30184202447f88fe0f8a5b1c6090e52033cada4243848638c2572c0b5248d27a6a2e839713d215cc17a49fd8c1227f255bd10d21aa393a4fec0cf056519b6501899b13da281c98f89fc8ccf382c6df82891b1d145633685150ccd29fe2de875b1f3d208e34d8a7e8b1b208c2c6919715ca0bc40368abf13f626c43b08071082e1f74720841f156d2b9632b806d157e27ec4ab8ac10ec210540f293812abe215439c92f8952f161c83249ef87b2386a411d1972b9e2a5a2c6d0050da627bc411806d0b1a393411d8fa89047208c54bc9b113f6) (q (ReplayFast.packedGroup 6 0x280a4d1c1dd13452a965528aa709ba2ab247dc56711f5252e4a58f4f0a9640b26bad5651eb910f6010843d2161352e2e88ae89a6701b45048af729422baa68dd04b20de12fc8304cf988c211548304cf395fa2bdc52486d915d9333e667903099bf42ec4d34ccf9dee3fbca108f4e971313e427e84ff17112b868298f55047a4002124ce2b04922b82659c3d9192f177c0a546079b1a350c3034179804205e413a42e1828a0b82641c985095104e6840806c81af035c828410382724e740814c79a0b6116c83746438c86428a569c3d509a5234e07d84590981233e4678ad311a62dd2235c72908d53156900921c966f0d0459b48f9868650c22d6c1cf11f10bde29982f6854f16b4153491183f6346a399c01d05e2244212dc73304b50cc63b1962c85870b0c1984bbd80f233e21a2c309068914ee27d853a800f1dbc003400988ae00225ddc1fd199d2ee620c8dbc883b156420e4a338eca388225ac4b5146631e2467c8cf16b12b4659b81ab02e62a0254ccb19162613945284a9195a23d3a545d29d0dca4bac54042c18582149c8f9496592ca2a4454c84dd151528e651c89ec813707340e9809a976f227ca7a4adf910206640cb8e5884bb022c9d791db04b907fe01b81fe95a3403c1428e88931756b449c8c5483e707cc31c898a959329fc5ab49c1943a06aa4ccc0a114d525ce57e8a4909d62bda4b5c131025e00a24b2cbbd09d6137c5db45f380da2bf45048a4915e22bac32785f2865b0cb4761492393822be2440cf0b20ee065474e4103820612b243ccadf15920bfc50148378b522ee44af48258b52257ca6e8ba517711a8e0f28998854f0a9ca6e41538a5e1a8c0a9421fa632087c3a78d328feb1d7c30b46f380de4932378d4b71331190e79390ed01f63e64760896521e915ce3ca8729218513869199050892b10049d391a888d70ff41ff805b2a3d110e2a58195299d0cb672e86f081af381c06b8e948647416c781845f20dd0b06a3381772265099e70090350756414a130c4e708d5063e43c84e082b3415c82884572099052e160814b01010536a17852f2865052e2f282c1048e0564184931502962f9c0a6828d06b64a4c6a5414d8bca05641848681029607b4160807901a64c54322853d048e3ec47a384530ab2159432b822d029a019413b85b505f2470c147874504aa57ac64182c30886008405f813314aa0764203813f031e25cc4918f0f212e3a9c1918f72831f01b4411832d24ca43320a5c2c1048e17940ac83091f623d1c9748303029a019417c818f067e3f6413b814a831f0b0412385e502b20c247d88f4725d245dc98a86470c8a190c2ac8565029a063c04784b9095a07340e381d312d64a54221418fa2ee2b4490b84b923a620dc2564159992e0b04659807701ca05641a58a2682b30b041308cb301ca038c1818267061201e42038247029a179403282770b6a0be43178cf302b20d6c25c806d031e109424b8573090e22020c7c62f00da101c2da85731102121c5dd849528d210ec3fa85a50de63cb42f49599134e20940c79279085522064408b5b0be22c820acc0e301ca01dc00b836719be320c25c84bb0e861d043a28425232205646b14267867e0a3c66f8c8304ce110a679c14d2ab5320e00b828f0b52320a66fc28f002e337a196d32d0659337e0858b7304ce0b12659ccb3030232cc160830312da05342f2806504ee0be466f833f029701b42038bbb029656643fa85871e39337e203806d0eee2eec3fa4cb3858211140a6804102664c2465c80530e8a239a64cc1a303422342130c261192f05347ec488194262cc49548b5a8ae7325c2c38b79166a286ca888a6c84c30b041238261051a4a4c64c4261858205342f28277051e098c130857319be2204047824725ea11140d6911d008204e415884710e9632cc8ff4cdfa4720c2412392f525d2019417c830313b201b40a58bbb0fea33cc78a858703263b122b9c573058125ce09a8f7507463de2491d09b215a0e8c84a45738ae61d148e18247193115ce12392f52bd6109a222c01321ad110e1b38cdf23a505360a682c12b0e48ac1ee414d888a17942b9814d05821b2425c849b010201e425d847d124633ac98a84430a7a2952491c2c10d921084250921a829b0b040408309088a0b042b984b90936124c0408079045a09dc25d8453029a2f7c37c8922829b016407280e30842121c0a689728ae70b044b68445058215cc040822d04ee12ec229892319ef522420c8415139d315e7ad81352055248e81281351ea915ce1608059088a01f4020801322ee0074040824700ca0be420385e30ba60f542b986c90972124c24d842707ee0e4425d8d6317de1924a608f470c96060c3ab87770feb27c4535937714bd15ce160896d05820164222807d008233da241c2630fe9111677c84450582020424185e50842486c18484a0888b120c160892319d6020403c8be303da2f6c5ef839f017e486c0a68b730ae612a422291fe924710840a682c101c603940408923091212049588afb257d248e1608081045a248c0c0893b1e62442c7d390bf1aea103a241c2c101020c2416080590bca120c2ac807d00824742241c2c101020164032827705f201f4020830318ae49142414c5788a63772332c9572add15be2b793c48403199410049658a9638a21cfcc691d5d0b067d98c570d96) (ReplayFast.packedGroup 6 0x1b457b80ff15e54436a718a3688931b740ee816909da112268acd15012915fe31b857ea1db196ca7750d7811e486cab450d5a5ae4c9c68550cd930a1292861c6150b8943060ab8c90a17b11e405650bb88e247ca858c04508f649d2857c71d1f953f96017823f18413e660898653092611b48f74e4f8ab25694a7a8d371f9538a602091429acb4b7c2b54d55a2ca049a699c247010133e60ca85948a2f351c6b987bf0a2e4fba63cc059095e4b0c03e4bf595d62bf457b89bf1c9e2822564c5a929a529ce36e833b254d292ea2e93a72a4126d6650953092c31c847f045c18aa21702159c2b30e5123be85a81a6911301d45044807900e0df218cc31902c91c7e9248cf918f11abe12580808d1f329c38f45f393d2509a2cac037279639322b6c0370062363a240d30f054e1d52228c22d0102465a0c5c6c9264103fe50481e50ec21a3c0a3845115f203fc20a8fe5247e0eaca4e40ff88a22be420a845115f21aac5258a0905fe2baca738ae70be20d5c17c81470d1e122c0f2876109f24e140c58fe510a2215c21491bb10c644f443f80ff137e07b41b0889315fa4e1c29d8aed15ea0d045fa8a49077229cc1e38aee81ff18fc2f8835703ca470405a9271239e037c06e82a10b2a42bc2a2808b00d603fc2b644518ec22824355814705e226fc27c8a09082e01c49b58d3b1aaa08dc17c8a4b29ce42745738a4906ae02d49b743458ede4892030c1d300c10ab620385230a4e15642ad85d72176332c8588e2907aa109c3048729055a122495784810be64a7c1a28451093e498413589288be749846b28a80868b12240678609253e11441c993090912045c95782b104120d1417c920b0d5e0c0c69942ad9c520f5466585d70ab642c421385e121761564293852311120ab494f844f088a3eca156c60906a223bc1818309010a0ab42f948ef8c1223bc4b085732bf523be4c68085010623ba444c889159226d4376926095932bc45af8b5b13962b245324ce582921ddc52445f3891233942f94e298bc2156c66590b1217615642918e2906060c247cc84890be6482c7c890631d26140c0c780a109693e6605d930906f138a60418fb28eb301b45048af915ce2ee44df427984f21d620cdc1df0142066a53ac2ff14e920964128325106d332e2ac90a91f321db42ac8ccb127e1d5434e93690102156c2918e291c593e662ac855b0bae42ec0f690bd06063e6285ec30b027a038c500848900da2b74832858716b542ee85d84210ab63ecc8c7955a95f72bec04050bb8bae156c2ac85270a4a0f5485d90c103d62cdc21390bd039a05dc0b89099218612242278889218f3e4457850c3a61242b402c84512532101285ec8d1217943060e781c900a642f698481a6a177156c7d950b18ab242a2856c041227d168602080810b42092a854c6d30d09426e129858c8eb306b43ac8a48a12f46849bd930a83970dc40e54feda00e3bcc7428ffb1fda1f5c80650958eba1ec4840c1bd262d28c631c80f9146141de0a39310a0b702042c64bb9816a17c45dc500f810a3c027fac3ab18793ef604080ea9f5311c49ce4f9981023eca7bcc471010937a616282c7004237a27bac28d01f908062aa82009ee7119c2074f4785e21be2799d031026a3d8263ec34d18f92426a9491ac849309244844f2d81061632728c2f113611fa67ac9029007e3ecc02087e901023ef44a487c52ab63be43c5805900fa034c07280e32ab2207474981fb25822dca4a7c75505ce253a726c0370405131e304828d098e388e1a19512898f16a43e880fc878b16742638ded229a0f12685d3d11a1608aa6f0c3d50ae5337e66f907b1a3f103c90a8f5a947b0e4425549ab84f63782477c489035a1d644778f331c9a284c4d5806f14791abe4ce90791c9a394455389f9155626bc35792cc99cb388c67282851a3d3c9e7338d8f047e3a5a78ac99d13fa3822789c49b09713c3e7ad906d208a2e5c74a4e419c820932785c743218d3b460758407060609341048d329d9f458c8174ec588f60f8a755c34b05312c263aa82eb18852c1e583858716111d663ac934b1d9d1d667898eab032a42a22f9c06d0be61d6457e4ec38e724bfa09ec13d01d5352e38d87151a953b061d59034827b04f412684211c833dec842413d87b204f26a7d10d1c823b42192c2e5064a076209ec30303da4d9c12682091a9e039c2d6912500da0bc45758af9027a28226a7c30303da0934920919f01ce0a6402f8d4f06b6310a758c7012ae93abe535812114311c1e93b95ad16051c0e382870720e91936836870320dd0c9e32683270ea938ae7158ef69d4f00b401a8dac9d3b124c84242118ad20842390c7450e961c8272ec5512512351a720ce411f51396641a839c9c832e5c8714d4f817e353a1a3c5e5068e0f8a681c08d222d295e681814a94a3294427484e714ad294658c84ed14a10c9604b83251bd2290a58dc9850959042e0858b1a9c573c141d88dac9c5310841cb4ba5906e03f258dcba52a162bfa4fed19326362c6a35ccdc50d7209ec6cb42b3a5ae0acc4fe952c81471d243a080a287df2bbc5798aeb07de2b9a1b9cdc51b2e0a141b94b7fa8fa2be253acb7f14ea13945be424184823d7c2a28f5c8ddb4dec8f482730dda1342710d241233e3d8a6fac3d9052537769a48a989b7b183ca354aada2822ab2378c6f1296e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1acc6998ef28e070dc438148618aa22d7241bc1cf229920960fd89b48567033c15940618e9e0182183c307010120761a192fc8d4b1a9451e47df83c2268a074c2f101d10cc60f3833083070d2c0c1475383d62b42350c53d252d1a1e8da82528c872a54892453b8eba14ea242c0171381111e9e886a0887b07ec90843ed9b1a57321d4c6772b990afe178829901d20a3a13aca7324b61ffa135c09504e1084e19f875282f3011423a922e82c30f64842414b87ae3f6209fca79027e0ea46e3413f95ae3e12086c6d3027103a6074816101fa052c0868b650e2a1c6c0408077027e10841ec8d672ab50586074810d1996053e2ad8ef88297043454680ea81d30a3407480eb19660622074c28d04d6020403b80790bc60a34086814f0b5207ec675950501d23574a9a82bf116e45ac0b0814b242a1b4c109813925ae4f748498f4682c30e0c9be8ba7090903a6a8280810bc60a34086814f0b52058490a838300f207ec52a91c317ce48e43a187410e8a10f4074817882c334cc040928d00ae1b4c09c8f47018a0584a8f93d110e905860fd91ff19820a9434390d5088e320a09fc5a916ca0d0c91c826e821b04341f6813f1a66224a09fc27507da0394040807707b2043409f80c3029e57ac90a96210e9e1d2c2f0882502c22a0489994e7004233fc68a43eda33e04fa172c493019509d691c813e821b04fc91c810d051a09ae1ec814b0311043608680fd0ab604fc06192c91fb22f7c6524175881e4092086c13f018610840868ca5233d043607e855b027e030c0a781fb02ea09ac842808101ca345c5b9816103b2043440e8487287905d613a82f902ea585213ac0fd0ab604fc0ba814f210a3ff404080e5048e57ac3a7874502c20d441b3416181ca030c0fd826b1a2e2dcc7e38425021a2074678413f82ea16a412a85b505ca09d407e95ad04e2257c788855b0032025c1ee929d080e10841cd83ed05f2190c032939501ca109409f9599085627cca408a9902c229ec54988c914ba31043ef8b4682c307740b087a710fe18642c3936712c9190e07e855b21090fb62d4827504e2006417295ad1e2203f42ad83dd12be4a7404b8021127205d40a78d6d07da1094357822b02ae4bec25943ed83da2b22161caaf146e27ec5608abf0be207741f6427584ea0a340c4427582960f647de9369051a09d43a091c284eb052c17285a907b203ac7de807702ea0a3458c8065251a33ac1eb82f903f609d419782c3057e358c9008f47065a29c44f88a5f29a229aa13ac1fb04ea008452a42e58bca0b9210dd1190a82086c1644607865a2dec524434795be220475081931e190b960a7826393ce257a0f4c9851a8612e20bad1cb0b5216d40ba8263051a3dd485a855b01864614061913b11c2045c0f481d9027e07ec03288d111ae454404c822d239a101c172845308e235649b394e7068e01b45b88b331c4e2b3a1a3cbbf226e34ec50b42e591c2331a131c17503d216a499880c303d207ec8c2826301022dcc40e933882eb16a40ba937d051a0d044af414f85ca053a16dc1fb26f64f74300414f8ab2053c07e8607010201dc092921507ae4e3c1ec9399250a34442299505068e4b0c16d84a8868f424c7a3864285cb04943038081048e06220edc07703d2289a0a7c607024a15642d481fb0e2e053c2a08dcf0c920e0c0ed820929da0a941a38ba483b7181c2ac81fb0b52053c6e783830a8219246c6808100ee049490a88370186588425d955a829f17942ac852f0e2e1c4441488250c0e04942d481fb03b620d45d2827112be3c44a6e802125d647b435790ab222e4c847e2886105ca319407284531ada423c6268f47029e190a303c607024a15645b280fc8c0f181c0928188904b030c62a4607996603aa0edc67703f615643b285a90e22181c6c68829242e350c33785b5174a09c44af8f1129ba1d5441a8a8b2a7e008481b91ed1a5e42aca139613104a0c1c36481db1f7a37643bb8407140a391452052178ab216a49c79215174a09c4010932f21560c1c357521582961aba3a6c1ed010237648cf92410e9948266268294a38f3dec3575065818633027f2c0df238e012a302c45f1fc90e561ca904f20ca0ecc70243958c0a0ff41ca8295195e0f72900c60507fa0a5490492010105482630283fd072212e414a8395242a18a490452158bbe32bc0a5520999ee413a900c577049547fe97a8577264d3976144813496bb02346a38b5d0b2e0a242ca84e51cb947ae1168080962f41ec6ba83a3162d29f631685fd14f9476eafc8fac99cb06b467251b3a04a103c7aa5137a056103c7ad4a7592ca29d44f949c9aa6e27225ddc1cf0392069a547d17b177651724eec55900c615dc1ce8499073607e436285a50a82191432492cb0c122772056c47d015910ae2158a8e8e0707dc9f6464da7a244da2e7c5cf0e06193282cc02516b140a6814845520b146b69b281349fcf11ec25d4e7f9eb63a54144906c963311ec0424103a35a11ec1c18523287a040c25948bd917a39fc58c410380823f9c08151ad888a4e6a8d4cb7105e2273a5cec0391739464e0cb909988c61b3601e9418834b42640d246998ed61b3434d869926fe175c4885191811a4ec28c7c0cb264d45961fe82a707fd458e945921ea29b07344925141849e1632899c5a9012a09ca09ec13d04a5445e41280fc81ff) (ReplayFast.packedGroup 6 0x38611982c119c605e407083d3032e045c295419782f203841e98d4d0962312c23a81971a9114ae63f8d4d189657d46ca8d3e896305e411982c119c612c46a28c5d105e211cafa8d4c89630f4c07043bd89fe13e45c484391709038611982c119c631dc0708d1909de3482070cd210e0257d4426884910961f1c438888d01c2501447e8d05196a28fc67341798466338c160854d0e7a13fc0da81c10e62165ca1c881f101e1e343e3886d02f231dc1448bb51a8e495c2e1417989fe50e440d88492bea20c462e8d69191e13fca1c881f0f8e1e3401b82891a7e4f0462d818502f10e96a1c93c9103d08ce1198cd684bf34e41d18d808467114c67182c10a9a13fc380846108ae119411981971a320f4c643825f1a8908ce23087010a9a13fc68e83d31916097c6a441978582338c380854d09fe08cc0cb83bd18720f4c1d243bd89fe0f4c9c8852719ea31ec12f8d2a832f021c687819707c508ce380854d19860f4c27f823318720e96625825f8512452a119c0452722149c29590bb092e31b427f80370512452c6a88233193e097c1d58be884bf38a402b93fb143a1092049c08d09fe13ec12f80928583021c670419789260fc45c4410985122e32043ce450582338c6c68197077a306c0438c451a4220ac40d88310212346422b8c5c8213244c238810901e2343c69183ab17c103c62388cf5092603c429785350a4e14f41cb83f5190212c2160c3bd032e377c671855318222054229845b08c221146b48109074a34e467a84930a5e14f41ce82c111690e961d28cc717f50ef60cb8e4519c634742a98581102a30aa0cbc0871c8a377c6c68ce31846344c6258d4d09f613e415d8461100a2024416884918ba13c46a28185032e34ac1d28be91c52371a0cbcd3508c20aec402882d18ba351437a88dd1a9203c667a84930a5e31d449c40879c8a377c6c68ce309f613e404380f11a26119c3bf40f199c636346ef8e45010e3b0c2a38e511dda3b0c2a380871ca21ed2049c4fb09f2579a043c4ff09f613e460d8c2308ce45cc6178805101203c4407884901260efc1de84f1181e021c2c8819704e63064186831b23f63052761cc311dde13ec27c8ec31a261dfe8b98d4d0efe2022777c4671ddb11946904ec38f6a154c40a47b589f613e441587b51a411dfe0ca877e9ca3119c40a4e459bbe338c1ec8e448f7313ec27c8be90f722fea722c55b11d2237447a84fb09f220ac40d88311092391448e84652bcd39169c8847508a6317446c4ddf87aa246a69ac4fb09f20aec2309576902b20ac40a8d349b8f154c01c837d100a203c4158d4897c3331c5f04d8d9b1a338a6cac7c71099363613b891b18da0f6466b8ddf19852116230846718b50d2642284f08467159c27f84fd046601441018349071d35760388b4725760572698c08b24052f6eae7826c8bab01c40f1885510ae1e9489e92f08b9717542e58a2496bb0be4b02474f9afa3202155c5b5090506ce59081ed018606cc15581ed01864da404080e689034a7425a405f80be394a0d9c1b30082039a155d19f19fe34c434082ab097642a2155c1ed11aa0aac69984810e9d0aae061919f09762d7469982ab01d24d145784b5d81862f6c203808129ce4c1c3a295eb0412379a3a7c08100ee030c1788d3325ea57acb10806d0e9e3f1c5ae4d3198a2472c3968893018607b407380c31a6612ec15580e9268933fe25d8f0099e307945644ced8636253a5d0cf5920ce3a4c831886120850c8e1918ba11dfe115c7844cdf9d662bfa665cf671ed612fc7b64ca5a8ae092a18ac1690629320e04a930e97430c8c22c846520c12e6e32b8726896b12d469884e3174213ac5cd4aa3ab4e44da545c4eb03c233bc8dc9546870f2a8c5548aa1070e2aaa231c46315152f7e23c92b48eb3337c3ac4ba7a2ee42125bdc08121092d960e9953c96bb2d6c5aa838716952d1e0f192b695bf0f1c3944ad79ada09ca564d55f0b0e1054761448180221202241c8510fee2b22240c0210905031e3b785ff0b9257fc063848095a312bc34e9254959f0c0c9724ac9a30e258a087c2870eee043a492c0f921310ac61b282b112492a6611680811bb121a61458868952b317c3284a93a64e3c448b24a8b88c23c224b0c5dd12c129e631b845f01f650a2539c08325912976257898894ab0eac81e4a418aa2152c8384a3d816a0372513c92d0f8621dc35984650e021452502c6b31e1126ee3e188770afd268e9c8852719e923960818b1890d71a4435b43198a9e0a0c18c94108ff3191c67a46f789264fd235ed2412275164e23986bc85bf1b246e9420d93e228dc03789a883bb0d543488864830f39444dd408988ce00f41b5863901f2268c67688e50d9a1bf437b8805101207740c380f110ee459c8fd938d028a258c34887fb0ffa1fe43f981c310d60b7c0448593041927060e39560936b065c0c98ed693471534335922319d90a862f882a091a31d7c6ca48c988a64efc8c44875892a2762077c0811b59002676e91eb1e0a4e64784855528fe3bfc31b83831e06114c72b8037040a30843de87c30e021c1441688771e0e3bd433483d710ea3bec00494a31de1002677685690aaa18dc02180091e0e0f5c77d87790b3e3bbc074831b12f20a34077807c801307c438080091a8e0a2477d87c107a621bc8618efc910351fc29193c690eb)) (q (ReplayFast.packedGroup 6 0x477221cc00522a510de0028708886300149b7441d800a4e1a1e6c00525b5070e00281c2877b00143c043a5800a1eda160c005115d0ace002886685530014431427f8e321c4c3aa425f8d5e450211fc7650d1d08ce2ed95091fc10706235824c837f0fc484241bb85522faa0dad19122b1066620d8fb8832f48a428095a682f34d1407f417187c647a489240ed81da03147a341538bfe054c937800082a3159c7db4109844a0002070c76b0d821694364855905e200743378c5f1449024e23786f6810f056c07d84592749002e7c08c90800b150c27c84fb001603845438c11123613fc5c58109000a10844f280a116260dec1f185e509c6335a002c4fb09f2002c0708a8709fe2e2c0a8891b0212304439e81b503821cc4210841f13ca2ebc0509257026a0014043819518710016084800b09f613e40708a871822246c27f8b8b0842279405081b503821cf4398841f175e495c09a8151000a30e2043c91b09f613e427f800b17160fc412f8108800b13ec27c80e100162a1c6088193032a021c39b8731012605c42da80051a1a21ec38e888b0e1e2eca0b8c10906f60f8a002c4fb09f203840058a8709fe2e2c48d8c11021200e4002873d036a07043988421083e27945d780a124ae185c09a823318fd024e0848c110a9220546a6400b832e246c084837b010e05e413b8093253e0f1c21083e3003a1564051870725d613440e78a810c8e3134202816d001610e424f94170eda40ea005c2770e6e06ec27e84f91702002c4f18bab05664bcc595416d8ab21c5c2e888350a81024e0bc827701c2246c60884ff09f229ec510809307aa0f340b6828303320ef43768cb0812713fc27c817901c229ec510817104ee04241bd80870cae1cdc0dd873107c6024c051871d09a22e4c66e83bc833305440908c3e82f305e448d84ff09f210845a6417981c2246c084837b010e13f427c8427078e0f8c2ac817914922c34051817109a2024c32384390e3a09fc2f3869d0eda16920bcc91b084e04241bd83c707c6179464b80870332114c22881788333506cb04864509a105e60a88109182204d423a8c3881270544084837b1822342477a8437012634320b8c1511822064c0cc8c5a82db05446088c61032a360a070c91b1822042401c8087030a2ff4210841f003a05b42ac83d502e205dc383827701c233220b8c08702da054448d81ad0e3a0cd42da8bfd083e195c002873d0e6e13ec39884f9175e2ecc38588a9030221fc6208b1282db246c5fe8421083e0544084837b09f61cc427c89db07c60fc41e3823f175e27940b695c7198a2ec45be8587113628a20b6c4fb12362ff427c83c7083e2ebc11f83f107e605444ed80870cae001439e873b0e6205b40b881791762161c35a927b113105e634e86c5095e24f4256416d82a207ac0d34151837e0e940a8810906f6021c32382c123e62ff448d8421003a0214323817707c615640bc841d223e44741c8816c874b05440df82c102120dec043944709a20f8c322941a858306fc0a8891b02120dec043847708fa134426987490e8207140e692551712107c23f80a3192e0da20dfc4fb09f228a427f8b8b022e246c00281b5037e07042108d5d13c905465fe823f1236021c27d84f907e205441e38cab284e2df20a8c08702a20f1c655415192360fc411f811705820f1c48d83f1047e0e94043873d09f606d40e0873109f2261c210841f079602b44f28baf24ae2b64a1e84ad039a071c0a888d704a50b06043865709f606d439884f9094a26242538749039a135416043a5822e246c043865709f606d439884f908ee11f411f916b17fa0fc452e84a5094e1d240e684d516fa0b065d887a9145108fe2c285be832f246c20f8bfc82f311dc3238508821330440438cc3250a1574084891d121a05e49c79145121e23cc00983ab117e08fc46286f711b223d422c819509f613e404984f111ba21341eb87c71a8e238a0bcc08709f613e4229847311ea57b446c4109810e4a141e983d902f204249c78d1108a6065c27d84f91a9a312caf68d44832f20ac40d8831187e024c2188d688213021c9428109189631840cb8c3882130b043dc83a5021211d6647809318fd0e966c180931aa5042627d84f9032e04246a687c5032a212c27842c1810e1574229914500260b046a68c8f032e360a160c453010e116416084750c8e47bc2588493074a0eac26c819717d112c66a481971af511d66a281971add0e9669e81971a550b060438bd11916321c1d5864723de124c63d41799aa2361c0cb8c9282db0f3c626852d0d4a101458d846f0976133435f40e1905645849e0408781c230bc07083a5180a021c61a82c102f2338c232816d07a6308a1d2c0e1074a309c0438c3519c613bc61743a5858203840438c3502f2338c27d84f918120e945e483d3185e308c38095f11856206c7148849030a13ca1d2c0e1058205e46188087186a0f4c61195f1103e1f1c5e742c181c2306c67180e1185e1184af98ce30aa603840438c35185e201cafa4233a92657c20bcc8e901c3021c67180e111c623d4479828902f22474232819517ee34fa0bcc8bf0e0234d4489817911b211d411989a3118908ce0bc88d90e0234d44898475275224341d5890e832f13fc1d2417989de23d2070c23301c2338c16080390a9a0df440488492bea20343e3917d191d) (ReplayFast.packedGroup 6 0x75c6a345119d423a7c75282c71cd1142682690571eaa0b1c77e407b9e52420c8778e4321f201ec87d4501803647ba27fc87728c2198a27ec0a30e2e245c0b644fb917a230c58244f9820602121fccf61283e40c20e6c76b0bfe48940e682f1003a1dac91283f90b9a30da1fcc3f90ed64894178801d0bae1a9c2e6909087f317fc09682f1003a1dac912852d07b230dc4b68fb2839b1734178801d039a04b43b585d71f9e42421b9c1cf0ddd0b2e0f38fe4850302d406f9263257109c62a882890b2908a607d82ca836b06d48068d1107a6400a0dac65707b22f4c1e983d9201a3bcc0da8ea320fe00d4845819527821e2c3e288431ee106d6806854d1de63a148038fff006a065438081b4844b53ac177421b810a3c22105c0812ad107362e58d6082fb1054a4b405f80be2a620b0d5231251017e02f822d0f2a0204ab9405f80be05f4116876d08a20d6410581cd19f6182404087951c420582105c4f9239619b20e6c1cf039a1d2c64182ae80bf08b40be845106b202043ca8f631c42017c8648161845a02043b6816080bf05f42288359045a1db402f80811ec638843ca8161939243f42138161244905f6aa2822d15321e54040817d0d9255ca0bed545045a2a643ca817d05f21db41b381ed039244bc040897b0452086c3138225084e101c116879521920a1c4df8aeb14122b9c1058af8843708b454c8795219e293c93787210502432457e89bf15d62bdc5048cf313b21bf410d4229845a2a640be876d225e08a43a590cf1ca602ec67242298eda55141168a990f2a0be41b381ed03920204112822917ea0f641b942299bc251ba112c40309fd05f63b68367038a08b454c817d044a088c2968019003609c4298417d845a2a643b6836703da0714897808102fa13f4114801b0a6255ac57f83f91c9613ea27eca990eda1a6c2b8882923461b9c27e44ff825a276487e44fd8eda0d9c0f6912f045a020427dd0f7045a02044f98ddd202a01bc6fc8dbf050a363a02fc5730686017c93084f9844a3d8c9d18f3480bf16cc85a832100bd13ce1128a98807f00e4019803f1b15031e06388b889df4c1c21344a7a0ea1acc838432fa7f6092a171c24b27f6094a131c2f92139086e0379376829b17842e8874e812f28dc54e89b115822b1453f8abc804349f400c85a904de1b9c01084a71532472c0748a3713622a741ec91770142367a010d27d004203a46164021a4fa006407480110b52025c1ec807d004209bc38d814d0dce0b8c58491f52109025e010871b029a03a42d4927d04de1b9c00c862116120b8a010c5a924fa025c13786e7065e086c0a680e924fa0084293942f05c5086e074927d004216a413786e7012e0cbc00c814d03f6086c171414da4fa16a4010826f003213bc4c1814d04c513be1568c6f0b5249f4010826f0dce07ec4c1876919be18841ec91f51c59098e07485a904de1b9c0fd82630d921c742ac871706163acc3508c4d28dd0b8eaa7927c820f041c17144ed88ae2c52272cdbf0cce363c07489aa82cb00e42a787c50f821e2c405886f02ca216c27687ee89c7214442b87f7227a0c5c0dc80de89b310848e340a781a634c405344d5892e12ca269d10d13f512963678ca70d3e3cd224fcca90c4d10968aa827287c3014c20243a981861592118c1cd038e074c1188510870f1c042e043818c9612ea180c7c30a3a1dea176d027081e3d5a163c03b058d0b9e1c08ba28597231c3c293c0858f2f543e2879f0f7a20b46108c4909ca45ba099c04126123264099427d9ff63d2c8068f731de5097e03692531c4e277c3ff8df28463107c5f241fd937e4dac57b41dd937e2bdc57381e715ca530a0c5c08d0b2a4f0428993f8826f106c3b0806f06024204996411383fa109407180e51a2e290a062d17904f9030e06186750e321c4c1f085d902261c740c58ed303161c7406186750e321c4c1f085d90226472c1d480c48227192418d8a8500422092062c2930e5a403a061c3e1018609fc17682e70316097a061c11303161c6438e87130c9207f406182c7018a3134481955a818b1c74163818b0c92511433d844d026e031432482cb0042127c1f140c586360c34226906320521f52061c11303161c6417886490e3a1c4c0ee80c3018a19ec1a181fd189a0b2c010801b224e20942538231069a3b1c1c340c581861c6417886491212031425240c38c92030c252c1ed0686290a0eec71929e5044e0c5916b0c92044c994418b83ba1c64252855d08f2062c98344a583ba0bc41f087190e3a1c4c32483e508420f8c25286750d3e176436496130c0616ac305945c894b1c641f0864903fa12e425d86a918ca19ec13f85ab2b25077638e81dd0cf619d425d41dd858e0f941f187190e2619240fe83e1094a077426985d883bb07f432487130e320b1c1f183e1094a0f940ee84d398be109a0eec1dd07c30d0c9d942c78c920d0c165801317be19241a182c707c209fc38c8713129e0bb412fc34d04bd0f86269864906860b2c010962b07c1134e324855d0e3207f431543e18aba07f46268cad07c112c60ca8efc895b37ec09a8dbe894f20a411344a5989a0f24759449f8c9207f44528cad0aba313223fc2f1003a317a23ec29b11aa328223bc24b04a6015c62141dd89721aa413f4005800a077223ac00510c90226002808888e700146de446b800a))) (q (q (ReplayFast.packedGroup 6 0xdac0f980bf157e162c03a8e088807042c05f8c5116e90dae05f82f116e10aae1a582be83e7286405fc10b18a20bc417c82ab177e07cc0368a1b143e10542c38be7057e284419f80bf0bde283c18186dd000a283205fc08113f643f40d78cb3233e1d3405f83de83e707940858c5105e20aac5df82f917ce0afc19f835b069601b437c81f32702161c8fe92ff0b6a1a24348829303760c0c52f8b2d09062ce20ddc255057e0d2c19f8c5103da02045ff81af262649048cf8dd9017e583c0dd40ed880e03b2155c10b2c8a0cfc951830526d2314417882ab1436287c4f88a0f082a09d2155c1e503e605f442a87a505560dac20184830b6a1b62201cac5171e2ce21b5ca5f171e28da155cab5171e2cb20f9ca6d168a2de436c82ab1c61042e08581f326d20c1402f8a9c83e707cc040830300ca042c1788af915ee105411b41f382160be41b58ed103e50dae178822d13fa22247044365946a2bc20f9c2f1154e27e45558cf11551042e0f98081021603a413b81ed05e20a1c9899241233e0d6c641836518d2451c6b5895719f655ca0f9c1ed03e603b401741f383da09dc08581f3060609342d680e6856336fc1d58f5083e707cc184810b01d207ec13b81ed1a6601dc03c80e308420a1c2b082b106d64d1425c84bb1e26125c5bb845301323b141f182cd13a60a2492c436b884203a49a284b92732125c58541f3821603a46b5410ba24a042c075810b07b241ec27283b11ae9042e13b81ed05e20204699822d00ee0c0c184929302920d6c20180e3084244946ba810b215e0f641ea85611fb6252c83d8f4106d6034caac84bb08a6103c1be8f3b1e863d247a981f31009100e01781ed01d90ffe9d3926f08050e3e4ec802e84530e3c114847b202d0f866528082845308a408743cb8856161c4b2432d8aa2145a114c22907960f5c1ec8043184a0afc03e4295984a2f8c03e829521264824a81856e84530f2c2ef86f907c20e3c1e5845307b20f5c13b847b08da0ffc77a90a51d52427c19690a1006a08a21ffcbdd07970f641c7901708f60ffc22686f9079511361ff838f202e11ec23683d707b2010c17890b30796265480889d687ff405c9cc855b07fe17f45db43ff87ae0f649068bd907f90f861ec90a2879706b4303438f80860f841c7938f1dea02e4393901f079640621f0c043017240721e5c70108ca2d7a1c7c0850102076c021913e85eb26ec5ea426780b20f820eec1dd00d905ee21383cb080905d60bd917082b308b404090fc805f00bc82740338aba164a017c02f02b205d427082f50066024c0098bdf2ad905d617a8266805f00bc77e8159871e01147d48032805f0bd470090531d8205d47f880330926414c17a8e01005e056c8008f5502b2152c43b956d08da12dc35586c9271a415a0bac03309260bd4226846d2ad900be17a8e01005e00cc0ac879d025203e47f890532ada0eac23690ff206905663e182f508b63802019c2f502b200cc82b847908a643f48d9403382b20bd40198f55071e11ec1ff8efc8067413431b815908a61ef43e1882d006611ec77e905101f62e8c219903f09160f5c27f905480671f14405815908a60bd470090250066154c1be4159a09a05d482b8f550aaa056477e84b10f7a1f0c416887714f112c60ac8efd1eaa05d482b82f507ff43f45ea415985ea38047aa9053179e414c17a8e010f7a4d84416904d02ea0bd487e8e011eaa00c482b90b11fe241440ac94a3184240fc38083d720a905d628483ff1dfa05d4942902487ff0ffc258904c8a130ffc82680ad1dfa12c622c905087ff0bd487e83ff1dfa4a141c7445ba0a62f3c7aa43ffa09a414c7aa854b07fe533a1c7d56d05eb47ac17a91b305ea40942ab845b1dfa114c23390570d9212dc22d8efd05ea409422e904d09263f6217ac45b273213842ab91eb08b63bf47aa939920ae2f543e0886f0f7a1f243b990530a9600ec6998fbb0ad21424a3f846d1102156c81a905500a2484ca2a82cf180212c435584b709160e3c2c382f523065682284d1eb08b64e6428490508aaf155c9cc90571eaa155422d8efd2002414c49686b30f8621dc2bf904d28fe156c82a8a2720a1116e020859120ae239481285ab08b63ea482645ab9eaa02044729025045a103a2c8c0ad17be155e81281759eaa155c1bd8ae102ea164435780571fb24c242bb8f7b1e72034c7478ceb288652c47e980e9180246b22c8c37b259105d657081751df912c640187c310ee4e342bf95f720990ffe08b84b120a105d6ab683ff1eaa4094827817508ba41349e38fd887ff3f642bb86ae8297052c1ec871d0e2e178400e8367038e07244738d2f29aa12e4aad414b8e3a1c5c1b381c902960ffa2c2c8e70805160648b85048ae32a6443a90fc8acf1cb40428ef28acb1a043278f0885a70b4c1544549984a32ba2a1cb59128e284c5ad8ab913961d8c379453da1824b5a23ecadf084d068e23e82ae834306840d181d8896312c4747453195ce2bdc4df927115f114ae05b83bc821f0a640874387abca57a2166c0811d163a5c73383d91d3208b41238e931cf24e6474d8e95059a3a0c31c838711ca395a1c3d3d917a90b3674c87011cce42c472b8bd50f7a1f0c3e4887724260b3c23282cd0b0e1452166ce6717aa1f0c43b803b1d32119444b82c70a3a3a441c3842d0599144e1448f5283af) (ReplayFast.packedGroup 6 0xf641c18043052a1be403e930719d61d0426b822480830d8c3a08361038a0624b0285e50bbe094c02083d707b22f6426b823913b2089687a83cb21e501060c482530082178c2f285df0d5e015c98491d119ee0432020c25306c61d143a183610392071c0c485e30ba6177c20383d50a02239c02081ef051e133c10492d70aee244425482252a06379a0f9c36503e513de3b6855289cb15c41e444e187d20efa17eccf7005d0b2e05b85ef059505860b0842509a5073604083d90a6a2a720b0c42515820924178808302c23ca479b83b31b7105861828ab304920be420389fb246a2afa070c2f102c20384270833d0102073434c82fd12be0f2431083d91a6e0c848ab44e182c203842ef82fd82c21dac17b8627127e0bf427b40e181c217746b040e1924e1a6433a86c12502038423f83450dae09ba0b0c6c30d92058437184e10b7e0d0c2ed84e48b7f56dc13744e1869a25820b0c6c3060a0be417884f7095e020c2df833d02c22a742e585c309c22b1c4d887b11595172e4dc8a0300e237e2270c5c3158e26c420b87b100e2335452387a7014213822e1c99b13da281c20b81b88b7f13dc25783050bbe17dc460862882c30d6468a81610bfe24a227bc249010a134c781442595821dac0f584f70b7e0d0421285c312be16a491b95dd236202041ec87952109170e56084f7153a2b0421282f1010214d42e0c3d9079114d66ba8d9f082a09ec6e543c9879200ba212c5bf15821ccc21284f70a4b449454e4425868213dc0f5876b23620bdc21285250a6a18aa2dfd2ad158116b689e88570fc106e627581b88b5717bc3b18d70869303ec25f88c70691164e1ec802e8b234e641294133888a04ca297cb390a5e2cca2c0c76d1d6915d65ec95608a5f297c4bf8b2c8a0301f41338426896312c44be4017802e1c8a1cbc397073214bc280456fa5de4cb22b1c1bd248d15865ad8af120b2272a2abce2700d9132e5ab8a6516b22d7c36d875d0995154e6a186d48a2f38ec590429f8ad64b4c14f44ff88361a540de8e2489cb1b8c37386d70bf628ca270d13d01b507f650c89f109d6287a05dc4e10972122c05d800526120c2c04284531ef22c648ae8d6d05f2325c1ea81fd09fe145c2a9841f09ca24e48ea8499225a0934648892915021bb480d830d07962e7a2a9c00526120e6c8424517ab5a142620f8e4089ff0be48ae8b191ef2001464b81fd003a279ca3785e10ba22b5c98081e90caa190a0fec5b5080e2fd42ed8af900da161c3af91fd03f91396394837889c312e405d800526123de458c8d6d07c606fc213876f2b46307c6b395831149131e27d9106896f0fc41f1423d9ce63b5c7318ec9047a0bd2258d1112009125e25e8d02892b40b477b90311f6a07447f74483993222d223ac7170b010b1e22b82c682cb0a0c0b2421f801e087a239c41b1479116e3af8f9e889b11b44d14449838a20da215c00512d910660408f148427084c14c440392ee333a1f9c4172129069647781a487bf184c23943c58c7e0f121cec5e11a950cbe1f984c685fb07ec17e430781020cbc00dc01d0726010404082f91a664c2400c801b00aa01640298cc71f5202ec22991cb1932325c1ce85c90b9a175c93e8b1b029212e41838bf4873b472c11682c525ea49f40a4892318ae00bc1ea8d5911fd0e4e23d90688587555c74242439ff24c0478441b9848633bc0dc88cd10a50a8e0028892845f15cc97a420381420caa0c5c081000a255c1c38e088307213c1224107800a4c1a053c789045d00ae20c952e802b125454c401184ee0104022802b002a004c008800f014e080c0c582c305320a4c2af839303064ed47998c57073a3d3c817902d05462f2c38081070c1a0934aa88ae2873b04d420a42a39e9e40bc38089b31fdd060e1168dd9061615d419f835b05d225d43aa92b30546060a1c9c2c31d55062e0538045192e062a1c7d2f5058b109c1c742c38806029a101c041008a029c0568fb2814f01041298041232e0b0c022894b014e09dc020802b00263f7c6cf92c9210a105410187bd101e0e4c94891e50c920b1496389e907ce0fc403686b3094e50e482343938082011484283931f022e621c9c041008a3f7c13682c3814e062e02080451f6642140c58eab0725062e008800f01960f7c1ce40a7808a010420a85df005601140208277232e367c96483d5014e109c1f382c3030a062c8118dff0762411a161c041008a4b2484285df005609dc12991971b3e0f54053800f084e0fdc2f291d5080e16d416182af115a304a053c94b01d2029c3c58563082b3d3c6df83b11eb9060e1108bf10305100e0228c968793404c8b4840c872712bc042430f867e0c3a12bc4af04ad0dde798910b1f4e503c85f436b8792101218ece7100760c7215fc4b920090aae1548850845f034c69880a48437105c2ea936a83e71cb410d41bb87b62822064c005031102fe5bb802901920e4c1bb8404800b07b4076810b057e10541b584030eb602fc08582f9067e0d6c036858716860d4c36e81f30b6a2f9c1498b4d0bde001423a8b330d120c0c0dd41f38806042c19f80bf03e60dac20a8b430dba0d4c1558a6b00da161c19a875b05f210ac224963f16b2008c5f38b4d0bde08bc954847516c22ccc344815724aa0c0ca648081159a2afa215c8a71152225443f86bb0e721fd220ad3690102)) (q (ReplayFast.packedGroup 6 0xcca00bc00505fa001400a822d1966109c1ec8061012e091c97a83090606005c08a844522ee12ec49c801b24fa114c1648758812f0014659842700c20f541ec80150612025c07e83090606109c00e84bb09723a7424380bb255604c409780be812f0014659842700c2052400a8303012e56b493e801906f1052600a830306120f541ec80cf24c21ca406581150926126c25d8487017606843a9410b8dda05fc56940c787623a2204bc005084e32cc00b8061800a00740a78e4e804301dc03c8afb01c6076c79f88e11779005e01085e10bb61da400a8309000a03f41b384b903920b1400b889f0722239c5e640218bc2176c0108005003a00541818309068603f425c84bb058a0e74626843b090e4c0432a402187b2176c00282fc802b005465981cc802b0204063810b058a008400a802f07aa15cc03092610c12033c1ec8d9f082a0c144c88419050a455a030c021002a00bc1ec93a716f5008608a81cd0216031c659842725ea00843a2835b06be1b2c03081490831018665985a924fa53741358f1302f5008604080c7021607346598a991582109c97a83d507b2005417c81ab038e01841b385a503160c140e08535004209bc2819131012d06ae04080c7021607346598a991582109c97a83d9002a0be40d586c3060a16940e08535004209bc135913106b20cf48ab41c1954e27e44ce947b153d06ae0c580c7802a00bc0f785df002a07040f985a507b2031c5bd957b191228aa063c081002a177c0ec81c1153207bc54e81f30eaa0f640d5830b09725304063867d0a6906ae20f83d90bae00542ef81c103b2042c54c81ef03e62a74040801d0d92082c25781ab018e1d5454c80812bf63df493e867d0af22a4481b88c91a3e38aa105c5352bf615e406590b9073107ce36190a683df020454641d98c4200ba0e6c015005d0706311802e835f016472c4015802a042c4e44015880e45a4203810b13b2404c00a840707ae29cc085c2f10216020452b41ab810214d20d3c6051d21069637a85648313286417d8b3282e71f7c35189ac8273104c8d24075827201d403989a0827326dc03889fe80b7088c02d83fe822b032408a830901c302047d980e1019204541848081000a0f5c1ec85710192001408a830907b2020465189b081c3032408a83050bbe017c1848005003a183421280e1039a0f2208ac0c9000a03f42ed85df0b9a175c3b7811507b218847c5813903d64ab48988add02e604cc7d94173aa3a0694863413981fa176c0648005022a1dbc3108f8b07aa0f642eb85df02720624a8e413983e6482c831848106a1045607e85df005e0324002876f0c5a17f464d92370b9a04548bb8fd4822b045483c83c8822b1a1c71a40fd8192001416280fd07ae0f6408a40fd9df2032400280fd0bca0b1400e8139029f052c1fa84fc8273032400280fd0bca00148e58add13ce062c09c954f150209349748489218d04e61238fb281fb03f40648139192e053c7278489248a07ac0d381ad1a02431a07ec0c90272325c77c82ad01fa3e443f44139829e07ac0648b37027232e40c0834b0e8a00440d5848502e63e748e9413987b204e20a7c0c9029e325c1eb8cb3000a0b1408ac1af060615241628401022a07020d7c005010213920a7c0c91c9e0324002814f07b20ab421380fd24c2001456e81af0912158459041af800a06269748fb282730b142ad94f50271053e0648005058a053ca7a80c9000a3be409cc3d708020ff45ec81158d0e1392064c0c9218a42a2064c115019229340d7811513ea094c11c8041019224e4a7a85e701fa169c930920d04ce06240e48139261207bc9e2822b151e0d7413c4189835e094c08a80c9008208e4a7a85e70b4e099c90680fd24c224e40c489f506c20da43a18445261207bc03e822b00860f740ec81cf03a654941e7953509563e441d483eb10222c1c26341d98bce169ca7a920d01fa24e409c800b0a7a51140ec41afa0b604540648be7003a174c2f185df09ee06ba08ac5230a5a14cc27b811520b6177c0d7c081232e2b0454b806c827331344739226822b01040c495ad0ede17ec7c590a88193032408a905b0bbe04e42138081035e477c7164139822a0324105411581920f5c1ec855b1f7a007482d85df0ba658146b189d909ee020409c8647250a2fbca978a888193094c02080c9022a0f6401786f91e8e1dbc91b917724fa3e4208ac2532436556a064c0c907ae0f5486b40c9831227d4129823900820a3c1b283d900864a1431280c9193600ba064c0c903da0ea408a436583120a3c0208fcb0b72254c1ee428f80820a3c129823913ea0d9494e8b03038a05dc1a8836086cb092c02b807d2612010c24484fb06ed0a3e11c804104a60bc4449807729ea179c2d3920d0df2164c17895ad29ea179c2d3920d0736556a11cc041044b156c1568ef8831306242ac86d283134d9c0e495cf003a1db412984f70b4e168c2e685a52c22101416240418ba6178c02095cf003a13da020d6050bc617942ef827704a601044fa824b00ae062411283d5051e13bc213874106ba01e40718d57140208e2147c22504a6062402096050bc6179413b8421026654748e8893b06ed089612981890082092cb0285e30bca09dc1ee8225078e2f9c0998239aa3a474425a8376844b3dec7ec418984a6092c02b89f52c0a178c2f285df07ae) (q (ReplayFast.packedGroup 6 0x20bc3c28819014a10441df404d832a00d404683d90ab60e0c229947f0f363e5c6428fa30d66013440f881b102e1e843c688770eea03dc0958127014a38cc28a80f503c6035431986350dfe19640e18611056501362ad947f07b20f5c1c18fa31f2e010c1d38f8718f22f6417880e91e8a3ddc1f38b908007001c0018e751cd239546148e731cee39bc2a3857f0c6e0b9a001c00700063b5c7848ea51d9a3b6425f80fb0a9624b426087bd136a203c41682292786528c7408ff901d216a4146831b22ee09ca001c0070aaa01347328ef31cc6397c3598637097e13b4443888f105a1f1c21a8003100501362aa80070a22013476a86b3047901365ea87bf0eea1f0c43b87bd101e0f642ad82c71d7e3b2c3598e330a2a1bd43828659045218342058f751eee39f200bc55b28fe0e4c1eb80171d7a3aec7368eb9058e396a00bc55b0706114ca3f839307ae0f640038017009a029c06b8f1b1e420e9c79140d78aaa2f543e1887701ae436c83e90e50d6615fa06bc2c702fe432c1d390d8814f3c2487390eb0886437a027d0db20fa3874872404d9f1a3e0c1d38f94802f156c1c1845328fe0e4c1eb8bd901d2034c00b85391fa1005e7708f931f1e00d40ca80fb014d00561eb83d9002e062c88a813f002a38342aa82050f8a013406b8deb04f6013a06bd1150aaa08143e2878b0f7a203c0c680d704f637c40ca84650f3632746f78f991bc506366dc8dab1eee167c1f3940300c236da06bc595176a035c0ca8dac809f38fc6d9846511ed01360c5813f002e38342aa83d7009a09dc1468daf0b2a37fa026c18b027e005c00a8e0d07ae013403081ab1c0e06e46d6404d8b5203a41eb83d90fa20bf200ace0d031600546d684651c0d00560c59115027e155410287bd101e005c1eb83d9002a06ac046804d1b7236dc6da8db1097e1382026c08d06de155410287c50f3e1ef440781f1000e03dc0dc8e1717f238dc7218e4907d203ec8b782f5078a0f043b8804d031a1ab4358859b009e11aa0dcc79b1c0506ae71f8db3058e38f200ac18b027e005c1eb83d908da37fc0038dfd011a10a488a8555040a1f0c43b87c50f3e1ef440780151c2e2fe46dc8e4301ee0fa41e083bf0a3a166c2ce84c90cd2200435686b1056500566d6808d222a155410287c510961e2c3cf87bd101e06543f181ff193a0054a9f84bd077e13d427886ff0fb9005613b8e0f002a0fa45498b4a827f062c00b83d71b9236a46eb8dd10f3637342368dd11b5211941ec8007027e259c1278ab88317156c75640178ab63ab46d0801708da02e46d38d8b000e364c88a8da1002e11b46c4846507b2366c0098da30aaa08143e188771c6618c48f783a7092636620bfd0eb1e460b1c86e417b898609b20b9c1c30fca0a820a7cd2f104d05261a58a3a817f17c43af861c80bf34bc13f402780be299450989cb00e2017c50989cb004e2d645ad808502922d5492e8855107a21448dd814f02e652d48d7838506aa0c249b381c9028e106c00e8431016a02dc5908b4b264e182493080bf0e521614259847d077216cc8ec83ed099505cea73919b164208242f8856a829f017c50981731396009c5ac8b5b010a05245aa925d10ae44f442887f7028e106c3b1910d0a8601bc17d92831c721f7406d94b516421cb45a581932c522d4493082b5167a0954189414989663c02013cb5900be299401389cb00be0214509807f157202045ad806f029237e40c983d0804f272c509805f02e6053c19f8af116b6017c4e58335142605cc0a78343067e009c3b18202804f2a0c52488bb0b7a009c25a414f94ca2d6c5098335029e2d6c509876316be0d341018af0829f106c3b186ab09d633bc428885310ba1fdc3d7888b029e2cf40b486dd26c61ffc5458d071166475c4a08b31023e04649c68437110e02cc692414f99de21443fb830522f60ad46838b3c80bf4a8c0f5805f029e07ac9b38ab8829f2d6c50991cb114608b43b692a316b2086c53782f905f60e1429b8f2d16625484259405f920246c402f89b6804f4a7494f83b9004e29da0a4c06f01dd04c634882ff0d6d04be0dc89428177079c20b93810ac634ea04bc72b0e6a187200bcd891b3a369c1638d8a802b36446f1827b1b81001e04b80170c4602ec8988017025e0f5405d91cb0b9a0f6420f862105e2188c2eb8131003a00541848303022a3e2c25c84bb03d22ba40a4954f12d6001a0a4cf7b0456313c3e54131802a0c240a48017017605ec2ff85cd0262053c17892ad068209ccafd8f7b174d05ee00b80bb0bfe0bc400e82af06e612ec08a4131802e107c098414f802e17fc1ec92c48293177c00b4131a2d2005a097c017002a04c4126821d042a086409785fd083e342a097c019002e177c00a8131049a085493e821d0b720864031812f080e188c31083d9088e1ae41f7412f802e0bc40974131802e0054123805905e200742e685d7022a07a41c58309097646dc25c412f939200ba05fc21725e902ee00b85db002a005c17880970c4618841848f8b07b202ec12392e9000f005418480170c42045425d84b9000e356c24340bb812e00541ec8509002d025e00b80970ede29f204bc0172bfa025c2ad801705e200540218309022a12e403e947f2779025e00b8015049a025c8b48f7a812f005c01783d705e258c44e4406188da124c1cb401ba232) (ReplayFast.packedGroup 6 0x39c1c180ea81cf0f5c23c80d3000a156c00380eb00861be404089f5052903962aa82f481c74e6400140d78282050c3be40d583da03b4069400d800a0032069c005005d03467e48b268193122406484868177021477980099d5e2d62002c00503da0024989924118d202ec0688f7b13d209445ed8fde81a3002405d9084819312bca3240bb817603240228fa900124c4c05d83d907a6032476284b3287a3ab42918421245a2d941cd91851169032606483d901ae4494004919f000a032413b83d307b200247be844909ae44ec4498bd31cfe199c65f8268819303540648009248244ec524800501a20f4c1ec80d31e1e224c55640d787b2043a064cdf50192035600284508193002435e825507a6101c06480d501a22ffc94e8abc81ab002492083d324ee034455e40c987b255441e983d901a6032478740d1801204f2064c0090d7a04f4060c4bd2b36241426f8a4681773a4c7ac80bb07a6034c5cb90428177032406880bb05f2108400482f103da13bc8cf931301ce1d0c06080d5095627a417c864d04a209b206ac00924824c4c0f680c907b20e7c55b40c981aa034406480bb05f2108400482f1097212ec23685f3262613bc8cf87432ac23dec1288ac1156201b451c887903c249e206ac0d107a60f6400480d5014a1af206ac0bb05f20f642588009250a1af2068c0bb05f2573a05dc005017503261ec8009014d02ee1ec900a814f375483840a59d8a12ea04dc0710175025608081d481271544103407981e6024a03bc70111f9013e35686b10d6610e2026c08b257a334a014c0070495008605a8e24801302049b48009010201e407180e5080e01942108005004209dc4498361020e35fcb02833f0eae18bc014804d00da034c0278ef300ee457c8d4407781a64ddc9968b2d126a297c59c8141028652a4545811f1621013e03682f11c3e4f6c6058df305fe4e042f88b2d0a5e2144356841c8053286400280212c0a10841788029057e013c03689f1143628445068587268100a60728021000a5814083875706c20cfc0048d7f1126108420382f1005212e402793db18160d5c2f8806d143e27c45078a0d13d61b7434882aa8053008400280090051013e4f4808100ee33148bd81570672044a026cde5097200a606482928043001403681070e821d5c04088930012013411680d32a660b0c02785871fae40240458021094e45b40eb8f5c8043402404089f50842002403b8079080e16d41ea861920d600846ab88831bba27cc42c8029270229d2027c04d2a66108400482f115f203449ed802993d212e425d85f308da2c5a004c00500520f4c07481fb010208b407180e5001204445b98095174211b426a40098d5e00a421080e9009a020403b8079045a038c07280d3013600248a284b30a4617cc115829b03660c8c081813a801309041e9845306fe3b140da80091e9a300c6a087c50f3e1e2c0528289172e1f8c027904a814b3a5474d8a271d2d026e01483d301d202041168ba080fb3c0c7df906f03a23fca014c04d010201dc03c80e301ca108407481fb07c600a404c94790dd2133437682db0abe4192026c09b014e34cc0fc82a300fa0134040807700f2038c07293070e8200a621083e3013251e4014811117e5026e15180a71a66029434084a1010201dc11680d309b235fc04d822a814f0014357409b98ca12e4aac407d814a0a8c2ac83d50102001c4fa80e9009a01dc03c80e301ca1a042508fb1262a191c210802107362804a8e84b901362c6a026c005009a01f4040855d084234449cc89f5014e43340aa8fb0814f029c04080e527320f649b38178814f1574040807900ee039494289f51e2e34441e9860100fa4e641ec82f101a609dc052867f0c620c746a783cb2212434487088fb1f4d02969b48080809b0134040407d8102108403b839b009b4da42504017800e1aba001c3d707b2156c003801507260e0ca3f8453002e000c046804d006e029c2aa807d1de608143de880f105a03547978f2b1e6e18dc25f842f077e122c1f480a51e3d03562aa82050f7e1dd43e188770f7a203c71986b30a3a146431b858f0782102c792407d802a013405383930ab651fc1c18453002e0f64001808d06de010c0038bd50f7a1f143e187bf101e1e7c3c588770eea01f406a87e301a60f8206ac555220243bc8438e330d66147428c858f08160f0203ecbd50f8621dc3de803703e2001c31b82c701f61dc4023807d01a603a429c8fdd1c663faa053c3930ab651fc1c18453002e0f640018f09014e43ec3cd90f0814f0e4c2ad947f0706114c00b83d70006013468d83931e1200dc046855b0706114ca3f8007014e440c8449105032a24b43de87c5101e1e2c4259450814f0e4c784808d0ab60e0c2298007014e444c846892d0f7a203c41683c30a3a37b2053c3930f363c22026c0170726156ca3f838308a6000c0268faf1e121e6c7d2404d811a0f641eb855b0706114ca3f8393009a3ba47718ee51dd618dc25f80a7103620c4217848b014a0e9c76f40a787263ba42ad947f1dca12fc1ec8ee3077e4f0c1f48edb1dbe03a45ec404d87b20f5c2ad838308a651fc003804d1f5a3db47cd8fa10d66151c31b80fb0afe221c41683a708663e2424580a5a5862f62026c035011a156c1c1845328fe0f5c1ec8007032a01347b48f6b19960d2407d8c49118e))))) (q (q (q (ReplayFast.packedGroup 6 0x408a064c00700ba010413b84a301da00bc1ec80c927aa0fe40698081045a09f49f2956e81a7000c00382530cc9032613b8003000e004413f927504a6114c332405d80ba02042f280070b6a0324aa29605061d0326003919680bb032402082ef00b9032602085e500ba001c129827f0b22050c1ea8041000e0174129827f02aa27742c885e3045a179413b8c5701924a2cb0481f9119d03262378f4d026a034a02ec00304f208b4355804104ee001c1258253194e376c02e827f058a07c410e8577005e0a541ea81cf17764f5462b84d70d8e032449d42c58c62000c020827700ba09fc4bb821d005e0f549ea8f33134e1b1c9cb8653180d038600180cf05890106070800700810bc6067805a85df001c125859113ba3f6206ac0ed005d033e30480cf01a90b9eae8890285c7000c1a24175865205d216dc34b146d0b560078bde85930f4c39481d4858b07547ec42c1956a2b1451b8a8b157d0afe00182f70bee13ca159ca051de50ab60cb81e906d50aae1ab80b5074905c613b8170820717ac8c5401d803a2a5206ac0d5020503b606a80ec80bf007402f40e3803a038a151c0d507c1001606a8004854303541c7414f803a053a14ac0d50b090a3e06a82fc804f0354013413381aa04ca142c0d51e3109fe06a830684f703542ba427981aa0b120eec0d503b909ce06a838684df0354298426b803a13f20a5c0d50295099e06a847c829b00740a6426381aa0b8a127c0d5139105b600e816c80eb035403a418781aa061a120c01d07d9083606a820c847b03546574239803a48ea119c01d098908c600e896a84570074300422981aa1bc20c7c0d5031d088e06a8444843b035467b4219803a261210bc0d50d45085600e8dce841703548094203803a3aca0ffc01d1f8907ee06a92e883f300745f741f381aa305a0f8c01d1ac507be00e8d5e83db00744c041e9803a31320edc0d522ed076600e8b7683af035446541d581aa109a0e8c0d51395073606a89c6838703544ea41c181aa27120dcc0d5139d06d606a899e836703544d741af81aa26c20d5c0d5137d065e00e8540832303544e1418d81aa26920c5c0d513a105fe06a89a882f703544e6401d81aa00720bcd38d0f0e4f7a060c0c115b6241456c40e9800603a20b2cf491cce3b747a787d71ec1058606a85a082b341ac8168f5d20e23f5c74b816512910556364824a82a7517429f84b88287114cb0481968283000c328407d80fa41aa09fc0d517b1016602c813d81aa4c2209dc07b1581044e3068113084a02140b0412d8aba11e43414127825a044c8f882330ece0bc400e800306c60da406181c71fc201ec9bf81270bf617e46be8ee7080e0bcc0bd8566825b4b94089c0032aa2044c093c003068a3f848928e23050d044e001823305e2007408991cb1fc217ec2fc8dcf010a1cb467f411384660bc400e80030d923582088c06f270a215c89e856e821b000c9bf41078106094a02dc57307aa016a081c0030b0903de83890730e0241aa07ac63b0c7e0aa2079c08d01f64a84a0140ed800633da062c0c510b503ae0018cd881cf000c6b5408385e2020c222801d000601ecad1937f01da1daca2d841f0bee194466c82f701ce486c2fc8981096642b484e847701d645eca90842d0e5a108a076c2f10106092c02b83e10006568c03d801d068a34b43b78c1f038e456c23b922b2ab60ce48f1862a81d711dc93f917a81d34dfc36a40e78ed64632019c6c90065038e0bb8ad125da071c92740b98dba1d1a047c5ed116101ee0018628802f02d4160846b0fce0b542b54003822a005c20380031fb2005c203800307ae58c402e82f1000e094c8cb840c802f005c001807b011e01747ec408f800e0bc4001807b011e0f8400b407b80f60f64001955a80f7005c2ef807b07b20bc418380070102092c1ea822d0006173405c821718a641ec069c42322725664811894b19f23d3a03dc0070102092c178830707b2000c2e680b9042e314c58b807a8173188c31082f1003a001c2eb85b912a632341c0407b85e2020418383d9017201ea066c42318b244aa05cc22d0006001c2ed80cd1492294405c8135074639ac0ca8ede819b098c6948ce91de502e65248a51026a476a03dc0032b31005e2c9801680c306542328d5517a900a63888828802f4214001c029019a020400b8a4d000e3dec4f480010172064400780131d6e000a00bc017010229342ed82f1000e034c030847b1ef627a41ec8003046a425c20680ed00f503365268017000e00a404080cd08f2034e7bd8000819b005c01480810ab229342ed80071f9e506c945868125a20e6c096800f17be054a02ec081045a0194071402b8eaa12640d74017802e4944014800720b500a600a8028802f005cb128028802f020400385df0b1900565268f7a800b27447b28af880070f640028015000e039c178801713920564001806504a60e1a00bc01507ae1734178800701ce156cb18840117ca074c17793d117b2001c1278235070e000a00ac3d70bbe1734178800701ce156c08689c90bfa58c42008be5072a08c402e80cd05de19345ec824f1e5900161ec8005000e039c22883e104a626c41c38ac113f60054015400587ae001c00280e901a61be484980eb0016005a076cac5157e137455e40e7800e039c1788115273216448cb85c081cf0f6417e855b000a) (ReplayFast.packedGroup 6 0x6c012829724e2016c428885d00ce01ac8dd91cf0ad6166404580d70123024406283ba81af10dc1de8d2701ae1f3a062c0b502d2059c14f40738b0e1d7c0398885113a2102039c7990f562d1c0de931080a313ac8e2885311161ebc42887f710ba106c3ae83532c7e341c0b495470dba1ffc04e870d0c72186c15583bd01660132027c0fd024e087402f8343022a472c0058335003a1bd40278a6b037225444a68b43157e2dc40ef80a102d201cc2c592cf0336036c08b87930f1e1e443cb88130fa61fdc3d78883076e0ed40cf8097007a118c42d8317062a0314402825901f209140288770809f472c02f8335003a1d94027818b02fe07340d787630b1607840b4850f1f82214442b8735232a1fdc43f831702f6565c1419286809f472c02f833503ce013c5308a3714da01cca4b858b10ae1e0c89e887f0e6a036cacb828309c5013e0f3805f066a00743b2804f0142050c42b913d01b601cc8ca8abc828700743b2817d232a2daa08ad1cb00be0cd43b280fd026a2bdc0d58a4914a62a7408a81e1024e0d0c57c8aed292e1d8c2c59337059605a442a885110ae57141378783070a2bbc3e987f7227a21fc39a8b63062e036cacb8209030504d61a6805e822b101c10e87f1049d03f6005801d061208fa027c0a1009d0396090920e80bf00740058726803b002c00e80fd0dca1a4c02f80e5028603f4372811481fb050c07280fd23b20456aa0909a81fb19dc3378135256a004c2278143022a039407e830904e6391c6d64135826a050e0a5801d0cea19bc0f4827880bf1b0402f40e5828603940a5cfab0d921d941b140e58cde19d40f4847f03aa1d2c0a1939901ca3f620a1c6750cee0e0c09ad1cb0cee021426780fc81cb1d9441a921b2c220392092d243158104568e586770109042e198850c803b19bc33a801c81fb19dc093802680bf017c13c40f1896e09e200ec0030039038e25780e281730cec05c40e58cea053a070c453034903760058eaa8033006410f40d58006307a069c00b234d033e0018626819b000cad140c180060bda044c54d0111021e11d8086814701c41f940779d0601dc74a407d8aa245f4180928e802b00541264063831a01cc503405d86ae0b5c16c817280b7106cb1d80dc809f05ac26f8b0e8083065452f402b890604f2014c3c70455006e20d963c801700a402080030016006c2ac94f501461afc08a401b8056006c001827901da00bc1fb804100160f54ad6800700521b4c79c8ca70192013c078871f09a2465c89b8253232e016c55281a11522103c20a404f8082002c076802f07aa000cad6801b000e00a43698f3901924f54027896709262a6429f85211fda01f424a840f02c9013e9ea8487004d00ae020800b01da00bc1ea8003000e00a43698ddb194e0324355801b2b5a020413f93c500564f1c1169189095e2a8c3ab84d116b20bb47a6818f1446103c04d80e5206100a600d80290082000c00595ad23be0fdc1474029822a010400580c90036001c014824b12ce013c13f8e2f00063f2a027c00704a600a600d80410016000c49c95ad000e09e4064802905424984065898b1b4a01740ab804f0102259c8cb820b005e042c25d848700b606848f3405b818226f2027c041044900a6020800720b60104005800300364e9c06495ad000e020479c815304da3f7a00dc04f07b22dec020800b009e000c0ea8029127256b4003801b00b60a5415685591bb5016e00382631775006e02783d92ab6000c02781d5000e092c00d802916022eec14a87452461013e0648fd88053000c0148279019e010400595ad000e03b401783d92ab656648428b7b04fe08b4125805b019a2c5c1678a91024a25e42014029808229240018b7f005e0f64aad9599210a44e40ca827f0845006e06780410016000cad6805a8017001c027824b001617442f080290082000c13c8063019e034c032801b176e14a414a94dd0c8608740ee401b800e013c12580d300ae000c13c8063019e17442f080290e2a1c6c23b88290406065c06480d5065e0da40e2801b2a4212e407e40d580c63f62069c063210a03260768592811b55ccab0908480c7000c13c8007009e092c00585d10bc200a496b857718ce08640cb808d0eaa018c78589670d09018e2e885e1000e013c12592d70432002c0018279011a33f42bb94eb01aa0f641298063027a1c7c8e58777090e2992046c3f501a9002e2f080410006001c38e850508ea192413c860902962e940054029809e001c3b2824b0bc217440a680290471013e001800704f2013c119926b000619bc388816d0295013e00185e104f2013c54c805d03fe03b401783d916f60fd463387690ea9013e001804104f2082c560806d005e0f641ea83e7000e000c92f8b7b2012336c816906b208e3a5c1fa808d04d641cc15d8805101e0f042cd859d009d01763ca82f0808301040648559000e0174972920709461a042298003094219fc6e9960504ee09e421f80e101a6016a070ca990496030462b405b800e4fac02d40d380820324003805d25ca481c2518c711ba658140018b5101c2228412a828d12ba01b410e820904be0d1c4ef40c98006087401783d9000e581402e804104ee0324008827f22861c7c06940c987b246741ea80c9000e581402e827727aa269c0698081045a315c49d84872342347c0b28e8919f2)) (q (ReplayFast.packedGroup 6 0x1f40c28457245e4172018c0030ada0054022811707a600c438093cf1d1a01f422b8fa9208100c62a6856d040e1f0443787bd101e381c87b906b208a3a541388bc316d2165c681943910d2077c0b5819d0f5a20847fa40158006005481587011bf600c40078e8915864a3c28e93cd1819005601f80030a9a00541be941f07c6202413b82891fd20a1c43b91e9063601da00ac4611379003e229847b08e2003c00a803f000615341be941f10120a2473f88771d623a4200ac0030a9a37ec815902700621c0431b866b111e1f1c5618092801f11c423d845300060204116840f2056409c3808c21006e3a22001c003001e382c7af9067010208b400a845308f6103c8174015a0e2003c705800320ce016481e84f9074640ba007ce990006003c817928520ea01147af906708f641c41d983ab005e40f41e9844d20da412482f801524ea3fda00ac457179e040446387bc801f0ec48384003a0e2003c0018ece801f3c1c001906720da3a640ca8f5f014e290400788d320be11b400a8465006641d200ac003014e3d7c520800f1c163c1c64e80751fee28bc126400fa0ce3c1c0018e0b2016056c7af823b20e229041d5903d1d3241b40438061032a417c83a80790245000e8338081045a3c1c8388f5f0076000c40687c71005000e0018f5f1482088c040822d1e0e04fc11e9399207a015c83a906d1d323f0c5ea8465058e06543de905f193a1f24a3f8ff72426149c48f4003800240bc7839071076223ac705845308ba0eb41d1905f005e40f49e38c9503a900060018055002a0204000800f05d20bac5268f7b0119015600a800105c64e9c1398015001e02043b7810d1c0a42144e0836880070054040800f061609b402a400180f6005404180cd000203041e9800f000612e425d80a528ba11b413690028183020c066800107a608d40018ba0817b070c0dc817f0ffe0732041c0c1017a003c00a830b0106000c093835115322a74216917f2689030605e8083002a000c3b782e30682033c54c95130a4902f60668277001e0054185808300060b8c06a8359067e0a4c54c821327ba27ec0ab84b90281020e041800f002a000c306807b050e0a6454c841f00da061c5538aa10ec2294c3ee4083801e0054001807b083e3dec04180812ae63f9c0874083802a2dea007c2e30ed6512c0078305002a0afc06780c1022617e40f780bc801f033404181270ed60054171800f1a5a4eac06780c101d203ac0e3833f0bf207b4259922d14963074084400fa13a1dac1718015022a1294a2580cd0106000c306814d081208a40078dc501be2f1c6cb8a5316d2041a007c015019a1634093876b17be11e40079163044d05360669196822b033400a860d046a10943b5944b002a033411a858d05c605342578115017905360668235024e005404182492071020e041876b28960c7c0a68001000603a416a849e829b1daca258f7a8283000c3068e052086419c7498f59005a2da42a8806f237d041e0d98aa105022a6a06fc00322e902ce05980de819b0054040405584e6050a01cca1f038601bc562401585c600e40018055019a382c00a8a54819b050401c80cd00aa08b43068107029a0eac8198b691ea105366ff8b691b7d050602a80391b1e0eac00a8e8a81e715a40a840cd80f60f4c0a98055019a01ec20380390006183489a8155077205644de8d9f210a3ecc767957b0282059406085af0d92090407992c70e3e2c84380814d2b422e1a0b2c4bb0972114c0a6910f1b950536141808b0b3246044fb886d10e637ec8138fb5229e1f243c5802d0092349c381856923c205341678fef03960c349d98242828339ec2498141097105660df807a82ab000c1f1415380aa094a083c055002903ce066876b05cd015603d80f3010608f402a813f021a0b34083842b04f5041e03d8039045a000c306934520ce3d642a28e4d0f8221bc8c183d3208503ce06a807b083e076c08380f3045a000c30685fb245625c4a91896f02a644ac6b984bb0b32114c72e8fcc820f01ec01c822d0006183435581410bfa48ac4b8896f065a44aa079c0d50bf2000c0ed90b681cf03cc22c851b0a3e1de201cc107000618341168f5d1d2e00e45b4907080733d7474b8037007208b4001860d01ce01ec1e990e521d22f2c6a390eb0f8221bc2e286f505be438a01cc00300723a5c306822d20e2411c2cb8d731eb900e6526803902ca000c816906b02aa3a5c11682991eba04ccad58e5c82ab01ec0aa90848073000c6b58165045a000c3068e97205a41ac01c8167048e05647ae947901323c4472e8bcb0dda56dc2e49073273e2eec5284167a0d640b40b2860d1f6642140b38fd728f2026478882e50dd9059e74b8039063229140c293651e390596001907082ab55ec126404383b6010c0ec827a82a7556c90d8fb2829f3fec151814282971c040a74143828638440a58e1513de370c8cb8d9302a6384c4308e1682a7052c70a814307a638420a5c40701da052c70d414f88ca01f20a6c195006a526a0a5ce190c2a04ee12991970275050e0a1800b1c35050e1bd814306f6364c6e18001046a351c3de83af2aaa203c0ea83e707e250e470941439b2616d46e18abb1c2200e470c919717061ef44079555075e55ec7bd94411c250456a2e8001097212cc23c8cd080cf0204703401b8be202d41ab81e7292e) (q (ReplayFast.packedGroup 6 0x3a00bca0f02422982007c06d0b0e031c0708058801b17c405a835700ba005a004c5f109d630ca002c00b000a016c012800908a21a0422980428013448c0128bd3050e00245618003001e09a4455800d085a0a1c0048170804b0114143800900b6000c002802b08a61a04012402b9ad604348f5800304ee0014143912500560a9c0e481d31906014c00682f900122b0c7a0805b10b62014406882d0f8e00dc891868108de025a029c35b19d900de0158053050e00245618f41224a095400193d31cce31ac044813d04d100ae14380091586449412a8003008a02041168099224600ac17c8063001e00341348f731cce31ac044402b97a600ac4048877006e000c04c91230e0239fa015c02b050e00245618f4110b6000a01bc02b0132448c28a809922461acc6b5402b8132448c02282870012114c01580368133011402d8005237a001402d8081045a1a04021c287000a016c0868c7104d200245618f410006153c892827708de39fc42d840f100a399c79e8f57101e20b449280fb08960034a298042812f200c7ab94632741003e1438009001d01163338287001201145614063a24a0a1c0028277085a0d446f481eb0649003e007800280b7043402d86c92a8a002400193511586018c1d8866680c74494086805b0d9255143629231003a09dc04086af06a20c6c19096290d7e0a9423b405b800a016c004828680b71db4001827700b610ac143912315862f4c918813306a209a421688ab0019016e06f80d52109011e1848250801f0f8c2da9345008e16d47f480990b6604cc91e800f1b89011e1e38032804b16d4561802508c216d473f4045876235aa01bc26908ce2b0a012c5b5224500367a482891d050026001800d01be4d1473f800505be448c380802507a6010c004847b008a49d40078dbb010a3d247ab818508ae318a004c003001a037c1e98d6b268a39fc00282df22461c04012866704d2119401b846d001100de0068269268a39fc25d90bd224611940134025800604fc6b58025005e00dc144959c8087144c7464037874e3a2a012c13f04ee00346b58d3301e6449400182cd026608f40ed828904d2011c0298f51199a0db4186842d1e920f4c7a98e7f006a000c1448d6b0a8a165c07387bb1eae3444891400d85460034001928517a6199c134815b000a094c22880cd0b7a018a004cf4d0512069a002c009036a472c4f881df00ea002c00280371432016ca4b8025016e214442b8a0b14221fdc89e887f0c124bd406d820904e603f4a73881d00da494c2c38337012e187a004c0052396010c04280a11e0207cc00480c70ec60caa050c0f10087472c050804f008619cc8ae812d08de114c002800b00063a5472b89771d2e3a24748885b0a8a03ec4029193105a3a1c0618e83294603b474640438142013c002800b2396481474a8e9b01ee2c642368e6704d23a4425c82c700863c9a07bc00500160f941f1803307e244e2050ce93000b002c9a280a1003a01b408486732396002c13b8005025a0f8c40e91e90b0e45b2050d1cb020e085c13b80050016000c1458283240a30ec00a949710a21fdc47c895b01ee02840bd816f0399043600593448213013c00594da820f26640dc40f794d205bc53040f1809e12ea076d12504ee0d0c8f440eba4c200ca074c3c70075037e00a802e8003000409240d5800203c2067c001059100160008004804f000401340cd80022b02064c00115f1031e0008ad48183000413740ad8002099a053c001104502960008956812700048fc408d80024662043c00114d9020e0008b3480fb00045a2407b80022c9203cc001169d01de000818a80eb000450d406180022dc202cc00116f1015e0008954807f00044ac4007a50a02b43f48007015a4d12006c2a300ae42a4006803f0192000a01fd0730b6a3a5c007906b02963c12006c00100ae42a48cb825315820164017803f0192000c007800d0d660b0c159814b200d00360008057232e094c5608059005e42a401f85b5001e00347428e95144e395a006c00100ae152c8cb825315820164017856d040a1f0443787bd101e00fc144806107a60034822406185121c04448851d040100fe02b91971d3641bc06483d3007e000a02cc0ed0c2a000a02bc057005e3d7407680030c2a0a8c09d40579eb23d747a58f610d66151c7338f5b00ae3d5c23683d900061c041e98f5300b23b7479e803508ca28c428a8f49110e54fc407849680b311340b082b080af3d747ad8e671e963d84359854708ae015c131847b02c201d46df40579ec23b742bf92211459015670687011c0d00fe430904a807700040ea403780020a12019c00104f100c6000820b05810056000821c801f00540078003006200cc9638e0d20e625ec1d9802f07a6412c430906e806702b494292c9232e00540198dfb095a42143fc8e0308aa381a019c003232e00cc72e83b1210a1fe482e845520d500ce0018d470f7a00cc8118861205500ce8168ffb0f920eac810957b07e227a47da9121009208441688fee806300c474d401580060a2400a91230063521c6cf401580064d4433382891cfe00c45e780150f8636ec43b8e9108ae01da018d0b1018d003e018802f000615342b682070f8221bc007861516da0ecc703400f802a00c401780030a9a15b410387c50f16011400786571c1241ac74b80f71b0a) (ReplayFast.packedGroup 6 0x5c00085f103c200547f1885123761d8c01980210ad64a0c0328209003a011c562401d802e003427480010066008400781e10ec600547f192830be2215c43f804b076200740368005004a0cd419d807f15690096274802103c23f8c42b913d08e6027c43f8763238221448dd91cf0b32022c0fa92830be2215441c8025024227ec18480448067007400684e903c2000400a8fe310a61ebc0c2845300ae070a00ec00d001e01b400b8001000a00740d5833f00fe06d44b481ae803b0c3400684e9002e00042f881e1002a3f8c42b887f227a21448dd885510721d8c00291cf016a11cc01091c1009607d4a1a808b0b3200b42a2914f076221b42e385b1003a009408e88df053d0096274873f08d20dc4062401d83c2064c4348260802f007400b80050356003c036818508a6003400087630ace2824184816300de2a7200bc033003a003c036800d03c2000400a84e91fc6215c89e88510fee1d8c005813516a2005c1828309000600940908163246a057c01c833b1659009600681e1002a287c50781b511be236c50689fb02d20cec9ba8963151600dc15b809f0099005e0c28453001e01b4019808516a204d400e800d03c2000400a84e91fc6214c3d795451de60cd400b82750049007601982f9007a003c036800d03c2000400a84e91fc6214c3d7818508a600fc5a89545066a009400e8057839a07cc9b140259692039450f401d804a539c007806d05f200fcaa2833516a200340f08001002a13a47f188510fee1d8c00e81b7141a283c508835502d21b749ba85ef05a5007601f8b51001a000400a81850ec6498412a87ff002e0072012c00f00da0be401f9545066a2d4401e8057004a2b1202bc0810ea1009600681e1000200542748fe310a61ebc4fd8025156900fe17c803f066a00140d5800d036e282201fc00f2a8a01b201ec00f009e01b2019c00f00da0014573813503220014573800f00da00340f08001002a13a47f188530f5e114c5948033155e00f40378a0a807b000400684e9032213fc505403780d202ca019c18500fe0cfc28b9363163d003e019803f007a00dc17c800d03c2000400a84e91fc621448dd818525ca015c022800f165101162f8802124da15aa019c03f007a00dc17c8033001a0784000801509d23f8c429888b25ca011202bc00125ca003c0e14045a9ce2d4459c80b9165900fe01b86ab007e06bc24e81b4807f0034000801509d2014c01f80450b061984ae540538af617b46bc403f801a0784000801509d23f8c01b803d007e242c48388531116001405c8ab5067e2d441988aae808b00340f08001002a13a47f18037007e242c48386ab000a011405295ca808b13a432d86b324ce040c6bc403f801a1aac42b887f00020054002849d0b12066446895cb0bda17ac32f865b0cc2237c46d918a807b00cc00681e1000200542748fe310ae21fc00281ab12322454575803d153a16240cc88d12b9617b42f5865f21d900f6a738028806f003400081e1159100ce00681e1000200542748fe310aa22540c28763006600f401580a905f200da01ec001001a078400a84e91fc6215444a818508a61a4416786ab010a09b418586bb1de6162426940378002005400692e526ae003c50f4033801a0784000801509d23f8c42a8895005600340008763000a5234504402b8b0e0002014c001000a161c0604001802a0014064800d00020d3401980588003003403b80050192002c000806d0ec200a4148807504aa4e144288037041200ac043960523960be40518058805701dc0f3802b00f62d44a7392f500fa020c03c835302d20514295402b805601da01bd38510a246ec03b94a10106539c03d80b5053900a6006800100da01dc0148074800301dc00280c900fe04d4066807500de02046fc8001016a01ec5a892a3014d00060068005019204d402c807500fe01dc0f385ad000100ce02b803f00ee0cfc1a5807d025e021a015c0b50b6100a606681e70126044200ec09b141d006600e9194802700342d88a1e801b00dc0198b4d007a01840dc8a1900260034036855729ce2ee4591400d80c200f417c92e516ea1d6c02d8a6b00a606e49b3807f0eda072419f8b430dba05a400c8b33001a0514591926104aa258c3fd87fd0f4a20f43d9802b16b2007c12b807116c2032c8c78697091e033ca56815c803301840dc94e72c52466c59182b5041217c46b28d068027286401e82f9157e12741ba8a19007a2afc24e813516ea062434f876d0372016c535805300662d3417c80151686263c36e8169008a02d4591860924c20064b148921116e0c9c0098028808b01144c9405b96ba00f2029c1b903c62862022c3cd0f1d00ce1f38032808715ac024808b005a024201ec043007a0202021c043007a018455f858b1c1100f601e8061002a06e41848a1900e601b201ec03d0286010e0dc8071143100f6029803d03f604cc51d403d80a60114032814f1de6401401e804280a701b40308015037201cc50c404580a6114c022405388a652ca022d35d0175010e0278b7500ca053c030894d12a206e40058b59095e2d8450c808120ee051c11687a310760dec7bf875b081e0df46948f6f1ee231cc40283850afa183c2db885f01ea123201bc00515ed00ae18686f514d6263c012c1690741003e22980850d5603840f9864f1d5e572c22980850dea)))) (q (q (ReplayFast.packedGroup 6 0x2cbc5a892a30c122cb4157964114bd007600b801d004a00ac09a830b25c900ae0068001238a215c89e81e700562d4c01c81388057000400b8b51169200348e28851107e08bc1dc86df078e2dba012c017003a265c5a8800d00024714428883f10ae079c0128a610056298c11783b9078e1b7c534402ba27a083409c4025803a005c5a8800d0002471442b913d10a220fc14d800f002a009455a802b167602dc4c98a0e805708bc1dc83c7254a2d02012d1c510a6222c3d788510fee079c3b186dd2a8e58fc9b187ff1a0e0cec45991d7013e03e466982b90fb61f643cf8877025219a400cc0192941007600b8b51001a00048e2885311161ebc42a87f310a2079c0078015003a00ac036876d126e4a8c9b380270612072400f8257004a1a5c5b38a6704ea2cfa012c01716a200340f38001238a214442a87f310a61ebc445801d005601b449b92a300fe0cd4007802706124d9c0e4876d003e095c01682e103ee00945b38a67167e251415b8032804b003400091c510aa1fcc00e801716a2079c42888530f5e222c015806d126e4a8c03f8335001e009c184936703921db400f8257005a0514170822d107a005400286d109220dc40808025169229c47308389013e027465d8f5a804b04040068001238a214c4458855102621440078763002a00945309383083a01c469d85bb0c1e1b341db4025820219041b881f7001a003c0008763001600cc04a87ed013620cc00180251bd900ce8e288530f5e079c028811f26c500b60068001238a214c44587af10aa20f40f38763141e287c4f88a152706551c36e93630da216ec04f8441175900ae00b8015001a1a44a5088df01ba000400a86ab002e2d44929829b001a002c4ef80292aa22782014c7f70ec6551c36e8d072c7e107419d87ff0cba475c31c808e803b08244988209001a00048e288510536003c00a806d0d22006400b92f516a2003400087630016283c50885ef083a287c1a6872518f900663488355238a214c4458855112a1fcc3d288510ec60bfc16e933f246a04c4a46863901f201ac2c1820f0f9e1f343cf88770fd604ac33582bd07be58fa00bc005035628240388005000200340d58a09002e01b409b8a9d00320054010823729ce2b9a00bc005141200340d580010032471442b913d0ec6005400b8a49003a0cd403f8a5301b6064c04d401d809e001457e801d002e29243558a09001a06ac0008019238a214c3d788510fee079c48a8919001e009457a802915da341c9b180f92a8e00d40284029800a06ac000800d253e4a7457783b90b5500962db85bb238a214c44587af10a220fc4108bc1178a1b6c5ca92a5006a046404e91d70afe18dc443880f105a217c3b8943708660e3461e401d8016000a00bc76d000a282400681ab000200648e28857227a079c0078af10ec600540c281eb002e2bf49b38a9d14a6036c00e80d10cae2634ae88a5b247e2bca00ec005035628240008015001a00648e28857227a264c0588afd10aa204c00785bb173a162c1db4019803207ac0c2800d000a06ac0f3800f15e20004504801d002e23fc0bb80e315e6051c92e88550f4a4d9c529927302b900760028a090356000400a806d01fe007417c8072803b0064007800515e247c447f8cb70e8248c200cc005001a29244b984df15ea00140058769003201b48ca865703560004006802b2b95003e0028029005a2a7400681ab0002003c03681371411003e00e802d001e00140148a49001a00043b1801514760fec5048a5305f24ddc575401d800a00a40068025000206ac8e288531116003c5248763066a472c1a08afd15da1b749c185b7000a00a40168a9d001a009400081ab238a215c89e88550f4a079c00e800f002a2824529899301b6138c0de825d006a0572016c005003a00a4573800f1492003448091cb29ce01b457e81bb15d500a600680250002003c06e817f238a215c89e81e711e223b42298015000a02144f88029146e083404080371326036c07780b11d4e046c055402981ba003c00e8a5916a22984002802900da005c53886dd001a27c4012800102fe471442a883d0f4a079c03f94e706120cd452f924b028a195c5d4845f0da216045334029801a003c06e89f1004a00040bf91c510aa225400e8a59002a04dc51b94e714be277c1ed82ff10d60824538865701a631f2008c1eb069606b40088104804b003c229800d09ce136c014802d004a29c2014c00d09ce003c0028a4923962bf200ec00f000a003400e84db005200b48e58a48805b550437291cb14d100a6006801d09ce003c229800514e22bf4012d219119d007614d801d00da00a40008015003a01b4006850710ae21fc22d88512376003c005802502fe28dc8e78255008a0a4417c8335069a142c53840258002005400e806d001a141c42b887f08b621448dd800b069617d40f581af036a581486981e505f20c0c0e1911b03810076000800f001a1d8c00a8005003a06ac0bf834b029206d403f83fb05f207041399376803b00042f8800d0ec600540f391c5188e00849418851186649a403291bb0a8a15ac104801d004a011c51b4025869601fc139401d800217c48dd856b0092473c2cc81f50fee00b400280170eda00343b18a4912322bf454e830923ee010c5eb841d066a096a00bc05f026a0d3c524400f807a0034274800f00da) (ReplayFast.packedGroup 5 0x7442891c503fa486450b401d8002004450585f106ae236c46f800d03ce005c3b18015000a10741548a0f0df60cfc0854019801a0be400b80010ec6006400d929b03010066000800d09d62ee4008800f0002005400680191639006e0088001002a003447888ed00362962008c025003e0be400b834d003a004400680010ec6009a00fc017004a0d3400e800b002200b400a800d004629c426f8b6f005e539c00f8b3900da4d5c50f402f802e00941a68023003a00340088001158a00bc0368137143d00be00a802f158a003453884df16de00b43b6808103fa00e41b48df7038e0bec59c8d7701d205d2011c017004a0d3400e800b002200b400684eb00460b6c001803100da1db404081fd041a0da46fb805503920bec33c867114be068c21e8c548063007400b8001001a13ac012802305b60d34008813703f9008e0058017003a0044011800d09d600941a6802d002a539c52f801f00da4d5c0fe401fa6ce07140e491ab003e4f5c6604025803a002c00b8011005a2d440008015001a0a4412a802525ca55144ae81fd00da082409b94a117fe539c59c84eb13bd00b600b800f001a299426f84eb16ae1cbc5af402585f2002c00b8291003a004401287250c1202340fe802d00da000400a8072805b002c00b829104aa2d4400a807f15322ffa012c2f9002e0074008800d00021d8c0128135004f086c0fe4025802e002c148826504aa0094016872718fa0c2c1108214804b01b417c8017003a00445a8800d00021d8c00a81fd026e4e145ff885529ce1e9406c92cd06220102008d2a3197258141a580110e8a3e745f681ac803b00dc00e8015004e00943b6869f2c520c148cd802f0daa32f401d80eb015a18241934025804e005c5a88037004a00f44fd802b158a2ad4483890b001a00048e288530f5e079c0188a37013e4d8c19d811900a100f60368027002e2d4401b801d001a00048e2885710fe214c44587af10a20a6c0f38015026e234439c85e92632287c46f8a0f00521bac4f84027804a0034000800f1572009c0368137142500de43e8016804b539c00ec017001e002c00e8b31004a2ce409a92e5061600b61a691c90392550439386e10cf63302012c00d0002471400e893510a6222c3d788510536079c00b8763002a2834012806d16a22cb436e865d005a297c01495472c7e1ffc346868b116100b600b800f166200aeb028cb90e8a44a47ce8231030100960068001238a0074012802b1202297a015c00d0002471400e8025126a24cc42987af03ce005c5a8807f165a0cd49b181190065009642b913d001a079c00b8001002a2acc506813700de264c03691a5015e)) (q (ReplayFast.packedGroup 4 0x5c0008015001a06441ab85f1036a07949c2885710fe116c0d781eb2c0a0d2c86983030352070c0e0817b0d2214ea003c01700220d340038009016a00040068763002a004a008c01700120004006800b052209548e781b10fc900260038011002e000400a800d00162ca409a834d00da282c09b9385155e21545678895163a2e6c0984007803200340f380010ec60054002800b000616dc00383570be202d400d801d09d633bc0048c470042214442e9283013e02748dd890b120e03142b580d713f5006e00386f5003500760008007003200340f387632b8a28da00dc01700020054006800b25460d2c90c806d052209548e787e510b247149c28a16800f002c008801700362964b02834b0302001c2e7401b803200342758011155e282c03780668033004400b800d00021d8c00a801900da4a8c03f8335067e006c495892f1416296458f84eb02d200cc08c873e803700640368309002e4a8c37a800d00021d8c00a801b10b247149c081fc803717c43f293050ad500660008015001a00749c2885311161ebc42891bb0032005cb02801103ce002c00d84eb008a24bc00f80292a922c7a00fc00d03ce000439c955e803b005c00c96050dea0044000800d141607f48e288512376011200cc0170dea0004006800b0606006450680030d22) (q (ReplayFast.packedGroup 3 0x4522004c00703860054006801102fe33bc42a87a5000a0c2418281af03822e3c0da4005802e002495180090d5600040058003000e070c2dd8013002e003c00a8005001a05fc0f084eb19de214442987f70f5e222caa28335067e073405e86dd1a0e4d8c8eb803502f1002600380010016000c006806d001205fc00c801b8536000400381c30b76004c0eb8017002a00340bf81e109d633bc029885110a61fdc3d7888b16a2073405e8d07005218f4458401983c250340c84013800e004c01b81c280270034003801102fe005c00a800b151655240e6401180124a8c00b4009800e002400781d10056005a004c06d000e) (ReplayFast.packedGroup 1 0xb887d0016000c0038001002a00340e1800505f200440bf8cef10aa214442b889510fe0024036801b03220d5c05f845b035e0c0c0e0869107be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32406 : (runProg 6 (evenMask 217) (s32406,get4 s32406 0) p32406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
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
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6209 := (m.poolC false [17, 40] [30] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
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
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h70 h76 h82 h88 h90 h96 h100 h102 h110 h112 h116
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s32406 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R (R Z7505 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R Z886 u26 26),(R Z4932 u76 76),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2027,Z6024,Z2027,Z2027⟩,⟨(R u127 Z2846 127),(R (R Z6799 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3830,(R Z7668 u44 44),(R (R Z191 u76 76) u100 100)⟩,⟨Z1085,Z5176,Z1085,Z1085⟩,⟨(R Z2183 u110 110),(R Z6204 u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3014 u90 90),(R Z6945 u70 70),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4176 u112 112),(R (R Z7837 u110 110) u116 116),(R u1 Z426 1)⟩,⟨Z1414,Z5396,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6488,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3194,(R (R (R Z7090 u24 24) u44 44) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),(R Z4658 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1757 102),(R Z5694 u112 112),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u36 Z2657 36),(R (R Z6691 u110 110) u116 116),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3327,(R Z7255 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3680,(R (R Z7522 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z961,(R (R Z5032 u76 76) u112 112),Z961,Z961⟩,⟨(R u102 Z2060 102),(R Z6068 u70 70),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2888,Z6832,Z2888,Z2888⟩⟩,⟨⟨Z261,Z3873,Z7712,Z261⟩,⟨(R Z1154 u24 24),Z5200,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2230,Z6264,Z2230,Z2230⟩,⟨(R u127 Z3056 127),(R (R Z6978 u70 70) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z472,Z4282,Z472,Z472⟩,⟨Z1482,(R (R Z5424 u26 26) u90 90),Z1482,Z1482⟩,⟨(R u49 Z2524 49),(R Z6555 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3225,Z7145,Z3225,Z3225⟩⟩,⟨⟨Z703,(R Z4744 u76 76),Z703,Z703⟩,⟨(R u36 Z1819 36),Z5846,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2724,(R (R Z6727 u70 70) u110 110),Z2724,Z2724⟩,⟨Z3420,(R (R Z7279 u82 82) u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R (R Z7540 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z990,(R Z5069 u112 112),Z990,Z990⟩,⟨Z2116,(R (R Z6116 u24 24) u88 88),Z2116,Z2116⟩,⟨(R u49 Z2932 49),(R Z6864 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3976 u76 76),(R (R Z7760 u44 44) u116 116),(R u79 Z331 79)⟩,⟨Z1274,(R (R Z5232 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2301,(R (R Z6359 u24 24) u88 88),Z2301,Z2301⟩,⟨Z3101,(R (R Z7017 u44 44) u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4395 u26 26) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u96 Z1529 96),(R (R Z5527 u26 26) u90 90),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2540 113),Z6600,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3248 127),(R (R Z7185 u82 82) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4795 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1894 u38 38),Z5890,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2775,(R Z6751 u82 82),Z2775,Z2775⟩,⟨Z3491,(R (R (R Z7317 u24 24) u88 88) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,(R (R Z7556 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1051,(R (R Z5103 u26 26) u90 90),Z1051,Z1051⟩,⟨Z2153,Z6163,Z2153,Z2153⟩,⟨Z2979,(R (R Z6896 u44 44) u70 70),Z2979,Z2979⟩⟩,⟨⟨(R Z379 u24 24),(R (R (R Z4068 u26 26) u76 76) u90 90),(R (R Z7808 u44 44) u110 110),(R Z379 u24 24)⟩,⟨Z1367,(R Z5309 u112 112),Z1367,Z1367⟩,⟨Z2354,(R (R Z6395 u24 24) u88 88),Z2354,Z2354⟩,⟨(R u127 Z3151 127),(R Z7045 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4415 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2594,(R Z6643 u116 116),Z2594,Z2594⟩,⟨(R u63 Z3270 63),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4888,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),Z5991,(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨(R u102 Z2796 102),(R (R Z6779 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3538,Z7442,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R (R (R Z7509 u24 24) u88 88) u116 116),(R u1 Z12 1)⟩,⟨Z917,(R (R (R Z4938 u26 26) u76 76) u90 90),Z917,Z917⟩,⟨(R u36 Z2035 36),(R (R Z6035 u70 70) u82 82),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2852 127),(R (R (R Z6803 u24 24) u88 88) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3845,Z7677,(R u1 Z195 1)⟩,⟨Z1095,Z5184,Z1095,Z1095⟩,⟨(R Z2188 u110 110),(R Z6212 u82 82),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3018,(R (R (R Z6949 u24 24) u70 70) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4198 u26 26) u90 90),(R (R Z7844 u44 44) u110 110),(R u65 Z441 65)⟩,⟨(R u96 Z1438 96),Z5401,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2476 u44 44),Z6503,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3198,(R (R Z7094 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z679,(R Z4696 u112 112),Z679,Z679⟩,⟨(R u36 Z1774 36),(R Z5824 u112 112),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2665,(R Z6713 u70 70),Z2665,Z2665⟩,⟨Z3376,(R (R Z7261 u82 82) u110 110),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,(R (R (R Z7526 u24 24) u44 44) u88 88),(R u65 Z34 65)⟩,⟨Z967,(R (R Z5047 u76 76) u112 112),Z967,Z967⟩,⟨Z2083,(R Z6080 u70 70),Z2083,Z2083⟩,⟨(R (R Z2908 u88 88) u116 116),Z6839,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R Z271 u38 38),Z3877,(R (R Z7723 u44 44) u110 110),(R Z271 u38 38)⟩,⟨Z1174,Z5205,Z1174,Z1174⟩,⟨Z2238,(R Z6280 u110 110),Z2238,Z2238⟩,⟨(R u127 Z3063 127),(R Z6985 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4310,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1493,(R (R Z5430 u26 26) u90 90),Z1493,Z1493⟩,⟨(R u113 Z2528 113),Z6568,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3229 u110 110),(R Z7154 u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4754 u26 26) u90 90),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u36 Z1825 36),(R Z5853 u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2733 113),(R Z6731 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3437,(R (R (R Z7284 u44 44) u82 82) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3746,(R (R Z7544 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5074 u26 26) u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2130,Z6136,Z2130,Z2130⟩,⟨(R u113 Z2947 113),(R Z6870 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z3994 u26 26) u90 90),(R Z7767 u116 116),(R u79 Z341 79)⟩,⟨(R Z1285 u90 90),(R Z5243 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2318,(R (R Z6371 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3113,(R (R Z7023 u70 70) u110 110),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4402 u26 26) u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1536,(R (R Z5531 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u49 Z2544 49),(R Z6611 u44 44),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3253 127),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4818 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1900 102),(R Z5955 u70 70),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2779 u38 38),(R Z6756 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3498,(R (R Z7399 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z147,Z3794,(R (R (R Z7560 u24 24) u44 44) u88 88),Z147⟩,⟨Z1058,(R (R Z5110 u26 26) u90 90),Z1058,Z1058⟩,⟨(R Z2158 u44 44),(R Z6176 u82 82),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2989 u26 26),(R (R Z6905 u70 70) u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z401 u70 70),Z4122,(R Z7815 u116 116),(R Z401 u70 70)⟩,⟨Z1375,Z5326,Z1375,Z1375⟩,⟨Z2361,Z6412,Z2361,Z2361⟩,⟨(R u127 Z3162 127),(R (R Z7049 u82 82) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4422,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2598 49),(R Z6659 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7231 u82 82),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4898 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1978,Z5999,Z1978,Z1978⟩,⟨Z2806,Z6784,Z2806,Z2806⟩,⟨Z3553,(R Z7481 u44 44),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R (R Z7514 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z941,(R (R (R Z4971 u26 26) u76 76) u90 90),Z941,Z941⟩,⟨Z2039,(R (R (R Z6047 u24 24) u70 70) u88 88),Z2039,Z2039⟩,⟨Z2865,Z6819,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z211 1),Z3854,Z7690,(R u1 Z211 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5188 u112 112),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2214 u44 44),(R (R Z6220 u82 82) u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3025 63),(R (R (R Z6953 u24 24) u70 70) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4242,(R Z7848 u44 44),(R u65 Z450 65)⟩,⟨Z1466,Z5407,Z1466,Z1466⟩,⟨(R u49 Z2509 49),Z6536,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3208,Z7121,Z3208,Z3208⟩⟩,⟨⟨Z686,(R Z4718 u112 112),Z686,Z686⟩,⟨Z1808,(R Z5833 u112 112),Z1808,Z1808⟩,⟨Z2700,(R Z6718 u70 70),Z2700,Z2700⟩,⟨Z3393,(R (R Z7267 u44 44) u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,(R (R Z7530 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z973,(R (R Z5053 u76 76) u112 112),Z973,Z973⟩,⟨Z2105,(R (R Z6091 u70 70) u116 116),Z2105,Z2105⟩,⟨Z2912,Z6846,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z302 15),Z3881,(R Z7736 u44 44),(R u15 Z302 15)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5214,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R (R Z2289 u100 100) u112 112),(R (R Z6295 u24 24) u88 88),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3084,(R (R Z6997 u70 70) u110 110),Z3084,Z3084⟩⟩,⟨⟨Z503,(R (R Z4316 u26 26) u90 90),Z503,Z503⟩,⟨(R Z1497 u95 95),(R (R Z5514 u26 26) u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2532 113),Z6576,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3235 63),(R (R Z7163 u44 44) u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4770 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1834 36),(R Z5864 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2744 113),Z6739,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3455,(R (R Z7290 u82 82) u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R (R (R Z7548 u24 24) u88 88) u110 110),(R u1 Z104 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5084 u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2135,Z6144,Z2135,Z2135⟩,⟨(R u113 Z2956 113),(R Z6877 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,Z4018,(R (R Z7787 u44 44) u110 110),Z349⟩,⟨Z1343,(R Z5288 u112 112),Z1343,Z1343⟩,⟨(R Z2342 u110 110),(R (R (R Z6383 u24 24) u44 44) u88 88),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3120,(R (R (R Z7028 u44 44) u70 70) u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4407 u26 26) u90 90) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1551 u90 90),(R (R Z5564 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2548 49),(R Z6619 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3258 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4823 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,(R Z5963 u82 82),Z1923,Z1923⟩,⟨(R u102 Z2787 102),(R (R Z6760 u82 82) u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3506,(R (R Z7403 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3814,(R (R (R Z7564 u24 24) u88 88) u116 116),(R u36 Z159 36)⟩,⟨Z1072,(R (R Z5114 u26 26) u90 90),Z1072,Z1072⟩,⟨Z2166,(R Z6184 u82 82),Z2166,Z2166⟩,⟨Z2994,(R (R (R Z6912 u44 44) u70 70) u82 82),Z2994,Z2994⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z4135 u26 26) u90 90),Z7822,(R (R Z405 u70 70) u88 88)⟩,⟨(R Z1389 u95 95),(R (R Z5333 u26 26) u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2370 u38 38),(R Z6431 u44 44),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3166 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4498 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5581 u26 26) u90 90) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6672,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3317,(R Z7236 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2004,Z6007,Z2004,Z2004⟩,⟨(R u63 Z2815 63),(R Z6789 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3572,(R (R Z7494 u24 24) u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R (R (R Z7518 u24 24) u88 88) u110 110),(R u65 Z24 65)⟩,⟨Z951,(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),Z951,Z951⟩,⟨(R u36 Z2049 36),(R Z6059 u70 70),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2882 u24 24),(R Z6826 u116 116),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z239 65),Z3862,Z7698,(R u65 Z239 65)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z5192,(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2223,Z6248,Z2223,Z2223⟩,⟨(R u127 Z3045 127),(R (R (R Z6957 u24 24) u70 70) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z460,(R (R Z4259 u26 26) u90 90),Z460,Z460⟩,⟨Z1473,(R Z5414 u112 112),Z1473,Z1473⟩,⟨(R u49 Z2515 49),Z6547,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3216,(R Z7134 u116 116),Z3216,Z3216⟩⟩,⟨⟨Z691,(R Z4733 u76 76),Z691,Z691⟩,⟨(R Z1813 u100 100),(R Z5839 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2707 49),(R Z6722 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3399,(R (R Z7273 u44 44) u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R (R (R Z7535 u24 24) u88 88) u110 110),(R u1 Z42 1)⟩,⟨Z980,Z5060,Z980,Z980⟩,⟨Z2110,(R Z6103 u82 82),Z2110,Z2110⟩,⟨(R u49 Z2921 49),(R Z6853 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3885,(R Z7749 u44 44),(R u15 Z315 15)⟩,⟨Z1248,(R (R Z5228 u26 26) u90 90),Z1248,Z1248⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6344,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R Z3095 u44 44),(R Z7010 u70 70),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4374 u26 26) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1509,(R (R Z5520 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u113 Z2536 113),(R Z6587 u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3241 63),(R Z7171 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4780 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,(R Z5869 u112 112),Z1871,Z1871⟩,⟨Z2757,(R Z6744 u110 110),Z2757,Z2757⟩,⟨Z3465,(R (R Z7312 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R (R (R Z7552 u24 24) u44 44) u88 88),(R u65 Z118 65)⟩,⟨Z1031,(R (R Z5088 u26 26) u90 90),Z1031,Z1031⟩,⟨Z2143,(R Z6152 u44 44),Z2143,Z2143⟩,⟨Z2966,(R Z6889 u70 70),Z2966,Z2966⟩⟩,⟨⟨Z375,(R Z4050 u76 76),Z7797,Z375⟩,⟨Z1351,(R Z5303 u112 112),Z1351,Z1351⟩,⟨Z2347,(R (R (R Z6388 u24 24) u88 88) u110 110),Z2347,Z2347⟩,⟨Z3124,(R (R Z7035 u70 70) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4411 u26 26) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u96 Z1644 96),(R (R (R Z5568 u26 26) u90 90) u112 112),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2572 113),Z6631,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3265 63),(R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4879 u112 112),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u102 Z1962 102),Z5979,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2792,(R (R Z6765 u24 24) u88 88),Z2792,Z2792⟩,⟨Z3522,(R (R Z7409 u24 24) u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z179,Z3826,Z7645,Z179⟩,⟨Z1081,Z5167,Z1081,Z1081⟩,⟨Z2176,(R Z6196 u82 82),Z2176,Z2176⟩,⟨Z3005,(R (R (R Z6918 u24 24) u70 70) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z414 1),Z4158,(R (R Z7827 u110 110) u116 116),(R u1 Z414 1)⟩,⟨Z1394,(R (R Z5337 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6460,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3183,(R (R Z7086 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z656 79),Z4646,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5585 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2645 u116 116),(R (R Z6680 u44 44) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3323,(R (R Z7245 u82 82) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4921 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,(R Z6013 u110 110),Z2015,Z2015⟩,⟨(R u127 Z2834 127),(R (R Z6795 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3591,(R (R Z7500 u24 24) u88 88),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R (R Z7506 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z887,(R (R Z4933 u76 76) u112 112),Z887,Z887⟩,⟨Z2028,Z6028,Z2028,Z2028⟩,⟨(R u127 Z2847 127),(R (R Z6800 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3831,(R Z7669 u110 110),(R (R Z192 u76 76) u100 100)⟩,⟨Z1086,Z5177,Z1086,Z1086⟩,⟨(R Z2184 u110 110),(R Z6207 u82 82),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3015 u90 90),(R (R (R Z6946 u24 24) u70 70) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4186,(R Z7839 u110 110),(R u65 Z434 65)⟩,⟨(R u96 Z1425 96),Z5398,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6492,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3195,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3195,Z3195⟩⟩,⟨⟨Z669,(R Z4660 u112 112),Z669,Z669⟩,⟨(R Z1762 u100 100),Z5818,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2658,(R Z6695 u110 110),Z2658,Z2658⟩,⟨Z3328,(R Z7257 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,(R (R Z7523 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z964,(R Z5037 u76 76),Z964,Z964⟩,⟨Z2066,(R Z6071 u70 70),Z2066,Z2066⟩,⟨Z2899,(R Z6834 u44 44),Z2899,Z2899⟩⟩,⟨⟨Z268,Z3874,(R Z7713 u44 44),Z268⟩,⟨Z1167,Z5202,Z1167,Z1167⟩,⟨Z2235,Z6268,Z2235,Z2235⟩,⟨(R u127 Z3057 127),(R Z6980 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4294,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1483,(R (R (R Z5427 u26 26) u90 90) u112 112),Z1483,Z1483⟩,⟨(R u113 Z2525 113),(R Z6559 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3226 u110 110),(R Z7149 u116 116),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z709,(R (R Z4747 u76 76) u112 112),Z709,Z709⟩,⟨(R u36 Z1821 36),(R Z5848 u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2727 113),(R (R Z6728 u70 70) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3432,(R (R Z7280 u82 82) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R (R (R Z7541 u24 24) u44 44) u88 88),(R u65 Z65 65)⟩,⟨(R Z991 u24 24),Z5070,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2119,Z6127,Z2119,Z2119⟩,⟨(R u113 Z2940 113),(R Z6865 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3978,(R Z7762 u44 44),(R u79 Z334 79)⟩,⟨Z1280,(R (R Z5233 u26 26) u90 90),Z1280,Z1280⟩,⟨Z2303,(R (R Z6363 u24 24) u88 88),Z2303,Z2303⟩,⟨Z3107,(R (R Z7018 u70 70) u110 110),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4396 u26 26) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u96 Z1530 96),(R (R (R Z5528 u26 26) u90 90) u112 112),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2541,Z6603,Z2541,Z2541⟩,⟨(R u127 Z3249 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4799 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1896 u38 38),Z5902,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2776 u38 38),(R Z6752 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3493,(R (R Z7318 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u110 110),(R u65 Z130 65)⟩,⟨Z1052,(R (R Z5107 u26 26) u90 90),Z1052,Z1052⟩,⟨Z2154,Z6164,Z2154,Z2154⟩,⟨Z2986,(R (R Z6897 u70 70) u110 110),Z2986,Z2986⟩⟩,⟨⟨Z386,(R Z4102 u76 76),(R (R Z7809 u44 44) u116 116),Z386⟩,⟨Z1369,Z5311,Z1369,Z1369⟩,⟨Z2355,(R (R Z6399 u24 24) u88 88),Z2355,Z2355⟩,⟨(R u127 Z3152 127),(R Z7046 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4416 u26 26) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R (R Z5574 u26 26) u90 90),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u49 Z2595 49),Z6647,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3272 63),(R Z7228 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4890 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),Z5992,(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u102 Z2798 102),Z6780,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3540,Z7444,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3639,(R (R Z7510 u24 24) u88 88),(R u1 Z15 1)⟩,⟨Z922,(R (R (R Z4952 u26 26) u76 76) u90 90),Z922,Z922⟩,⟨(R u36 Z2036 36),(R (R Z6036 u70 70) u82 82),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2855,(R (R Z6804 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R Z7683 u110 110),(R u1 Z200 1)⟩,⟨Z1096,Z5185,Z1096,Z1096⟩,⟨Z2189,(R (R Z6215 u44 44) u82 82),Z2189,Z2189⟩,⟨(R u63 Z3019 63),(R (R (R Z6950 u24 24) u70 70) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4199 u26 26) u90 90),(R (R Z7845 u44 44) u110 110),(R u65 Z446 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5402,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2477 u44 44),Z6504,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3199,Z7107,Z3199,Z3199⟩⟩,⟨⟨Z680,Z4701,Z680,Z680⟩,⟨Z1783,(R Z5828 u112 112),Z1783,Z1783⟩,⟨(R u36 Z2666 36),(R (R Z6714 u70 70) u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3378,(R (R Z7262 u82 82) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3692,(R (R (R Z7527 u24 24) u88 88) u110 110),Z35⟩,⟨Z969,(R Z5049 u76 76),Z969,Z969⟩,⟨Z2095,(R (R Z6083 u44 44) u70 70),Z2095,Z2095⟩,⟨(R Z2909 u88 88),Z6841,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z272 u38 38),Z3878,(R (R Z7724 u44 44) u116 116),(R Z272 u38 38)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5206,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2240,(R Z6284 u116 116),Z2240,Z2240⟩,⟨Z3071,(R (R Z6987 u44 44) u70 70),Z3071,Z3071⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4313 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1494 u95 95),(R Z5495 u112 112),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2529 113),Z6571,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3232 63),(R Z7155 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4761,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u36 Z1828 36),(R Z5857 u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2738 113),Z6733,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3439,(R (R Z7285 u44 44) u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3747,(R (R Z7545 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5080,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2131,Z6139,Z2131,Z2131⟩,⟨(R u113 Z2952 113),(R (R Z6874 u44 44) u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z3995 u26 26) u90 90),Z7770,(R u79 Z343 79)⟩,⟨(R Z1286 u90 90),Z5246,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2319,(R (R Z6375 u24 24) u88 88),Z2319,Z2319⟩,⟨Z3116,(R (R Z7024 u70 70) u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4404 u26 26) u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u96 Z1540 96),(R (R Z5559 u26 26) u90 90),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u49 Z2545 49),(R Z6612 u44 44),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4819 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1901 102),(R Z5956 u70 70),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2781,(R Z6757 u82 82),Z2781,Z2781⟩,⟨Z3501,(R (R Z7400 u24 24) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z152,Z3808,(R (R (R (R Z7561 u24 24) u88 88) u110 110) u116 116),Z152⟩,⟨Z1063,(R (R (R Z5111 u26 26) u90 90) u112 112),Z1063,Z1063⟩,⟨(R Z2162 u44 44),(R (R (R Z6177 u24 24) u82 82) u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2990 u26 26),(R (R Z6908 u70 70) u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4126,(R Z7816 u116 116),(R (R Z402 u70 70) u88 88)⟩,⟨Z1376,(R (R Z5327 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2364,Z6416,Z2364,Z2364⟩,⟨(R u127 Z3163 127),(R (R Z7050 u82 82) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4458,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5578 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2609 49),(R Z6660 u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3295 127),(R Z7232 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4900 u112 112),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1998,Z6000,Z1998,Z1998⟩,⟨(R u63 Z2808 63),Z6785,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3559,(R (R Z7483 u110 110) u116 116),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R (R Z7515 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z948,(R (R (R Z4972 u26 26) u76 76) u90 90),Z948,Z948⟩,⟨Z2040,(R (R (R Z6048 u24 24) u70 70) u88 88),Z2040,Z2040⟩,⟨Z2870,Z6821,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z213 1),Z3858,(R Z7692 u44 44),(R u1 Z213 1)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z5189 u112 112),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2217,(R (R Z6223 u82 82) u116 116),Z2217,Z2217⟩,⟨(R u63 Z3031 63),(R (R (R (R Z6954 u24 24) u44 44) u70 70) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4250,(R (R Z7850 u110 110) u116 116),(R u65 Z452 65)⟩,⟨Z1468,(R Z5408 u112 112),Z1468,Z1468⟩,⟨(R u49 Z2510 49),Z6539,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3210,(R Z7123 u44 44),Z3210,Z3210⟩⟩,⟨⟨Z688,(R Z4720 u112 112),Z688,Z688⟩,⟨Z1809,(R Z5834 u112 112),Z1809,Z1809⟩,⟨(R u49 Z2701 49),(R Z6719 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3394,(R (R Z7268 u82 82) u110 110),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3704,(R (R Z7531 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z974,Z5057,Z974,Z974⟩,⟨Z2107,(R (R Z6092 u70 70) u116 116),Z2107,Z2107⟩,⟨(R u49 Z2914 49),Z6849,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3882,(R Z7738 u116 116),(R u15 Z305 15)⟩,⟨(R Z1181 u95 95),(R (R Z5222 u26 26) u90 90),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z6296 u24 24) u88 88),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3086,(R (R Z6998 u70 70) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4369 u26 26) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1499 u95 95),(R (R (R Z5517 u26 26) u90 90) u112 112),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2533 113),Z6579,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3237 63),(R (R Z7164 u44 44) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4772,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1837 36),(R Z5865 u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2745 113),Z6740,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3456,(R (R Z7308 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R (R (R Z7549 u24 24) u88 88) u116 116),(R u65 Z115 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5085,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2136,Z6147,Z2136,Z2136⟩,⟨(R u113 Z2958 113),(R Z6881 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,(R Z4034 u112 112),(R (R Z7788 u44 44) u116 116),Z353⟩,⟨Z1345,(R Z5294 u112 112),Z1345,Z1345⟩,⟨(R Z2343 u110 110),(R (R (R Z6384 u24 24) u44 44) u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3121 u116 116),(R (R Z7029 u44 44) u70 70),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4408 u26 26) u90 90) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5565 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z6623,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4824 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1951 102),(R Z5964 u82 82),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2789 102),(R (R Z6761 u82 82) u116 116),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3510,(R (R Z7404 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3816,(R (R (R Z7565 u24 24) u88 88) u116 116),(R u36 Z160 36)⟩,⟨Z1074,Z5122,Z1074,Z1074⟩,⟨Z2170,(R Z6185 u82 82),Z2170,Z2170⟩,⟨Z2997,(R (R (R Z6913 u70 70) u82 82) u110 110),Z2997,Z2997⟩⟩,⟨⟨Z406,(R (R Z4136 u26 26) u90 90),(R (R Z7823 u44 44) u110 110),Z406⟩,⟨(R Z1390 u95 95),(R (R Z5334 u26 26) u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2372 u38 38),(R Z6432 u44 44),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3175,(R (R Z7083 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),Z4510,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5582 u26 26) u90 90) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),(R (R Z6675 u44 44) u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3318,(R Z7238 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4916 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2006,Z6008,Z2006,Z2006⟩,⟨(R u63 Z2820 63),(R Z6790 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3575,(R (R (R Z7497 u24 24) u88 88) u110 110),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,(R (R (R Z7519 u24 24) u88 88) u116 116),(R u65 Z25 65)⟩,⟨Z952,(R (R (R Z4976 u26 26) u76 76) u90 90),Z952,Z952⟩,⟨Z2050,(R Z6063 u70 70),Z2050,Z2050⟩,⟨(R Z2883 u24 24),Z6827,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z244 u70 70),Z3863,(R Z7701 u110 110),(R Z244 u70 70)⟩,⟨Z1129,Z5193,Z1129,Z1129⟩,⟨Z2224,Z6256,Z2224,Z2224⟩,⟨(R u127 Z3049 127),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z463,(R (R Z4260 u26 26) u90 90),Z463,Z463⟩,⟨Z1478,Z5415,Z1478,Z1478⟩,⟨(R u49 Z2517 49),Z6548,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3218,Z7137,Z3218,Z3218⟩⟩,⟨⟨Z692,(R Z4734 u76 76),Z692,Z692⟩,⟨(R Z1814 u100 100),(R Z5843 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2712 49),(R Z6724 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3412,(R (R Z7274 u82 82) u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R (R (R Z7536 u24 24) u88 88) u116 116),(R u1 Z43 1)⟩,⟨Z984,Z5065,Z984,Z984⟩,⟨Z2112,(R Z6104 u82 82),Z2112,Z2112⟩,⟨(R u49 Z2926 49),Z6854,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3886,(R Z7751 u116 116),(R u15 Z318 15)⟩,⟨(R Z1259 u26 26),(R (R Z5229 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6348,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R Z3096 u44 44),(R (R Z7012 u70 70) u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4376 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1510,(R (R Z5524 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R Z6591 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3242 63),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4781,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1886,(R Z5870 u112 112),Z1886,Z1886⟩,⟨Z2764,(R Z6748 u82 82),Z2764,Z2764⟩,⟨Z3467,(R (R Z7313 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R (R (R Z7553 u24 24) u88 88) u110 110),(R u65 Z126 65)⟩,⟨Z1038,Z5094,Z1038,Z1038⟩,⟨Z2144,(R Z6155 u110 110),Z2144,Z2144⟩,⟨Z2968,(R Z6893 u70 70),Z2968,Z2968⟩⟩,⟨⟨(R Z376 u24 24),(R (R (R Z4065 u26 26) u76 76) u90 90),(R Z7804 u110 110),(R Z376 u24 24)⟩,⟨Z1356,Z5306,Z1356,Z1356⟩,⟨Z2349,(R (R (R Z6389 u24 24) u88 88) u116 116),Z2349,Z2349⟩,⟨(R u63 Z3127 63),(R Z7038 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z579,(R (R Z4412 u26 26) u90 90),Z579,Z579⟩,⟨(R u96 Z1645 96),(R (R Z5569 u26 26) u90 90),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2573 113),(R Z6635 u44 44),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3266 63),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z758,Z4880,Z758,Z758⟩,⟨(R (R u102 Z1971 102) u110 110),Z5980,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u102 Z2793 102),Z6767,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3524,(R (R Z7410 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3827,(R Z7649 u116 116),(R Z188 u76 76)⟩,⟨Z1082,(R Z5168 u112 112),Z1082,Z1082⟩,⟨Z2177,(R Z6199 u82 82),Z2177,Z2177⟩,⟨Z3008,(R (R (R Z6932 u24 24) u70 70) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z415 1),Z4164,(R Z7829 u110 110),(R u1 Z415 1)⟩,⟨Z1402,(R (R Z5338 u26 26) u90 90),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6468,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3185,(R (R Z7087 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z657 79),Z4653,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,(R (R Z5586 u26 26) u90 90),Z1712,Z1712⟩,⟨Z2652,(R Z6683 u44 44),Z2652,Z2652⟩,⟨Z3324,(R Z7248 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2022,(R Z6015 u110 110),Z2022,Z2022⟩,⟨(R u127 Z2837 127),(R (R Z6796 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3593,(R (R Z7502 u24 24) u88 88),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R (R (R Z7507 u24 24) u44 44) u88 88),(R u1 Z8 1)⟩,⟨(R Z888 u26 26),(R Z4934 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2029,(R Z6031 u70 70),Z2029,Z2029⟩,⟨(R u127 Z2849 127),(R (R (R Z6801 u24 24) u44 44) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3832,(R Z7670 u116 116),(R (R Z193 u76 76) u100 100)⟩,⟨Z1093,Z5178,Z1093,Z1093⟩,⟨(R Z2185 u110 110),(R Z6209 u82 82),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3016 u90 90),(R (R (R Z6947 u24 24) u70 70) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4190,(R Z7841 u116 116),(R u65 Z437 65)⟩,⟨(R u96 Z1427 96),(R Z5399 u112 112),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6495,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3196,(R (R (R Z7092 u24 24) u88 88) u116 116),Z3196,Z3196⟩⟩,⟨⟨Z671,Z4672,Z671,Z671⟩,⟨Z1765,(R Z5819 u112 112),Z1765,Z1765⟩,⟨(R u36 Z2661 36),(R Z6700 u110 110),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3372,(R Z7258 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R (R Z7524 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z965,(R (R Z5038 u76 76) u112 112),Z965,Z965⟩,⟨(R u102 Z2072 102),(R Z6075 u70 70),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2906 u116 116),(R Z6835 u110 110),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R Z269 u38 38),Z3875,(R Z7714 u110 110),(R Z269 u38 38)⟩,⟨Z1168,Z5203,Z1168,Z1168⟩,⟨Z2236,Z6272,Z2236,Z2236⟩,⟨(R u127 Z3061 127),(R Z6981 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z481,(R Z4298 u112 112),Z481,Z481⟩,⟨Z1490,(R (R Z5428 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z6563,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3227 u110 110),Z7152,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4750 u76 76),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u36 Z1822 36),(R Z5849 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2731 113),(R Z6729 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3434,(R Z7282 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3742,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u65 Z70 65)⟩,⟨(R Z993 u24 24),Z5071,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2122,Z6131,Z2122,Z2122⟩,⟨(R u113 Z2943 113),(R Z6866 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3982,(R (R Z7763 u110 110) u116 116),(R u79 Z335 79)⟩,⟨(R Z1282 u90 90),(R (R Z5234 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2304,(R (R Z6364 u24 24) u88 88),Z2304,Z2304⟩,⟨Z3109,(R (R Z7019 u70 70) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4399 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1534,(R (R Z5529 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u49 Z2542 49),Z6607,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3250 127),(R Z7196 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4813 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1897,Z5918,Z1897,Z1897⟩,⟨(R Z2777 u38 38),(R Z6754 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3495,(R Z7340 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3773,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u116 116),Z141⟩,⟨Z1053,(R (R Z5108 u26 26) u90 90),Z1053,Z1053⟩,⟨Z2155,Z6168,Z2155,Z2155⟩,⟨(R Z2987 u26 26),(R (R Z6898 u70 70) u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z397,(R Z4118 u76 76),(R (R Z7812 u110 110) u116 116),Z397⟩,⟨Z1370,Z5312,Z1370,Z1370⟩,⟨Z2358,Z6404,Z2358,Z2358⟩,⟨(R u127 Z3153 127),(R Z7047 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,(R (R Z4418 u26 26) u90 90),Z618,Z618⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z5575 u26 26) u90 90),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2596 49),(R Z6655 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3291 127),(R Z7229 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4894 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),Z5995,(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨(R u102 Z2799 102),Z6782,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3542,(R Z7450 u116 116),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R (R Z7511 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z937,(R (R (R Z4966 u26 26) u76 76) u90 90),Z937,Z937⟩,⟨(R u36 Z2037 36),(R Z6040 u70 70),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2859,(R (R Z6805 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z201 1),Z3848,(R Z7684 u110 110),(R u1 Z201 1)⟩,⟨Z1111,Z5186,Z1111,Z1111⟩,⟨(R Z2211 u44 44),(R (R Z6216 u44 44) u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3023 63),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4206,(R (R Z7846 u44 44) u116 116),(R u65 Z447 65)⟩,⟨Z1447,(R Z5404 u112 112),Z1447,Z1447⟩,⟨Z2478,(R Z6519 u110 110),Z2478,Z2478⟩,⟨Z3200,(R Z7114 u110 110),Z3200,Z3200⟩⟩,⟨⟨Z682,Z4706,Z682,Z682⟩,⟨Z1785,Z5830,Z1785,Z1785⟩,⟨(R u36 Z2667 36),(R Z6716 u70 70),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3380,(R Z7265 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3697,(R (R (R Z7528 u24 24) u88 88) u116 116),(R u1 Z36 1)⟩,⟨Z970,(R Z5050 u76 76),Z970,Z970⟩,⟨Z2096,(R (R Z6084 u44 44) u70 70),Z2096,Z2096⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6843 u44 44),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R Z273 u38 38),Z3879,(R (R Z7727 u110 110) u116 116),(R Z273 u38 38)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5207,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2241,Z6288,Z2241,Z2241⟩,⟨Z3075,(R Z6992 u70 70),Z3075,Z3075⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4314 u26 26) u90 90),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1495 u95 95),(R (R Z5509 u26 26) u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2530 113),Z6572,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3233 63),(R Z7158 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z4764 u112 112),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u36 Z1830 36),(R Z5859 u112 112),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2739 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3451,(R (R (R Z7287 u82 82) u110 110) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3749,(R (R Z7546 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5081,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2133,Z6140,Z2133,Z2133⟩,⟨(R u113 Z2953 113),(R (R Z6875 u44 44) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z3996 u26 26) u90 90),(R Z7777 u44 44),(R u79 Z344 79)⟩,⟨Z1287,Z5255,Z1287,Z1287⟩,⟨Z2338,(R (R Z6376 u24 24) u88 88),Z2338,Z2338⟩,⟨(R Z3118 u116 116),(R Z7026 u70 70),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4405 u26 26) u90 90) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 Z1541 96),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u49 Z2546 49),(R Z6615 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4821 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1906 102),Z5959,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2782 102),(R Z6758 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3503,(R (R Z7401 u24 24) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3810,(R (R (R Z7562 u24 24) u88 88) u110 110),(R u36 Z156 36)⟩,⟨Z1070,(R (R Z5112 u26 26) u90 90),Z1070,Z1070⟩,⟨Z2164,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2164,Z2164⟩,⟨(R Z2991 u26 26),(R (R Z6909 u70 70) u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4133 u26 26) u90 90),(R Z7818 u44 44),(R (R Z403 u70 70) u88 88)⟩,⟨Z1382,(R (R Z5328 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2367,Z6420,Z2367,Z2367⟩,⟨(R u127 Z3164 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4460,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5579 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6663 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7234 u82 82) u110 110),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4904 u76 76),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2001,Z6003,Z2001,Z2001⟩,⟨(R u63 Z2811 63),Z6786,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3560,(R (R Z7489 u24 24) u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R (R Z7516 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z949,(R (R (R Z4973 u26 26) u76 76) u90 90),Z949,Z949⟩,⟨(R u36 Z2047 36),(R Z6051 u70 70),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2871,Z6822,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R Z7693 u110 110),(R u65 Z232 65)⟩,⟨(R (R Z1126 u70 70) u88 88),Z5190,(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2218,(R Z6232 u82 82),Z2218,Z2218⟩,⟨(R u63 Z3036 63),(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z455,(R (R Z4257 u26 26) u90 90),Z455,Z455⟩,⟨Z1470,Z5409,Z1470,Z1470⟩,⟨(R u49 Z2511 49),Z6540,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3212,Z7130,Z3212,Z3212⟩⟩,⟨⟨Z689,Z4726,Z689,Z689⟩,⟨Z1810,Z5835,Z1810,Z1810⟩,⟨(R u49 Z2705 49),(R Z6720 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3395,(R (R Z7269 u82 82) u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,(R (R Z7532 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z978,Z5058,Z978,Z978⟩,⟨Z2108,(R Z6095 u70 70),Z2108,Z2108⟩,⟨(R u49 Z2917 49),(R Z6851 u44 44),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3883,Z7739,(R u15 Z308 15)⟩,⟨Z1235,(R (R Z5223 u26 26) u90 90),Z1235,Z1235⟩,⟨(R (R Z2291 u76 76) u112 112),Z6311,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R Z3092 u44 44),(R (R Z7005 u70 70) u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4371 u26 26) u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1500,(R (R Z5518 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u113 Z2534 113),Z6580,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3238 63),(R Z7166 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4776,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u36 Z1843 36) u44 44),Z5867,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2753,Z6741,Z2753,Z2753⟩,⟨Z3458,(R (R Z7310 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R (R Z7550 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1023,Z5086,Z1023,Z1023⟩,⟨Z2141,Z6148,Z2141,Z2141⟩,⟨Z2961,(R (R Z6884 u70 70) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z357,Z4038,(R Z7789 u44 44),Z357⟩,⟨Z1349,Z5295,Z1349,Z1349⟩,⟨(R Z2344 u110 110),(R (R (R Z6385 u24 24) u88 88) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3122 u116 116),(R (R (R Z7031 u70 70) u110 110) u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4409 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5566 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z6624,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4825 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1953 102),Z5968,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2790,(R Z6762 u82 82),Z2790,Z2790⟩,⟨Z3517,(R (R (R Z7406 u24 24) u44 44) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3817,(R (R Z7566 u24 24) u88 88),(R u36 Z161 36)⟩,⟨Z1075,(R Z5123 u112 112),Z1075,Z1075⟩,⟨Z2171,(R Z6188 u82 82),Z2171,Z2171⟩,⟨Z3002,(R (R (R Z6914 u70 70) u82 82) u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z408 1),Z4138,(R (R Z7824 u44 44) u116 116),(R u1 Z408 1)⟩,⟨(R Z1392 u95 95),(R (R Z5335 u26 26) u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2373 u38 38),Z6448,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3177,(R (R Z7084 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),(R Z4634 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5583 u26 26) u90 90) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),(R (R Z6676 u44 44) u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3320,(R Z7239 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4917 u76 76) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2009,(R Z6011 u44 44),Z2009,Z2009⟩,⟨(R u63 Z2824 63),Z6791,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3579,(R (R (R Z7498 u24 24) u88 88) u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,(R (R Z7520 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z953,(R (R (R Z4977 u26 26) u76 76) u90 90),Z953,Z953⟩,⟨(R Z2054 u38 38),(R Z6064 u70 70),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z2884 u24 24),Z6829,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z249,Z3864,(R Z7702 u116 116),Z249⟩,⟨(R Z1150 u24 24),(R (R Z5194 u26 26) u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2225,Z6260,Z2225,Z2225⟩,⟨(R u127 Z3050 127),(R Z6971 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z466,Z4262,Z466,Z466⟩,⟨Z1479,(R (R Z5418 u26 26) u90 90),Z1479,Z1479⟩,⟨(R u49 Z2518 49),(R Z6551 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3221,Z7138,Z3221,Z3221⟩⟩,⟨⟨Z694,(R Z4735 u76 76),Z694,Z694⟩,⟨(R Z1815 u100 100),Z5844,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2717 49),(R Z6725 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3417,(R (R Z7275 u82 82) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R (R Z7537 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z985,Z5066,Z985,Z985⟩,⟨Z2113,Z6108,Z2113,Z2113⟩,⟨(R u49 Z2927 49),Z6857,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3907,(R Z7754 u44 44),(R u15 Z320 15)⟩,⟨(R Z1260 u26 26),(R (R Z5230 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2295,(R (R Z6352 u24 24) u88 88),Z2295,Z2295⟩,⟨(R Z3097 u44 44),(R Z7015 u70 70),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4390 u26 26) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1520,(R (R Z5525 u26 26) u90 90),Z1520,Z1520⟩,⟨(R u113 Z2538 113),Z6595,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3244 63),(R Z7176 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4783,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1892 u38 38),(R Z5871 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2768,(R Z6749 u82 82),Z2768,Z2768⟩,⟨Z3488,(R (R (R Z7315 u24 24) u44 44) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R (R (R Z7554 u24 24) u88 88) u116 116),(R u65 Z127 65)⟩,⟨Z1046,(R Z5098 u112 112),Z1046,Z1046⟩,⟨Z2145,(R Z6156 u110 110),Z2145,Z2145⟩,⟨Z2976,(R Z6894 u70 70),Z2976,Z2976⟩⟩,⟨⟨(R Z377 u24 24),(R (R (R Z4066 u26 26) u76 76) u90 90),(R Z7805 u116 116),(R Z377 u24 24)⟩,⟨Z1364,(R Z5307 u112 112),Z1364,Z1364⟩,⟨Z2351,(R (R (R Z6391 u24 24) u88 88) u116 116),Z2351,Z2351⟩,⟨(R u63 Z3128 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4413 u26 26) u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u96 Z1648 96),(R (R Z5570 u26 26) u90 90),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2575 113),(R Z6636 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3267 63),(R (R (R (R Z7212 u24 24) u82 82) u88 88) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4884,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),Z5984,(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨Z2794,(R Z6774 u44 44),Z2794,Z2794⟩,⟨Z3525,(R Z7430 u110 110),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3828,(R Z7663 u110 110),(R (R Z189 u76 76) u100 100)⟩,⟨Z1083,Z5173,Z1083,Z1083⟩,⟨Z2178,(R Z6200 u82 82),Z2178,Z2178⟩,⟨Z3012,(R Z6940 u70 70),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z421 1),Z4170,(R (R Z7833 u44 44) u110 110),(R u1 Z421 1)⟩,⟨Z1403,(R (R Z5339 u26 26) u90 90),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6472,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3188,(R (R Z7088 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z658 79),Z4656,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1737 u38 38),(R Z5643 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2653 36),(R Z6684 u44 44),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3325,(R (R Z7252 u44 44) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4929 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2024,(R Z6019 u116 116),Z2024,Z2024⟩,⟨(R u127 Z2840 127),(R (R Z6797 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3595,(R (R Z7503 u24 24) u88 88),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R (R (R Z7508 u24 24) u88 88) u110 110),(R u1 Z9 1)⟩,⟨(R Z889 u26 26),(R Z4936 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2030,(R Z6032 u70 70),Z2030,Z2030⟩,⟨(R u127 Z2850 127),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z194,Z3842,(R Z7674 u110 110),Z194⟩,⟨Z1094,(R Z5183 u112 112),Z1094,Z1094⟩,⟨(R Z2187 u110 110),(R Z6211 u82 82),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3017 u90 90),(R (R (R Z6948 u24 24) u70 70) u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4197 u26 26) u90 90),(R (R (R Z7843 u44 44) u110 110) u116 116),(R u65 Z440 65)⟩,⟨Z1429,Z5400,Z1429,Z1429⟩,⟨(R Z2475 u44 44),Z6496,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3197,(R (R Z7093 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z676,(R Z4694 u112 112),Z676,Z676⟩,⟨(R u36 Z1770 36),Z5822,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2664 36),(R Z6703 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3375,(R Z7259 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,(R (R Z7525 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z966,(R Z5041 u76 76),Z966,Z966⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6079 u70 70),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6836 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3876,(R Z7715 u116 116),(R Z270 u38 38)⟩,⟨Z1171,(R Z5204 u112 112),Z1171,Z1171⟩,⟨Z2237,(R Z6276 u44 44),Z2237,Z2237⟩,⟨(R u127 Z3062 127),(R Z6982 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4302,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1491,(R (R Z5429 u26 26) u90 90),Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z6564,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3228 u110 110),(R Z7153 u44 44),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4751,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u36 Z1824 36),Z5852,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2732 113),(R Z6730 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3436,(R (R (R Z7283 u44 44) u82 82) u110 110),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z88,Z3745,(R (R (R Z7543 u24 24) u88 88) u116 116),Z88⟩,⟨Z1004,Z5072,Z1004,Z1004⟩,⟨Z2125,Z6132,Z2125,Z2125⟩,⟨(R u113 Z2946 113),(R Z6869 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3986,(R Z7766 u116 116),(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),Z5241,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2312,(R (R Z6368 u24 24) u88 88),Z2312,Z2312⟩,⟨Z3110,(R (R Z7022 u44 44) u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4400 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1535,(R (R Z5530 u26 26) u90 90),Z1535,Z1535⟩,⟨(R u49 Z2543 49),Z6608,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3251 127),(R (R Z7197 u44 44) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4814 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1899 102),(R Z5934 u44 44),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2778 u38 38),(R Z6755 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3496,(R (R Z7389 u44 44) u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z146,Z3774,(R (R (R Z7559 u24 24) u44 44) u88 88),Z146⟩,⟨Z1057,(R (R Z5109 u26 26) u90 90),Z1057,Z1057⟩,⟨Z2156,(R Z6172 u82 82),Z2156,Z2156⟩,⟨(R Z2988 u26 26),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4120 u76 76),(R Z7814 u110 110),(R (R Z400 u70 70) u88 88)⟩,⟨Z1371,(R (R Z5313 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2360,Z6411,Z2360,Z2360⟩,⟨(R u127 Z3154 127),(R (R Z7048 u44 44) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4420 u26 26) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R (R Z5576 u26 26) u90 90),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u49 Z2597 49),(R Z6656 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3292 127),(R Z7230 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4897,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,Z5996,Z1977,Z1977⟩,⟨Z2801,Z6783,Z2801,Z2801⟩,⟨Z3543,(R Z7458 u116 116),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R (R Z7512 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z940,(R (R (R Z4967 u26 26) u76 76) u90 90),Z940,Z940⟩,⟨Z2038,(R Z6043 u70 70),Z2038,Z2038⟩,⟨Z2860,Z6811,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z207 1),Z3849,Z7688,(R u1 Z207 1)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z5187 u112 112),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R Z2212 u44 44),(R (R Z6219 u82 82) u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3024 63),(R (R (R Z6952 u24 24) u70 70) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4234,(R (R Z7847 u44 44) u116 116),(R u65 Z449 65)⟩,⟨Z1464,Z5405,Z1464,Z1464⟩,⟨(R Z2479 u44 44),Z6535,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3201,Z7118,Z3201,Z3201⟩⟩,⟨⟨Z684,(R Z4710 u112 112),Z684,Z684⟩,⟨Z1791,(R Z5832 u112 112),Z1791,Z1791⟩,⟨Z2669,(R (R (R Z6717 u24 24) u70 70) u88 88),Z2669,Z2669⟩,⟨Z3392,(R Z7266 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3701,(R (R Z7529 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z972,(R (R Z5052 u76 76) u112 112),Z972,Z972⟩,⟨Z2104,(R (R Z6087 u70 70) u110 110),Z2104,Z2104⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6845 u116 116),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z300,Z3880,Z7734,Z300⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5208 u26 26) u90 90),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2271,Z6292,Z2271,Z2271⟩,⟨Z3082,(R (R Z6996 u44 44) u70 70),Z3082,Z3082⟩⟩,⟨⟨Z492,(R (R Z4315 u26 26) u90 90),Z492,Z492⟩,⟨(R Z1496 u95 95),(R (R Z5513 u26 26) u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2531 113),Z6575,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3234 63),(R Z7160 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4768,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u36 Z1831 36),(R Z5863 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2743 113),Z6737,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3452,(R (R Z7289 u82 82) u110 110),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R (R (R Z7547 u24 24) u44 44) u88 88),(R u1 Z103 1)⟩,⟨(R (R Z1020 u82 82) u116 116),Z5083,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2134,Z6143,Z2134,Z2134⟩,⟨(R u113 Z2955 113),(R Z6876 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4002,(R Z7779 u116 116),(R u79 Z346 79)⟩,⟨Z1341,Z5256,Z1341,Z1341⟩,⟨Z2340,(R (R Z6380 u24 24) u88 88),Z2340,Z2340⟩,⟨(R Z3119 u116 116),(R (R (R Z7027 u44 44) u70 70) u110 110),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4406 u26 26) u90 90) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 Z1542 96),(R (R Z5563 u26 26) u90 90),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2547 49),(R Z6616 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4822 u26 26) u90 90) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,Z5960,Z1911,Z1911⟩,⟨Z2783,(R (R Z6759 u44 44) u82 82),Z2783,Z2783⟩,⟨Z3505,(R (R Z7402 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3813,(R (R (R Z7563 u24 24) u88 88) u110 110),Z158⟩,⟨Z1071,(R (R Z5113 u26 26) u90 90),Z1071,Z1071⟩,⟨Z2165,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2165,Z2165⟩,⟨Z2992,(R (R Z6911 u70 70) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4134 u26 26) u90 90),(R Z7819 u110 110),(R Z404 u88 88)⟩,⟨(R Z1388 u95 95),(R (R Z5332 u26 26) u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2369 u38 38),Z6428,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3165 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4482,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5580 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6667,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7235 u82 82) u116 116),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z811,(R Z4905 u76 76),Z811,Z811⟩,⟨Z2002,Z6004,Z2002,Z2002⟩,⟨(R u63 Z2814 63),Z6787,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3561,(R (R Z7491 u24 24) u88 88),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R (R (R Z7517 u24 24) u44 44) u88 88),(R u65 Z23 65)⟩,⟨Z950,(R (R (R Z4974 u26 26) u76 76) u90 90),Z950,Z950⟩,⟨(R u36 Z2048 36),(R Z6056 u70 70),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2880,(R Z6825 u110 110),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R Z7694 u116 116),(R u65 Z237 65)⟩,⟨(R (R Z1127 u70 70) u82 82),Z5191,(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨Z2219,Z6244,Z2219,Z2219⟩,⟨(R u63 Z3037 63),(R (R (R (R Z6956 u24 24) u70 70) u88 88) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,(R (R Z4258 u26 26) u90 90),Z459,Z459⟩,⟨Z1471,Z5411,Z1471,Z1471⟩,⟨(R u49 Z2514 49),Z6543,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3214,(R Z7132 u44 44),Z3214,Z3214⟩⟩,⟨⟨Z690,Z4732,Z690,Z690⟩,⟨(R Z1812 u100 100),Z5838,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2706 49),(R Z6721 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3397,(R Z7272 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R (R (R Z7534 u24 24) u44 44) u88 88),(R u1 Z41 1)⟩,⟨Z979,(R (R Z5059 u26 26) u90 90),Z979,Z979⟩,⟨Z2109,(R Z6100 u70 70),Z2109,Z2109⟩,⟨(R u49 Z2920 49),(R Z6852 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3884,(R Z7743 u44 44),(R u15 Z309 15)⟩,⟨Z1247,(R (R Z5227 u26 26) u90 90),Z1247,Z1247⟩,⟨(R (R Z2292 u76 76) u100 100),Z6312,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R Z3094 u44 44),(R (R Z7006 u70 70) u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4372 u26 26) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1508,(R (R Z5519 u26 26) u90 90),Z1508,Z1508⟩,⟨(R u113 Z2535 113),(R Z6584 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3239 63),(R (R Z7167 u110 110) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4777,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u36 Z1844 36) u44 44),Z5868,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨Z2755,Z6742,Z2755,Z2755⟩,⟨Z3460,(R (R Z7311 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R (R Z7551 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1025,Z5087,Z1025,Z1025⟩,⟨Z2142,(R Z6151 u44 44),Z2142,Z2142⟩,⟨Z2965,(R (R (R Z6887 u24 24) u70 70) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z366,Z4046,(R Z7794 u116 116),Z366⟩,⟨Z1350,Z5297,Z1350,Z1350⟩,⟨(R Z2345 u110 110),(R (R (R Z6387 u24 24) u88 88) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3123 u116 116),(R (R Z7033 u70 70) u110 110),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4410 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5567 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),Z6628,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3264,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z755 79),Z4878,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1956 102),Z5972,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2791 102),(R Z6763 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3521,(R (R (R Z7408 u24 24) u88 88) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z173,Z3823,(R Z7639 u110 110),Z173⟩,⟨Z1076,Z5165,Z1076,Z1076⟩,⟨Z2172,(R Z6195 u82 82),Z2172,Z2172⟩,⟨Z3003,(R (R Z6916 u70 70) u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u1 Z411 1),Z4142,(R Z7826 u44 44),(R u1 Z411 1)⟩,⟨(R Z1393 u95 95),(R (R (R Z5336 u26 26) u90 90) u112 112),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2401,Z6456,Z2401,Z2401⟩,⟨Z3182,(R (R Z7085 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z648 79),Z4638,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5584 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z6679 u44 44) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3321,(R (R Z7243 u44 44) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4920 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2010,(R Z6012 u44 44),Z2010,Z2010⟩,⟨(R u63 Z2826 63),(R (R Z6794 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3589,(R (R Z7499 u24 24) u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3670,(R (R Z7521 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z960,(R (R (R Z4978 u26 26) u76 76) u90 90),Z960,Z960⟩,⟨(R u102 Z2059 102),(R Z6067 u70 70),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2885 u24 24),Z6830,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z258,Z3866,Z7705,Z258⟩,⟨(R Z1153 u24 24),Z5195,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2229,Z6263,Z2229,Z2229⟩,⟨(R u127 Z3051 127),(R Z6976 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z470,Z4266,Z470,Z470⟩,⟨Z1481,(R (R Z5419 u26 26) u90 90),Z1481,Z1481⟩,⟨(R u49 Z2522 49),(R Z6552 u44 44),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R Z3224 u110 110),(R Z7142 u116 116),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z695,(R (R (R Z4737 u26 26) u76 76) u90 90),Z695,Z695⟩,⟨Z1817,Z5845,Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R (R Z6726 u44 44) u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3418,(R (R Z7278 u44 44) u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R (R Z7539 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z986,Z5068,Z986,Z986⟩,⟨Z2115,(R (R Z6115 u24 24) u88 88),Z2115,Z2115⟩,⟨(R u49 Z2929 49),(R Z6859 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3974 u76 76),(R (R Z7759 u44 44) u110 110),(R u79 Z328 79)⟩,⟨Z1273,(R (R (R Z5231 u26 26) u90 90) u112 112),Z1273,Z1273⟩,⟨Z2300,(R (R Z6356 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3100,(R Z7016 u70 70),Z3100,Z3100⟩⟩,⟨⟨Z512,(R (R Z4392 u26 26) u90 90),Z512,Z512⟩,⟨(R u96 Z1528 96),(R (R Z5526 u26 26) u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u113 Z2539 113),Z6596,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3247 63),(R (R Z7183 u44 44) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4785 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1893 u38 38),Z5872,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2774 u38 38),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3489,(R (R (R Z7316 u24 24) u88 88) u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R (R Z7555 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1048,(R (R Z5102 u26 26) u90 90),Z1048,Z1048⟩,⟨Z2146,(R Z6159 u116 116),Z2146,Z2146⟩,⟨Z2977,(R Z6895 u70 70),Z2977,Z2977⟩⟩,⟨⟨(R Z378 u24 24),(R (R (R Z4067 u26 26) u76 76) u90 90),Z7807,(R Z378 u24 24)⟩,⟨Z1366,(R Z5308 u112 112),Z1366,Z1366⟩,⟨Z2352,(R (R (R Z6392 u24 24) u88 88) u116 116),Z2352,Z2352⟩,⟨(R u63 Z3140 63),(R Z7044 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4414 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1651 96),(R (R Z5571 u26 26) u90 90),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6639 u110 110),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨(R u63 Z3269 63),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4885 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 (R Z1973 u70 70) 102),Z5988,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u102 Z2795 102),(R Z6776 u116 116),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3536,(R Z7439 u44 44),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3829,Z7665,(R Z190 u100 100)⟩,⟨Z1084,(R Z5174 u112 112),Z1084,Z1084⟩,⟨Z2182,(R Z6203 u82 82),Z2182,Z2182⟩,⟨(R Z3013 u90 90),(R (R Z6941 u44 44) u70 70),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4174 u112 112),(R Z7836 u44 44),(R u1 Z424 1)⟩,⟨Z1404,Z5351,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6476 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3189,(R (R Z7089 u24 24) u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z659 79),(R Z4657 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1755 102),(R Z5649 u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u36 Z2655 36),(R Z6688 u44 44),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3326,(R (R Z7254 u82 82) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z885 u26 26),(R Z4930 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2025,Z6023,Z2025,Z2025⟩,⟨(R u127 Z2841 127),(R (R Z6798 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3596,(R (R Z7504 u24 24) u88 88),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32406 ok32406)
