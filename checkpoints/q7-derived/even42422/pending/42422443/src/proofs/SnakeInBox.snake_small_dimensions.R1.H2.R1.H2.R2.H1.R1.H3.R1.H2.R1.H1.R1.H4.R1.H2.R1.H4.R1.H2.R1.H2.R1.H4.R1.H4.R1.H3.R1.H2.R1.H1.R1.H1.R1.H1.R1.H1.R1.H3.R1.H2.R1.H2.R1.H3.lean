import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s28735 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 954848890426392604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664488512300269574) (lf 1826908) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449731119) (lf 129753781469226) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 107213926957100) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 954857686519414828) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410953392339) (lf 9003074032256896827400) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955258445950943288) (lf 129754989428796) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10403094675) (lf 1116971880478343184) (lf 10403094675) (lf 10403094675)) (node (lf 7852154901) (lf 1135023662652325972) (lf 7852154901) (lf 7852154901)) (node (lf 6510321749) (lf 9932406804) (lf 6510321749) (lf 6510321749)) (lf 2056439)) (node (node (lf 51131384569877) (lf 1116987273641295896) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001394393243) (lf 14966636582) (lf 138001394393243) (lf 138001394393243)) (node (lf 1099008067021611204) (lf 1044932977064558628) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3359031))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 1008898681950552104) (lf 2751782949) (lf 2751782949)) (node (lf 1613961) (lf 8707493781512778776584) (lf 1613961) (lf 1613961)) (node (lf 16846332147) (lf 8560172053591711318066) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946263563) (lf 138549404860462) (lf 1946263563) (lf 1946263563)) (node (lf 129753983303820) (lf 136347495432238) (lf 129753983303820) (lf 129753983303820)) (node (lf 46734814781461) (lf 9395535884) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315186360) (lf 9003056050843736145988) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5704458261) (lf 8264916043329066860560) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730989123407855638) (lf 891787499385962504) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 8560090972305744085012) (lf 1827035) (lf 1827035)) (lf 8658034753)) (node (node (lf 720662262378037388) (lf 138546787123224) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094124061) (lf 1044940128856637490) (lf 4094124061) (lf 4094124061)) (node (lf 66528037642341) (lf 107758314094628) (lf 66528037642341) (lf 66528037642341)) (lf 3293509))) (node (node (node (lf 10000343173) (lf 1135014318145765392) (lf 10000343173) (lf 10000343173)) (node (lf 7046897705) (lf 981877085260431400) (lf 7046897705) (lf 7046897705)) (node (lf 7315480645) (lf 74772964999176) (lf 7315480645) (lf 7315480645)) (node (lf 136905641320661) (lf 9002857885863061717048) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 774704907278172292) (lf 10939662400) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583686673) (lf 1116992771199991862) (lf 7583686673) (lf 7583686673)) (node (lf 1098995421161226388) (lf 6936804511016068513804) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2072701) (lf 15570108508) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 837748703044780048) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 14966423564) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 8707745989688981749780) (lf 1892581) (lf 1892581)) (lf 3211529)) (node (node (lf 1564833) (lf 7895963154052764991516) (lf 1564833) (lf 1564833)) (node (lf 103916399599773) (lf 105015977672764) (lf 103916399599773) (lf 103916399599773)) (node (lf 8255266891) (lf 129749620588580) (lf 8255266891) (lf 8255266891)) (lf 3277139))) (node (node (node (lf 11208417415) (lf 774711505823563816) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 819749694476828716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893197967) (lf 846751502910849032) (lf 13893197967) (lf 13893197967)) (node (lf 8121147447) (lf 1062950674377703480) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973577) (lf 119859854573658) (lf 1140973577) (lf 1140973577)) (node (lf 133602945163411) (lf 1008926169741606976) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626206978131) (lf 8707773006888699510796) (lf 67626206978131) (lf 67626206978131)) (lf 9445872513900345131196)) (node (node (lf 6107144219) (lf 774704900767711256) (lf 6107144219) (lf 6107144219)) (node (lf 12416630952) (lf 107758515421220) (lf 12416630952) (lf 12416630952)) (node (lf 7315726437) (lf 9003074038853966594068) (lf 7315726437) (lf 7315726437)) (lf 3408159)) (node (node (lf 6509830169) (lf 85769423536156) (lf 6509830169) (lf 6509830169)) (node (lf 565315) (lf 13288333382) (lf 565315) (lf 565315)) (node (lf 7584194605) (lf 108862791794726) (lf 7584194605) (lf 7584194605)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 9298140883638609985564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430101703) (lf 15838576703) (lf 14430101703) (lf 14430101703)) (node (lf 7584211053) (lf 6936804531906789441586) (lf 7584211053) (lf 7584211053))) (node (node (lf 5033517067) (lf 94565516541987) (lf 5033517067) (lf 5033517067)) (node (lf 7315234853) (lf 1135001672419770412) (lf 7315234853) (lf 7315234853)) (node (lf 120410819158163) (lf 7231790286609372577804) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872528070710125199416) (lf 1098981670956793916) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14161207443) (lf 702640714223419408) (lf 14161207443) (lf 14161207443)) (node (lf 3825508373) (lf 1117015860944175200) (lf 3825508373) (lf 3825508373)) (node (lf 6510321693) (lf 1098959680723779604) (lf 6510321693) (lf 6510321693)) (lf 2023615)) (node (node (lf 85837127663781805736280084) (lf 7516569624) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260044443) (lf 945849386612178986) (lf 138001260044443) (lf 138001260044443)) (node (lf 6912794663) (lf 12348489764) (lf 6912794663) (lf 6912794663)) (lf 3359035))) (node (node (node (lf 1089541) (lf 774708755769425936) (lf 1089541) (lf 1089541)) (node (lf 3825541159) (lf 819747495453573160) (lf 3825541159) (lf 3825541159)) (node (lf 6107553867) (lf 6936642379230459625480) (lf 6107553867) (lf 6107553867)) (node (lf 16577880243) (lf 111062620389426) (lf 16577880243) (lf 16577880243))) (node (node (lf 80999653353768227677749252) (lf 102265520652346) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468879) (lf 116555749425198) (lf 3154468879) (lf 3154468879)) (node (lf 64327672045589) (lf 1098955282677268492) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615675) (lf 127556637229126) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771907383428) (lf 79169132544016) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669491) (lf 14966390792) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585337444088922204) (lf 7453313349478921994260) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 17249050873)) (node (node (lf 846764701413179532) (lf 1008926169741606936) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 68723570860061) (lf 882810542673657912) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196226605860028456) (lf 13288128548) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3227975))) (node (node (node (lf 13221666949) (lf 123158389325848) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160359) (lf 1116985074618597416) (lf 128105521160359) (lf 128105521160359)) (node (lf 7315480589) (lf 91268592222216) (lf 7315480589) (lf 7315480589)) (node (lf 136905641205973) (lf 8707746009480191049784) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5301739535) (lf 138549404860480) (lf 5301739535) (lf 5301739535)) (node (lf 4362444817) (lf 8265069188806141919290) (lf 4362444817) (lf 4362444817)) (node (lf 47834326425623) (lf 828739303424589836) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672658288700) (lf 134155988795496) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429905047) (lf 981863889644290064) (lf 14429905047) (lf 14429905047)) (node (lf 8120639543) (lf 860285395295158292) (lf 8120639543) (lf 8120639543)) (node (lf 1876131) (lf 8707754996888236507156) (lf 1876131) (lf 1876131)) (lf 3457297)) (node (node (lf 1826971) (lf 9297915703657241051164) (lf 1826971) (lf 1826971)) (node (lf 103916332482716) (lf 909834883244310596) (lf 103916332482716) (lf 103916332482716)) (node (lf 15906726091) (lf 1099008059235991588) (lf 15906726091) (lf 15906726091)) (lf 3424597))) (node (node (node (lf 1122313) (lf 837761900606865448) (lf 1122313) (lf 1122313)) (node (lf 129204227498123) (lf 9297996777246626889772) (lf 129204227498123) (lf 129204227498123)) (node (lf 8781650092016033906830) (lf 108860778528776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130775) (lf 7453367414664683094076) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956877) (lf 123158389456992) (lf 9731956877) (lf 9731956877)) (node (lf 1089971177395601554) (lf 1135030259721961536) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1126021967331868874) (lf 129751768203276) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1153060609204256956)) (node (node (lf 10537361547) (lf 1008892084880637976) (lf 10537361547) (lf 10537361547)) (node (lf 16644513960) (lf 516132) (lf 16644513960) (lf 16644513960)) (node (lf 7852630117) (lf 11140382756) (lf 7852630117) (lf 7852630117)) (lf 3195173)) (node (node (lf 10805813393) (lf 837755300114546716) (lf 10805813393) (lf 10805813393)) (node (lf 1614019) (lf 945866978798223434) (lf 1614019) (lf 1614019)) (node (lf 139104127590573) (lf 134151559610406) (lf 139104127590573) (lf 139104127590573)) (lf 3309923)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 127004935774343) (lf 1134992876326748188) (lf 127004935774343) (lf 127004935774343)) (node (lf 14430036103) (lf 16376127604) (lf 14430036103) (lf 14430036103)) (node (lf 13577380161132323242088) (lf 9002839868166017318962) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624254603) (lf 102265520603182) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723173) (lf 102258876825646) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929188018558074372242) (lf 8559955859918876213260) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303956283625) (lf 8707773037675025088580) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7748434236364146507923) (lf 756683906530738192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852236837) (lf 860268901815189512) (lf 7852236837) (lf 7852236837)) (node (lf 68725718556701) (lf 6936741465019331723284) (lf 68725718556701) (lf 68725718556701)) (lf 9445859000902036996286)) (node (node (lf 86322065875085) (lf 1116992771199516696) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 860288695843356722) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638257831) (lf 1098979471933243428) (lf 15638257831) (lf 15638257831)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 837759150552727568) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 981877083783823400) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314800843) (lf 8559955857719852957704) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 134152364916786) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321394720901) (lf 113262784528448) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362461229) (lf 123152819290158) (lf 4362461229) (lf 4362461229)) (node (lf 134704470319301) (lf 6936741460621285212172) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980599003) (lf 13556744266) (lf 16980599003) (lf 16980599003))) (node (node (lf 954848892909928580) (lf 1008885487811018768) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 105012755988492) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585337444088922144) (lf 7231970434992514236436) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3162371)) (node (node (lf 221207) (lf 1117015860944044056) (lf 221207) (lf 221207)) (node (lf 35738221912093) (lf 12819300408) (lf 35738221912093) (lf 35738221912093)) (node (lf 16712016101) (lf 1044946171204288548) (lf 16712016101) (lf 16712016101)) (lf 3244363))) (node (node (node (lf 4764803079) (lf 756690503801831452) (lf 4764803079) (lf 4764803079)) (node (lf 127555698237606) (lf 837764092583591980) (lf 127555698237606) (lf 127555698237606)) (node (lf 7315628045) (lf 7748434226463977652232) (lf 7315628045) (lf 7315628045)) (node (lf 1135043461982863572) (lf 909828285973217336) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 9731956875) (lf 963886881576763476) (lf 9731956875) (lf 9731956875)) (node (lf 7583834153) (lf 113257214492736) (lf 7583834153) (lf 7583834153)) (node (lf 135804116066455) (lf 7453367388276404027404) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245805) (lf 1099008059235991644) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84626873552489231146975240) (lf 1134986279256588304) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362543145) (lf 12819005460) (lf 4362543145) (lf 4362543145)) (node (lf 1892515) (lf 115458653700116) (lf 1892515) (lf 1892515)) (lf 3490073)) (node (node (lf 8191210140627507527822) (lf 7822194192156302082076) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 532543) (lf 14966882372) (lf 532543) (lf 532543)) (node (lf 16846250187) (lf 103365233573926) (lf 16846250187) (lf 16846250187)) (lf 3359067))) (node (node (node (lf 92918464454791) (lf 92369916395560) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913990596238000266) (lf 981879282807078956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1843345) (lf 9002920909869565952008) (lf 1843345) (lf 1843345)) (node (lf 16577781975) (lf 8707746011679214305340) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 136352529055856) (lf 10805715085) (lf 10805715085)) (node (lf 3825623077) (lf 954876378217087054) (lf 3825623077) (lf 3825623077)) (node (lf 9224371956382669815962) (lf 9003056020057410568204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1007735)) (node (node (lf 14698111123) (lf 92363272028184) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 12818546724) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852564517) (lf 11408850980) (lf 7852564517) (lf 7852564517)) (lf 3162407)) (node (node (lf 303139) (lf 981870486714056732) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1062960575552520266) (lf 1613893) (lf 1613893)) (node (lf 138554371817644) (lf 7231925411090868355114) (lf 138554371817644) (lf 138554371817644)) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 1035920284480454790) (lf 819747494782418984) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13356277897) (lf 630578717038575624) (lf 13356277897) (lf 13356277897)) (node (lf 7986896979) (lf 8560136024794692288562) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624369291) (lf 123156241842222) (lf 13624369291) (lf 13624369291)) (node (lf 130303739125901) (lf 117653516058670) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995625029) (lf 765688905285795852) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315284712) (lf 129755526299716) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1946361877) (lf 756683909751963664) (lf 1946361877) (lf 1946361877)) (node (lf 11363716797751540088852) (lf 860285394489851912) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 778331) (lf 7231925398996240449556) (lf 778331) (lf 778331)) (lf 8658067553)) (node (node (lf 103914654638229) (lf 119852807749656) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222026797) (lf 945860937054306354) (lf 35738222026797) (lf 35738222026797)) (node (lf 16577781927) (lf 1044938474622779428) (lf 16577781927) (lf 16577781927)) (lf 3522881))) (node (node (node (lf 2483200005) (lf 981891930814890000) (lf 2483200005) (lf 2483200005)) (node (lf 31338833158153) (lf 1134999473396121640) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053955576127045770) (lf 828737101985251336) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121131093) (lf 9003074055346641010738) (lf 8121131093) (lf 8121131093))) (node (node (lf 6346382602072256233604) (lf 119859854393408) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154452497) (lf 138546787516462) (lf 3154452497) (lf 3154452497)) (node (lf 134154714497220) (lf 7453286323483111211020) (lf 134154714497220) (lf 134154714497220)) (node (lf 16846250203) (lf 1062960569982353482) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677910023) (lf 819734301314039824) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651925158) (lf 882810539720867852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942181) (lf 7305793440084505690132) (lf 942181) (lf 942181)) (lf 3252619)) (node (node (lf 86441664369572614215221262) (lf 756690502392545308) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8389107757) (lf 1044940129259290680) (lf 8389107757) (lf 8389107757)) (node (lf 1117020816129425576) (lf 15570108452) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3457359))) (node (node (node (lf 11208302727) (lf 89620667170844) (lf 11208302727) (lf 11208302727)) (node (lf 127555698237576) (lf 1008900880973807660) (lf 127555698237576) (lf 127555698237576)) (node (lf 12322920488879339945998) (lf 101164197019656) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2023543) (lf 127555697705016) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 1135023667417153620) (lf 13892706439) (lf 13892706439)) (node (lf 3959873587) (lf 116555749425216) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553853078) (lf 9002893890470824935436) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304224719037)) (node (node (lf 10330428900450345598984) (lf 1008885488885170192) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120639529) (lf 105014769303588) (lf 8120639529) (lf 8120639529)) (node (lf 1990851) (lf 134150351650836) (lf 1990851) (lf 1990851)) (lf 3473693)) (node (node (lf 4362346525) (lf 85766202310684) (lf 4362346525) (lf 4362346525)) (node (lf 1564859) (lf 1062957277017636932) (lf 1564859) (lf 1564859)) (node (lf 1941613) (lf 107763280150566) (lf 1941613) (lf 1941613)) (lf 3375457))) (node (node (node (lf 9731907717) (lf 837764099630121004) (lf 9731907717) (lf 9731907717)) (node (lf 4094009387) (lf 1135001672419377196) (lf 4094009387) (lf 4094009387)) (node (lf 102158438020456222141603906) (lf 129751499767816) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2039929) (lf 8707773033276978577468) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 79167924404240) (lf 3422724115) (lf 3422724115)) (node (lf 4094058517) (lf 9150593980134220103758) (lf 4094058517) (lf 4094058517)) (node (lf 6241869909) (lf 846758097832935444) (lf 6241869909) (lf 6241869909)) (lf 2105595)) (node (node (lf 8043618171440365453450) (lf 94561087356952) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 134153237332004) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638241477) (lf 882803388063301668) (lf 15638241477) (lf 15638241477)) (lf 3195179)) (node (node (lf 1368227) (lf 1134992876326354972) (lf 1368227) (lf 1368227)) (node (lf 14295801989) (lf 1062964973599031378) (lf 14295801989) (lf 14295801989)) (node (lf 7584211051) (lf 9002857878166480322602) (lf 7584211051) (lf 7584211051)) (lf 3342701))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 9298113862040845713436) (lf 1368103) (lf 1368103)) (node (lf 12027736546106338197510) (lf 15570821224) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943823) (lf 134151828045866) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885787659) (lf 927836092177694764) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964965) (lf 8265123224305089069100) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605092925651) (lf 666609713080860684) (lf 133605092925651) (lf 133605092925651)) (node (lf 13872528070710259515448) (lf 134153036005436) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013707411) (lf 6198808649475800924176) (lf 12013707411) (lf 12013707411)) (node (lf 4094107685) (lf 1008926170815397978) (lf 4094107685) (lf 4094107685)) (node (lf 68725987057749) (lf 81370034765844) (lf 68725987057749) (lf 68725987057749)) (lf 2056431)) (node (node (lf 51131384569869) (lf 4295344152) (lf 51131384569869) (lf 51131384569869)) (node (lf 102816351084699) (lf 860285396771553322) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 1062947375842476068) (lf 1892455) (lf 1892455)) (lf 3424567))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 92366493302824) (lf 31338833174565) (lf 31338833174565)) (node (lf 1908873) (lf 9002641686692668473352) (lf 1908873) (lf 1908873)) (node (lf 16443662547) (lf 8707746006181656166450) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946296333) (lf 100066497396790) (lf 1946296333) (lf 1946296333)) (node (lf 1062952877763674252) (lf 138546787123246) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135158293) (lf 76971988254732) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410180968632) (lf 9003074065242245660740) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5704491029) (lf 774698308261478416) (lf 5704491029) (lf 5704491029)) (node (lf 93696104730989123407757334) (lf 945830694914506760) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 8707664924895688933396) (lf 1827031) (lf 1827031)) (lf 8657969249)) (node (node (lf 846764701413228692) (lf 1008919572671741976) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8389107771) (lf 1062954527366152242) (lf 8389107771) (lf 8389107771)) (node (lf 13282160193960349040680) (lf 1044942872669356068) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 10939121688) (lf 13221568645) (lf 13221568645)) (node (lf 7046766601) (lf 1008898683024703528) (lf 7046766601) (lf 7046766601)) (node (lf 5033730061) (lf 1044909887320260616) (lf 5033730061) (lf 5033730061)) (node (lf 139104664576213) (lf 7453367412465659838520) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 774704907479523460) (lf 7516741696) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4362444841) (lf 954865381221597242) (lf 4362444841) (lf 4362444841)) (node (lf 134154714382484) (lf 7231952416195958210572) (lf 134154714382484) (lf 134154714382484)) (node (lf 68727329366109) (lf 15838576732) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 927820693310537744) (lf 14429642899) (lf 14429642899)) (node (lf 4362543159) (lf 1062954524816015372) (lf 4362543159) (lf 4362543159)) (node (lf 1925349) (lf 9002893894868871446548) (lf 1925349) (lf 1925349)) (lf 3293449)) (node (node (lf 1269911) (lf 8043537106642709839900) (lf 1269911) (lf 1269911)) (node (lf 139100906021037) (lf 891820491177246788) (lf 139100906021037) (lf 139100906021037)) (node (lf 7181262891) (lf 134148203970596) (lf 7181262891) (lf 7181262891)) (lf 3293523))) (node (node (node (lf 13355901063) (lf 92369915854888) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 819749697698054188) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714439) (lf 7453367386077380771848) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 1098979471933538360) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 1117012567442522202) (lf 1140957193) (lf 1140957193)) (node (lf 133603213598867) (lf 119854284357696) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357961242) (lf 115458116829196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153060609606975676)) (node (node (lf 6107127819) (lf 85764994203672) (lf 6107127819) (lf 6107127819)) (node (lf 136351858475176) (lf 108864469516324) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852597349) (lf 846767993437601828) (lf 7852597349) (lf 7852597349)) (lf 3440927)) (node (node (lf 4362346513) (lf 1116978477548290076) (lf 4362346513) (lf 4362346513)) (node (lf 581699) (lf 14966898758) (lf 581699) (lf 581699)) (node (lf 8389500973) (lf 8560199068592405823526) (lf 8389500973) (lf 8389500973)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 1008892085954936860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843527) (lf 15839256684) (lf 15503843527) (lf 15503843527)) (node (lf 7584211049) (lf 101167015591986) (lf 7584211049) (lf 7584211049))) (node (node (lf 9597722763) (lf 94568939651116) (lf 9597722763) (lf 9597722763)) (node (lf 4094009357) (lf 100059853537326) (lf 4094009357) (lf 4094009357)) (node (lf 133605361344659) (lf 7305577262904345001996) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775554793) (lf 108864805060676) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013756563) (lf 9297861653864642740240) (lf 12013756563) (lf 12013756563)) (node (lf 7852204069) (lf 1135030259722092640) (lf 7852204069) (lf 7852204069)) (node (lf 68725987057693) (lf 6936723450620822208532) (lf 68725987057693) (lf 68725987057693)) (lf 1958111)) (node (node (lf 85837127663781805736280076) (lf 136347495284760) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 12819185706) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040927463) (lf 101161244229668) (lf 16040927463) (lf 16040927463)) (lf 3440955))) (node (node (node (lf 872488965) (lf 89619861717008) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 9150404808059149271080) (lf 2751782921) (lf 2751782921)) (node (lf 6107521035) (lf 7231790284410349322248) (lf 6107521035) (lf 6107521035)) (node (lf 16846315731) (lf 11946131506) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720907) (lf 107214866481210) (lf 86321394720907) (lf 86321394720907)) (node (lf 3154436111) (lf 1135023662652096558) (lf 3154436111) (lf 3154436111)) (node (lf 64327135043605) (lf 7231871351402665394188) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 129755660517446) (lf 8255135803) (lf 8255135803))) (node (node (lf 954848892909928580) (lf 954842291477266448) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107859607) (lf 105012488011784) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457348640) (lf 101165002326036) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 17249050849)) (node (node (lf 270363) (lf 119854284357656) (lf 270363) (lf 270363)) (node (lf 4362575917) (lf 882806688410271800) (lf 4362575917) (lf 4362575917)) (node (lf 16712016103) (lf 1098987168514752548) (lf 16712016103) (lf 16712016103)) (lf 3260743))) (node (node (node (lf 882786900221427845) (lf 13087146008) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 128104447402121) (lf 1134999473396514856) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315628101) (lf 747672311108517896) (lf 7315628101) (lf 7315628101)) (node (lf 139104664461525) (lf 9002893914660080746552) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5301723147) (lf 138551552344128) (lf 5301723147) (lf 5301723147)) (node (lf 7583834157) (lf 8043735281518988918842) (lf 7583834157) (lf 7583834157)) (node (lf 12618104422856248672278) (lf 8707691942095406694412) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672121417788) (lf 134156257230956) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 963870385950048390) (lf 1008885487811166224) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558553) (lf 828743701672427540) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925351) (lf 9002902902068126203924) (lf 1925351) (lf 1925351)) (lf 3375385)) (node (node (lf 1237135) (lf 774704900902060060) (lf 1237135) (lf 1237135)) (node (lf 138551150198956) (lf 945863686705791044) (lf 138551150198956) (lf 138551150198956)) (node (lf 15906726059) (lf 6936777503711955402790) (lf 15906726059) (lf 15906726059)) (lf 3359063))) (node (node (node (lf 13745036271621) (lf 92369916002344) (lf 13745036271621) (lf 13745036271621)) (node (lf 837764100167843978) (lf 927836086473326636) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1843407) (lf 9002902895471056437256) (lf 1843407) (lf 1843407)) (node (lf 16712130743) (lf 7748515319844572790844) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956873) (lf 1117015865977405536) (lf 9731956873) (lf 9731956873)) (node (lf 1089973376418857106) (lf 136347495825472) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 999919527894007962) (lf 134149814779916) (lf 999919527894007962) (lf 999919527894007962)) (lf 1056891)) (node (node (lf 12550643867) (lf 85769423388696) (lf 12550643867) (lf 12550643867)) (node (lf 1531963) (lf 1564708) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 91265639432228) (lf 7315693637) (lf 7315693637)) (lf 3227941)) (node (node (lf 15100813469) (lf 9297996768450533867548) (lf 15100813469) (lf 15100813469)) (node (lf 1630403) (lf 13557555274) (lf 1630403) (lf 1630403)) (node (lf 138554371817700) (lf 1044926379995136038) (lf 138554371817700) (lf 138554371817700)) (lf 3178857)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 127005875298439) (lf 774711497971826728) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486466157489704943750) (lf 16375513183) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990771) (lf 7231970451485188653106) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 10939269166) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 102262098051118) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206032956583854226) (lf 8707529812508821061644) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303956283577) (lf 115461874925636) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1220629) (lf 7822176171160722800656) (lf 1220629) (lf 1220629)) (node (lf 7852236821) (lf 666607518017028104) (lf 7852236821) (lf 7852236821)) (node (lf 8389369885) (lf 93468420816916) (lf 8389369885) (lf 8389369885)) (lf 2105473)) (node (node (lf 103914386186389) (lf 102258876825624) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 860290894866645042) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911047) (lf 882808885621522468) (lf 16040911047) (lf 16040911047)) (lf 3408193))) (node (node (node (lf 1409392645) (lf 89619861864464) (lf 1409392645) (lf 1409392645)) (node (lf 3825541157) (lf 1008898681950699560) (lf 3825541157) (lf 3825541157)) (node (lf 129207314768011) (lf 9002677715489687502856) (lf 129207314768011) (lf 129207314768011)) (node (lf 2007157) (lf 1044932977064902706) (lf 2007157) (lf 2007157))) (node (node (lf 95117487743109) (lf 116561319460928) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154485265) (lf 1117015860944044078) (lf 3154485265) (lf 3154485265)) (node (lf 117112149942421) (lf 93467883945996) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980598971) (lf 127556905664586) (lf 16980598971) (lf 16980598971))) (node (node (lf 116558702747780) (lf 79172353769488) (lf 116558702747780) (lf 116558702747780)) (node (lf 135801968418983) (lf 860280996711710732) (lf 135801968418983) (lf 135801968418983)) (node (lf 140752589668512) (lf 103364025614356) (lf 140752589668512) (lf 140752589668512)) (lf 3187075)) (node (node (lf 221199) (lf 1135030259721961496) (lf 221199) (lf 221199)) (node (lf 68723839311917) (lf 12348809272) (lf 68723839311917) (lf 68723839311917)) (node (lf 136904835899561) (lf 1062960569982205988) (lf 136904835899561) (lf 136904835899561)) (lf 3457357))) (node (node (node (lf 4765048839) (lf 774708756574732316) (lf 4765048839) (lf 4765048839)) (node (lf 127554691580040) (lf 94562295332908) (lf 127554691580040) (lf 127554691580040)) (node (lf 1495254456089526284) (lf 97865662087176) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1117027414004498644) (lf 8707773031077955321912) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9731956871) (lf 981901280086278228) (lf 9731956871) (lf 9731956871)) (node (lf 7583637521) (lf 1135020364117164096) (lf 7583637521) (lf 7583637521)) (node (lf 1108007568553951430) (lf 107761535320076) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067245757) (lf 9003074085033454960744) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10330320810210796666888) (lf 954842293356625936) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4362543129) (lf 9932890132) (lf 4362543129) (lf 4362543129)) (node (lf 1990891) (lf 9932865556) (lf 1990891) (lf 1990891)) (lf 3375389)) (node (node (lf 1318945) (lf 8264916049926136627228) (lf 1318945) (lf 1318945)) (node (lf 516155) (lf 107758515617860) (lf 516155) (lf 516155)) (node (lf 16846250155) (lf 8707709970787567370278) (lf 16846250155) (lf 16846250155)) (lf 3391835))) (node (node (node (lf 9731907719) (lf 107213658914856) (lf 9731907719) (lf 9731907719)) (node (lf 1053944578863022218) (lf 1008900880973955116) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15034073232) (lf 9002956938666584981512) (lf 15034073232) (lf 15034073232)) (node (lf 16577781943) (lf 9002893916859104002108) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715081) (lf 1135043458626453624) (lf 10805715081) (lf 10805715081)) (node (lf 3825623061) (lf 8265105228598277226574) (lf 3825623061) (lf 3825623061)) (node (lf 6510321755) (lf 9003074034455920082956) (lf 6510321755) (lf 6510321755)) (lf 974959)) (node (node (lf 12550627467) (lf 92366493253656) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 6376095780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778560549) (lf 1062942977795899428) (lf 6778560549) (lf 6778560549)) (lf 3211559)) (node (node (lf 319523) (lf 1008892084880932892) (lf 319523) (lf 319523)) (node (lf 5704818693) (lf 14094426194) (lf 5704818693) (lf 5704818693)) (node (lf 1135037413930598572) (lf 101166478721066) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342697)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 837761893560336424) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1908935) (lf 6567671468958578475016) (lf 1908935) (lf 1908935)) (node (lf 8255332435) (lf 9002857882564526833714) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624500363) (lf 10939662382) (lf 13624500363) (lf 13624500363)) (node (lf 130304812884109) (lf 119852807749678) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327672045651) (lf 801717702841630732) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445854497302812360888) (lf 134153572876356) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46731190542357) (lf 9297915697060171284496) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716799950965997588) (lf 882810539452432392) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 778327) (lf 7305712375291212873748) (lf 778327) (lf 778327)) (lf 8658067521)) (node (node (lf 103914654638221) (lf 123151745286168) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026781) (lf 12819251250) (lf 35738222026781) (lf 35738222026781)) (node (lf 15503777959) (lf 1098981670956531748) (lf 15503777959) (lf 15503777959)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 1008913528579162128) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999397) (lf 8265069178910537269288) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053962173196812426) (lf 882780298319003656) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389566549) (lf 7231970454783723536440) (lf 8389566549) (lf 8389566549))) (node (node (lf 702640716170477700) (lf 123156241842240) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583686697) (lf 100063074844726) (lf 7583686697) (lf 7583686697)) (node (lf 117112082825364) (lf 97865930522636) (lf 117112082825364) (lf 117112082825364)) (node (lf 16846250171) (lf 8707908148962381332554) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 7896026197850478526480) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 909832137485139980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 7453367392674450538516) (lf 876647) (lf 876647)) (lf 3285391)) (node (node (lf 1319067) (lf 756690503600504860) (lf 1319067) (lf 1319067)) (node (lf 8389107741) (lf 882810542942093372) (lf 8389107741) (lf 8389107741)) (node (lf 1925227) (lf 15838576676) (lf 1925227) (lf 1925227)) (lf 3490127))) (node (node (node (lf 13355786375) (lf 107212853215260) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 94565516558380) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339913230) (lf 828737104401334280) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147507) (lf 129754720993336) (lf 8121147507) (lf 8121147507))) (node (node (lf 927820697673220230) (lf 1008923977362178134) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 92487031319406406267060242) (lf 1117009263874179136) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9076798001593970114710) (lf 108861046964236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224653501)) (node (node (lf 10330428900450345582600) (lf 1116971880479064080) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8120639513) (lf 105015306240036) (lf 8120639513) (lf 8120639513)) (node (lf 1990819) (lf 1062930883168403476) (lf 1990819) (lf 1990819)) (lf 3490077)) (node (node (lf 6509830173) (lf 954848888547033116) (lf 6509830173) (lf 6509830173)) (node (lf 1564855) (lf 1062957271447494724) (lf 1564855) (lf 1564855)) (node (lf 7584194667) (lf 882796792604295206) (lf 7584194667) (lf 7584194667)) (lf 3408225))) (node (node (node (lf 11342520453) (lf 94562295316515) (lf 11342520453) (lf 11342520453)) (node (lf 3020251149) (lf 927836088755142700) (lf 3020251149) (lf 3020251149)) (node (lf 102157552558725185994768402) (lf 134149546344456) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528440393833) (lf 9002956967253887303740) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570207763) (lf 79169132363792) (lf 5570207763) (lf 5570207763)) (node (lf 7852236851) (lf 8265123246295321624660) (lf 7852236851) (lf 7852236851)) (node (lf 8389369947) (lf 882786895388770324) (lf 8389369947) (lf 8389369947)) (lf 2105591)) (node (node (lf 1286173) (lf 94562295316504) (lf 1286173) (lf 1286173)) (node (lf 138001394393267) (lf 882796792805621798) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443613413) (lf 891810587452260388) (lf 16443613413) (lf 16443613413)) (lf 3359023)) (node (node (lf 1400995) (lf 8265069172313467502620) (lf 1400995) (lf 1400995)) (node (lf 1026937276495052932) (lf 1062964968028889170) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211047) (lf 107763548586026) (lf 7584211047) (lf 7584211047)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 8265123215508996046876) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736550504384708614) (lf 15570108511) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911055) (lf 1098971775352143914) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033271307) (lf 954870334929666092) (lf 5033271307) (lf 5033271307)) (node (lf 4094009381) (lf 1008900882047959084) (lf 4094009381) (lf 4094009381)) (node (lf 118211795902611) (lf 6567707499954620760076) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872496543863466164280) (lf 1044938474623041596) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161191059) (lf 702640709794234384) (lf 14161191059) (lf 14161191059)) (node (lf 4094107669) (lf 9150593986731289870426) (lf 4094107669) (lf 4094107669)) (node (lf 53332555767837) (lf 1044916484390027284) (lf 53332555767837) (lf 53332555767837)) (lf 2056383)) (node (node (lf 85835946946058649289785356) (lf 116553870065688) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001260109995) (lf 860290894329774122) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274567) (lf 1098976173398310948) (lf 7047274567) (lf 7047274567)) (lf 3506487))) (node (node (node (lf 1597587) (lf 734172510832263184) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 1116985074618056744) (lf 22542605918217) (lf 22542605918217)) (node (lf 127556637982856) (lf 666607514057605128) (lf 127556637982856) (lf 127556637982856)) (node (lf 16443662515) (lf 9002893911361545863218) (lf 16443662515) (lf 16443662515))) (node (node (lf 3020038157) (lf 1008913531129298998) (lf 3020038157) (lf 3020038157)) (node (lf 129754989961356) (lf 981901273039798318) (lf 129754989961356) (lf 129754989961356)) (node (lf 64327672045637) (lf 1044912086343516172) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056315) (lf 111063962566726) (lf 2056315) (lf 2056315))) (node (node (lf 117108525670547) (lf 819734300642885648) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 12818907144) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 9002812830075578630164) (lf 1827023) (lf 1827023)) (lf 8657969217)) (node (node (lf 846764701413228684) (lf 116555749425176) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 33539064438813) (lf 1098983324385181746) (lf 33539064438813) (lf 33539064438813)) (node (lf 13282196222757368004648) (lf 1062957271447273508) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162439))) (node (node (node (lf 10000375941) (lf 10939269144) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999369) (lf 9150593959243499175976) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315628107) (lf 1062924286098178056) (lf 7315628107) (lf 7315628107)) (node (lf 139104933028069) (lf 107764488110136) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171471) (lf 13087146048) (lf 1171471) (lf 1171471)) (node (lf 3020234769) (lf 102262098100282) (lf 3020234769) (lf 3020234769)) (node (lf 1761367) (lf 7453313345080875483148) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 16375513180) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159239) (lf 954842291477413904) (lf 12282159239) (lf 12282159239)) (node (lf 3825655849) (lf 105013292859412) (lf 3825655849) (lf 3825655849)) (node (lf 1990885) (lf 108861583835156) (lf 1990885) (lf 1990885)) (lf 3326217)) (node (node (lf 1269903) (lf 8264898035527627112476) (lf 1269903) (lf 1269903)) (node (lf 139100906021021) (lf 891820484734795844) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040960235) (lf 1062977062656868388) (lf 16040960235) (lf 16040960235)) (lf 3342675))) (node (node (node (lf 13356032135) (lf 107213658374184) (lf 13356032135) (lf 13356032135)) (node (lf 102815948431499) (lf 9150404810258172526636) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893165199) (lf 107761266884616) (lf 13893165199) (lf 13893165199)) (node (lf 16712130803) (lf 8707908139066776682552) (lf 16712130803) (lf 16712130803))) (node (node (lf 2214731785) (lf 1135026965952036954) (lf 2214731785) (lf 2214731785)) (node (lf 837769598262853778) (lf 123152819290176) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357895706) (lf 9395994636) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1153060609606910140)) (node (node (lf 6107389979) (lf 85766202163224) (lf 6107389979) (lf 6107389979)) (node (lf 16644513974) (lf 111063492804644) (lf 16644513974) (lf 16644513974)) (node (lf 7047258181) (lf 882796790993436708) (lf 7047258181) (lf 7047258181)) (lf 3522847)) (node (node (lf 6509830161) (lf 1134992876326207516) (lf 6509830161) (lf 6509830161)) (node (lf 614467) (lf 1044943972181205062) (lf 614467) (lf 614467)) (node (lf 110016824881924623630630956) (lf 127554489745446) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3539297)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 100616656707719) (lf 9298167905236374257692) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893165191) (lf 15838576735) (lf 13893165191) (lf 13893165191)) (node (lf 7584194665) (lf 828760194145517618) (lf 7584194665) (lf 7584194665))) (node (node (lf 10403029131) (lf 94565516730412) (lf 10403029131) (lf 10403029131)) (node (lf 7315365933) (lf 1008906378532012078) (lf 7315365933) (lf 7315365933)) (node (lf 8929206034056162730178) (lf 7453151215494289850380) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775554745) (lf 111063828348996) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161240211) (lf 6346436645261274316816) (lf 14161240211) (lf 14161240211)) (node (lf 7852204053) (lf 1826879) (lf 7852204053) (lf 7852204053)) (node (lf 8389369941) (lf 91269397528596) (lf 8389369941) (lf 8389369941)) (lf 1958079)) (node (node (lf 85837127663780156267462668) (lf 100059853537304) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150620029098) (lf 11409285162) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577798375) (lf 1044936275599491108) (lf 16577798375) (lf 16577798375)) (lf 3244349))) (node (node (node (lf 1409359877) (lf 107212047761424) (lf 1409359877) (lf 1409359877)) (node (lf 7046766631) (lf 837761893963087912) (lf 7046766631) (lf 7046766631)) (node (lf 58829979639883) (lf 81372987424776) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846315699) (lf 127555295051826) (lf 16846315699) (lf 16846315699))) (node (node (lf 95117487743115) (lf 102265521045562) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943849737030778894) (lf 117655261069358) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308438262509879316) (lf 91268860657676) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980599027) (lf 134153707094086) (lf 16980599027) (lf 16980599027))) (node (node (lf 116558702747794) (lf 963849490866225168) (lf 116558702747794) (lf 116558702747794)) (node (lf 135802102669479) (lf 1044909887320743944) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 828743701471100948) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17249018081)) (node (node (lf 270359) (lf 1135026961187029016) (lf 270359) (lf 270359)) (node (lf 4362575901) (lf 891817741928415288) (lf 4362575901) (lf 4362575901)) (node (lf 136904835915945) (lf 13556596772) (lf 136904835915945) (lf 136904835915945)) (lf 3293511))) (node (node (node (lf 1105927) (lf 756690501989851164) (lf 1105927) (lf 1105927)) (node (lf 128105521160329) (lf 9298275998224501112872) (lf 128105521160329) (lf 128105521160329)) (node (lf 6241689613) (lf 8560036922513145774088) (lf 6241689613) (lf 6241689613)) (node (lf 9298276040563618513108) (lf 108863999754296) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5301723143) (lf 1008919577168183374) (lf 5301723143) (lf 5301723143)) (node (lf 7583670289) (lf 954876376337989696) (lf 7583670289) (lf 7583670289)) (node (lf 12618104422856248573974) (lf 103363488743436) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852565098911132447113276) (lf 1062977062656868444) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31337759301641) (lf 79172353916944) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524816023607) (lf 882810540257738772) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990887) (lf 111060607123476) (lf 1990887) (lf 1990887)) (lf 3408153)) (node (node (lf 1564823) (lf 6862963500321660567580) (lf 1564823) (lf 1564823)) (node (lf 138551150198940) (lf 13154902084) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040943819) (lf 101166210285606) (lf 16040943819) (lf 16040943819)) (lf 3424599))) (node (node (node (lf 9740061023700435124228) (lf 107213658521640) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053944578930204834) (lf 954857684640202796) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1695889) (lf 111059801817096) (lf 1695889) (lf 1695889)) (node (lf 16577880279) (lf 107764756545596) (lf 16577880279) (lf 16577880279))) (node (node (lf 88520417976457) (lf 1135030264486920288) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 138546787516480) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126021967331868826) (lf 1062926485121892364) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1056887)) (node (node (lf 14698127515) (lf 1134992876326060056) (lf 14698127515) (lf 14698127515)) (node (lf 33539064487979) (lf 778276) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693605) (lf 1044926379994693668) (lf 7315693605) (lf 7315693605)) (lf 3309861)) (node (node (lf 15100813457) (lf 927827290380304412) (lf 15100813457) (lf 15100813457)) (node (lf 1663171) (lf 13556768842) (lf 1663171) (lf 1663171)) (node (lf 1135037413930598572) (lf 8707908129171172032550) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 819747502366670982) (lf 774711499179786280) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1630405) (lf 1099005865245966440) (lf 1630405) (lf 1630405)) (node (lf 7852679251) (lf 103366038880306) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624270987) (lf 13086752814) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059277) (lf 113254932676654) (lf 103915460059277) (lf 103915460059277)) (node (lf 8929206034056095482002) (lf 9002677717688710758412) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641238713) (lf 13154091076) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1677893651) (lf 8043537100045640073232) (lf 1677893651) (lf 1677893651)) (node (lf 7852040213) (lf 105012487553032) (lf 7852040213) (lf 7852040213)) (node (lf 1826911) (lf 6789203541226405904404) (lf 1826911) (lf 1826911)) (lf 8658067577)) (node (node (lf 103914386186381) (lf 113254932676632) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548349) (lf 882810542271004722) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 12616957988) (lf 16040911015) (lf 16040911015)) (lf 3440961))) (node (node (node (lf 2483134469) (lf 107212047908880) (lf 2483134469) (lf 2483134469)) (node (lf 2751766537) (lf 92366493450280) (lf 2751766537) (lf 2751766537)) (node (lf 1053962173398212802) (lf 747672307484622856) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727597867093) (lf 1098976173398655026) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95118293082253) (lf 117658683621440) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583686701) (lf 1135030259721961518) (lf 7583686701) (lf 7583686701)) (node (lf 134704470319253) (lf 8707628891700623392780) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315739) (lf 129755928952906) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237015) (lf 1116971880478523408) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 860285394758287372) (lf 135801968320663) (lf 135801968320663)) (node (lf 843877) (lf 8560136008302017871892) (lf 843877) (lf 843877)) (lf 3195139)) (node (node (lf 188431) (lf 136347495825432) (lf 188431) (lf 188431)) (node (lf 68723839311901) (lf 14966784056) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241449) (lf 14093533220) (lf 15638241449) (lf 15638241449)) (lf 3359055))) (node (node (node (lf 9597689991) (lf 89620667023388) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468488) (lf 954857684640055340) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695823) (lf 8707664918298619166728) (lf 1695823) (lf 1695823)) (node (lf 1135041812513980628) (lf 115461069619256) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13892722831) (lf 116561319690324) (lf 13892722831) (lf 13892722831)) (node (lf 7583834129) (lf 981901273039798336) (lf 7583834129) (lf 7583834129)) (node (lf 999917328870719638) (lf 882782498953134092) (lf 999917328870719638) (lf 999917328870719638)) (lf 139105067180221)) (node (node (lf 10330428900450345598996) (lf 963849492611383312) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120705081) (lf 14966489108) (lf 8120705081) (lf 8120705081)) (node (lf 1925315) (lf 127553281785876) (lf 1925315) (lf 1925315)) (lf 3391773)) (node (node (lf 2214830105) (lf 774704905331245084) (lf 2214830105) (lf 2214830105)) (node (lf 516151) (lf 1044942878508122180) (lf 516151) (lf 516151)) (node (lf 15772246187) (lf 9002857875967457067046) (lf 15772246187) (lf 15772246187)) (lf 3490139))) (node (node (node (lf 11342520455) (lf 1134999476013858856) (lf 11342520455) (lf 11342520455)) (node (lf 1417261) (lf 94565516705836) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 9127559176) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 891816086486958140) (lf 16577650871) (lf 16577650871))) (node (node (lf 720655664502898824) (lf 702640708586242064) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852204083) (lf 8265123242996786741326) (lf 7852204083) (lf 7852204083)) (node (lf 68725987057755) (lf 801722100888141844) (lf 68725987057755) (lf 68725987057755)) (lf 974943)) (node (node (lf 14698111115) (lf 1116985074618007576) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 127556167467044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906709733) (lf 828760191729549348) (lf 15906709733) (lf 15906709733)) (lf 3309863)) (node (node (lf 352291) (lf 85769423683612) (lf 352291) (lf 352291)) (node (lf 11953940565910645915652) (lf 14093639762) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 138554371768492) (lf 103365502009386) (lf 138554371768492) (lf 138554371768492)) (lf 3178861)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 92363272077352) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630345) (lf 7231754255613330292744) (lf 1630345) (lf 1630345)) (node (lf 7718199347) (lf 7453367409167124955186) (lf 7718199347) (lf 7718199347))) (node (node (lf 7453250302387237781643) (lf 13087146030) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103365704237196) (lf 123151745286190) (lf 103365704237196) (lf 103365704237196)) (node (lf 51132995624981) (lf 882782497342259212) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284664) (lf 1062957271447470148) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677893637) (lf 774698303832293392) (lf 1677893637) (lf 1677893637)) (node (lf 1499191) (lf 882780300131205128) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 97866467393556) (lf 778319) (lf 778319)) (lf 8658034801)) (node (node (lf 103914386137229) (lf 7516717080) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311931) (lf 11946156082) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076870068535266164902) (lf 909834881834975268) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178821))) (node (node (node (lf 4630814725) (lf 89619862257680) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 954855487496159272) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058124478159274122) (lf 891787497707962376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 112434676557187077582389332) (lf 103366441533496) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 774698310208405636) (lf 123158389325888) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362461201) (lf 1116992771199598646) (lf 4362461201) (lf 4362461201)) (node (lf 134154714497172) (lf 8560090967907697573900) (lf 134154714497172) (lf 134154714497172)) (node (lf 16846119099) (lf 14093615186) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 819734304535265296) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651826838) (lf 12818939916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942115) (lf 107762072190996) (lf 942115) (lf 942115)) (lf 3293443)) (node (node (lf 1319063) (lf 7600815248872875294748) (lf 1319063) (lf 1319063)) (node (lf 68723570745373) (lf 12819333180) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315742795) (lf 16375513124) (lf 7315742795) (lf 7315742795)) (lf 3162451))) (node (node (node (lf 11208351879) (lf 89620667564060) (lf 11208351879) (lf 11208351879)) (node (lf 32438747504683) (lf 1116987273641312300) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198023) (lf 8560117987306438590472) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 134152767569976) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 117660831318102) (lf 1187857) (lf 1187857)) (node (lf 102816619585683) (lf 1135023662652096576) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 111060070252556) (lf 1794139) (lf 1794139)) (lf 139104664527037)) (node (node (lf 1269787) (lf 1134986279256981520) (lf 1269787) (lf 1269787)) (node (lf 66524816023577) (lf 105015977410596) (lf 66524816023577) (lf 66524816023577)) (node (lf 8929278100447367282850) (lf 1098959680724238356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522845)) (node (node (lf 2214797329) (lf 963856087935991836) (lf 2214797329) (lf 2214797329)) (node (lf 4362575929) (lf 1098986074036666436) (lf 4362575929) (lf 4362575929)) (node (lf 7584194661) (lf 8560172046994641551398) (lf 7584194661) (lf 7584194661)) (lf 3440993))) (node (node (node (lf 11342585993) (lf 94568939257900) (lf 11342585993) (lf 11342585993)) (node (lf 7315234859) (lf 8043735273822407524396) (lf 7315234859) (lf 7315234859)) (node (lf 102158438002440724053245970) (lf 1044909887320719368) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306077753) (lf 12617220156) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570453523) (lf 1008885487810838544) (lf 5570453523) (lf 5570453523)) (node (lf 3422855189) (lf 1008922872280514644) (lf 3422855189) (lf 3422855189)) (node (lf 6241869853) (lf 891794094777729044) (lf 6241869853) (lf 6241869853)) (lf 2105583)) (node (node (lf 33537050976269) (lf 954857684640038936) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399583387) (lf 12819152934) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906676933) (lf 11945787428) (lf 15906676933) (lf 15906676933)) (lf 3162419)) (node (node (lf 1466531) (lf 8043735265026314502172) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 1564764) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 9002893906963499352106) (lf 7584211023) (lf 7584211023)) (lf 3457393))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 88858040197222780681601030) (lf 981870488190664732) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768159698950) (lf 15571083368) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407344877774) (lf 8707908131370195288106) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 5033385995) (lf 981879287706239020) (lf 5033385995) (lf 5033385995)) (node (lf 3020201997) (lf 1116987273641852972) (lf 3020201997) (lf 3020201997)) (node (lf 133605361361107) (lf 6789068428839538032652) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070710259417144) (lf 1062952873400959036) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12013723795) (lf 702640711002193936) (lf 12013723795) (lf 12013723795)) (node (lf 7852236857) (lf 9298167939321234718810) (lf 7852236857) (lf 7852236857)) (node (lf 8389402717) (lf 1062930883167944724) (lf 8389402717) (lf 8389402717)) (lf 2023663)) (node (node (lf 85837127537679366701088780) (lf 123151745138712) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001260109979) (lf 882810541734133802) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274535) (lf 846777889042399268) (lf 7047274535) (lf 7047274535)) (lf 3522871))) (node (node (node (lf 7158066364012550996100) (lf 756694357259911184) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 1134999473395974184) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 6567707497755597504520) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 9002902918560800620594) (lf 16577880275) (lf 16577880275))) (node (node (lf 3020136461) (lf 100066497790006) (lf 3020136461) (lf 3020136461)) (node (lf 3154468903) (lf 1008922871206674478) (lf 3154468903) (lf 3154468903)) (node (lf 51132995510293) (lf 1062926485121433612) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615707) (lf 13288308806) (lf 8389615707) (lf 8389615707))) (node (node (lf 117108525670533) (lf 837748699420803088) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 9127583752) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 6936804515414115024916) (lf 1843297) (lf 1843297)) (lf 8657838145)) (node (node (lf 846763051944411276) (lf 1117009263874179096) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723570860077) (lf 846777891391242296) (lf 68723570860077) (lf 68723570860077)) (node (lf 13282196226605860044840) (lf 1098986069003108388) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 119859854393368) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 9298167911833444024360) (lf 101716168335497) (lf 101716168335497)) (node (lf 6241738765) (lf 1098953083654012936) (lf 6241738765) (lf 6241738765)) (node (lf 139104933028053) (lf 882806688208945208) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3154255887) (lf 136350381572160) (lf 3154255887) (lf 3154255887)) (node (lf 7583670313) (lf 1135009369000771642) (lf 7583670313) (lf 7583670313)) (node (lf 65426781003847) (lf 101164465455116) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658419772) (lf 129757942218856) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429642887) (lf 963849490866372624) (lf 14429642887) (lf 14429642887)) (node (lf 3825655833) (lf 860280997248581652) (lf 3825655833) (lf 3825655833)) (node (lf 1876163) (lf 891794096254402580) (lf 1876163) (lf 1876163)) (lf 3293453)) (node (node (lf 1564827) (lf 756690506821730332) (lf 1564827) (lf 1564827)) (node (lf 139100905906333) (lf 909834889686761540) (lf 139100905906333) (lf 139100905906333)) (node (lf 16846266603) (lf 1099005860212703268) (lf 16846266603) (lf 16846266603)) (lf 3391829))) (node (node (node (lf 7305658333200028598407) (lf 819747502097350696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167038635) (lf 837764092986343468) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714383) (lf 8707745983091911983112) (lf 16040714383) (lf 16040714383)) (node (lf 16712130791) (lf 7305793462074738245692) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035172900632860393480) (lf 123156241973344) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1089973376620322978) (lf 1117015860944044096) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120410684874907) (lf 127552744914956) (lf 120410684874907) (lf 120410684874907)) (lf 1139548161054703804)) (node (node (lf 10537361555) (lf 981870486713761816) (lf 10537361555) (lf 10537361555)) (node (lf 136351858475176) (lf 115461539381284) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047258149) (lf 909818389160312868) (lf 7047258149) (lf 7047258149)) (lf 3178789)) (node (node (lf 6510092321) (lf 837755296893321244) (lf 6510092321) (lf 6510092321)) (node (lf 680003) (lf 1098987173548294214) (lf 680003) (lf 680003)) (node (lf 139104127639725) (lf 129753513033766) (lf 139104127639725) (lf 139104127639725)) (lf 3162467)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 1116978477548830748) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503909063) (lf 15839518828) (lf 15503909063) (lf 15503909063)) (node (lf 8657969261) (lf 8707691962986127622194) (lf 8657969261) (lf 8657969261))) (node (node (lf 11476770955) (lf 100066497314862) (lf 11476770955) (lf 11476770955)) (node (lf 7315234829) (lf 100063074762798) (lf 7315234829) (lf 7315234829)) (node (lf 8043744303020015894674) (lf 81373255860236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775456441) (lf 909834883042984004) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161436819) (lf 756683905322778640) (lf 14161436819) (lf 14161436819)) (node (lf 4093943829) (lf 860264503768612872) (lf 4093943829) (lf 4093943829)) (node (lf 6241820701) (lf 6789167512429386874900) (lf 6241820701) (lf 6241820701)) (lf 1827007)) (node (node (lf 85837127663781805736230924) (lf 100063074762776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150620029082) (lf 14966669354) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638257863) (lf 1062950674377408548) (lf 15638257863) (lf 15638257863)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 819744752043212816) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174537) (lf 954855485616947240) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233317385788735498) (lf 666607517815701512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16309182643) (lf 129754318340146) (lf 16309182643) (lf 16309182643))) (node (node (lf 95118293049483) (lf 107214866874426) (lf 95118293049483) (lf 95118293049483)) (node (lf 3154485289) (lf 119854284357678) (lf 3154485289) (lf 3154485289)) (node (lf 12544308438262509764628) (lf 8560036924712169029644) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980599019) (lf 115462277578826) (lf 16980599019) (lf 16980599019))) (node (node (lf 116558232961156) (lf 981863889644142608) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802102669463) (lf 860268902083624972) (lf 135802102669463) (lf 135802102669463)) (node (lf 12987084341976450695200) (lf 8707691946493453205524) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 141304157634784)) (node (node (lf 778273) (lf 123152819290136) (lf 778273) (lf 778273)) (node (lf 8389140541) (lf 12348547128) (lf 8389140541) (lf 8389140541)) (node (lf 15638257833) (lf 111056849027108) (lf 15638257833) (lf 15638257833)) (lf 3342663))) (node (node (node (lf 2617319431) (lf 756694358065217564) (lf 2617319431) (lf 2617319431)) (node (lf 101166412513416) (lf 819749693805674540) (lf 101166412513416) (lf 101166412513416)) (node (lf 7315431437) (lf 7305712368694143107080) (lf 7315431437) (lf 7315431437)) (node (lf 1135043461982863588) (lf 111063023042616) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301985295) (lf 113262784806990) (lf 5301985295) (lf 5301985295)) (node (lf 4362412049) (lf 1008919572671742016) (lf 4362412049) (lf 4362412049)) (node (lf 135804116164807) (lf 846753701934104588) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792886373586534460) (lf 1099005860212703324) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31337759285257) (lf 1116971880478670864) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136281) (lf 945860935041040404) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 8707773011286746021908) (lf 1892547) (lf 1892547)) (lf 3424537)) (node (node (lf 1564815) (lf 774704902110019612) (lf 1564815) (lf 1564815)) (node (lf 138551150084252) (lf 13154115652) (lf 138551150084252) (lf 138551150084252)) (node (lf 16040943787) (lf 8560118003799113007142) (lf 16040943787) (lf 16040943787)) (lf 3490135))) (node (node (node (lf 9740061028098481635332) (lf 981877088682983464) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1053936882281627786) (lf 963864884029161516) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15101190289) (lf 8707773004689676255240) (lf 15101190289) (lf 15101190289)) (node (lf 16577880247) (lf 882808887232200764) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731940489) (lf 136350381572208) (lf 9731940489) (lf 9731940489)) (node (lf 4094107699) (lf 8265096221399022469198) (lf 4094107699) (lf 4094107699)) (node (lf 1126021967331803290) (lf 1098955282677727244) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1056863)) (node (node (lf 12550627475) (lf 92362064068632) (lf 12550627475) (lf 12550627475)) (node (lf 32439015923739) (lf 1826852) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564549) (lf 846770192460890148) (lf 7852564549) (lf 7852564549)) (lf 3326245)) (node (node (lf 123156108116112) (lf 954848888547180572) (lf 123156108116112) (lf 123156108116112)) (node (lf 1728707) (lf 14966931530) (lf 1728707) (lf 1728707)) (node (lf 130307833233580) (lf 6936777505910978658346) (lf 130307833233580) (lf 130307833233580)) (lf 3260777)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 1035927981128999074) (lf 774711502401011752) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15637995717) (lf 5460866824533992112136) (lf 15637995717) (lf 15637995717)) (node (lf 7852679219) (lf 846774592655032370) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476885643) (lf 119857706909742) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884139) (lf 116553870213166) (lf 130304812884139) (lf 130304812884139)) (node (lf 1744981) (lf 747674506507878412) (lf 1744981) (lf 1744981)) (node (lf 141303956185273) (lf 127556503011396) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46730922074131) (lf 8264898028930557345808) (lf 46730922074131) (lf 46730922074131)) (node (lf 11363716799950966112276) (lf 74773166325768) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 794719) (lf 6936777493816350752788) (lf 794719) (lf 794719)) (lf 8658067569)) (node (node (lf 88521223348365) (lf 116553870213144) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575931) (lf 891817741525762098) (lf 4362575931) (lf 4362575931)) (node (lf 16577781959) (lf 103360267517988) (lf 16577781959) (lf 16577781959)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 954870333050617872) (lf 4630618117) (lf 4630618117)) (node (lf 7046766629) (lf 1116985074618204200) (lf 7046766629) (lf 7046766629)) (node (lf 981897982089117834) (lf 801715503818375176) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389599349) (lf 8707908135768241799218) (lf 8389599349) (lf 8389599349))) (node (node (lf 95118293049477) (lf 119857706909760) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362461225) (lf 136347495825454) (lf 4362461225) (lf 4362461225)) (node (lf 134704470204565) (lf 7231925394598193938444) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315707) (lf 134153975529546) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677910035) (lf 1134986279256440848) (lf 1677910035) (lf 1677910035)) (node (lf 7010591510958326464662) (lf 860288693293219852) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876645) (lf 9002857866071852417044) (lf 876645) (lf 876645)) (lf 3219847)) (node (node (lf 778263) (lf 138546787516440) (lf 778263) (lf 778263)) (node (lf 4094009373) (lf 105015709237304) (lf 4094009373) (lf 4094009373)) (node (lf 16712016041) (lf 753700) (lf 16712016041) (lf 16712016041)) (lf 3408207))) (node (node (node (lf 10134560903) (lf 837759151358033948) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468488) (lf 963864884029014060) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 43435743043599) (lf 9002812823478508863496) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135043461982748884) (lf 12348784696) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 13892706443) (lf 1117009268907638868) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 1008922871206674496) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 8707745985290935238668) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224719085)) (node (node (lf 10330428896601853558792) (lf 981863891120898064) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825541145) (lf 1044940126843371540) (lf 3825541145) (lf 3825541145)) (node (lf 1925283) (lf 129752305074196) (lf 1925283) (lf 1925283)) (lf 3440925)) (node (node (lf 2214830097) (lf 9297933718055750565916) (lf 2214830097) (lf 2214830097)) (node (lf 516143) (lf 1044942872669577284) (lf 516143) (lf 516143)) (node (lf 9224444023324234301610) (lf 7453367402570055188518) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3318163))) (node (node (node (lf 92918464454789) (lf 94568939110444) (lf 92918464454789) (lf 92918464454789)) (node (lf 3020251173) (lf 1116987273641459756) (lf 3020251173) (lf 3020251173)) (node (lf 50033618231379) (lf 127552476479496) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150697582724241866934) (lf 909830484996472892) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 756683904919994384) (lf 1204243) (lf 1204243)) (node (lf 4094058533) (lf 1008919573745631310) (lf 4094058533) (lf 4094058533)) (node (lf 53332555816989) (lf 828743699055018004) (lf 53332555816989) (lf 53332555816989)) (lf 115457138689183988937637950)) (node (node (lf 14698373275) (lf 1134999473395925016) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648939) (lf 129755190755364) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443580645) (lf 846774590507466788) (lf 16443580645) (lf 16443580645)) (lf 3162411)) (node (node (lf 417827) (lf 1116978477548437532) (lf 417827) (lf 417827)) (node (lf 15369674949) (lf 14966997074) (lf 15369674949) (lf 15369674949)) (node (lf 1957999) (lf 8707709972986590625834) (lf 1957999) (lf 1957999)) (lf 3244397)))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 954855485616799784) (lf 1384489) (lf 1384489)) (node (lf 1908933) (lf 76974940848136) (lf 1908933) (lf 1908933)) (node (lf 16577896691) (lf 107764085456946) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 136350381572142) (lf 1155085) (lf 1155085)) (node (lf 129754989961386) (lf 7516717102) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327135158341) (lf 909804095509135372) (lf 64327135158341) (lf 64327135158341)) (node (lf 1121531563521933496) (lf 8707908145663846449220) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 46730922074117) (lf 774698305040252944) (lf 46730922074117) (lf 46730922074117)) (node (lf 93694038668630720082395158) (lf 891817738707189768) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843423) (lf 801722103706828820) (lf 1843423) (lf 1843423)) (lf 8658034785)) (node (node (lf 6936696433977169445004) (lf 136347495432216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094124077) (lf 105015306584114) (lf 4094124077) (lf 4094124077)) (node (lf 1908841) (lf 13153894436) (lf 1908841) (lf 1908841)) (lf 3195205))) (node (node (node (lf 9463472261) (lf 107212048302096) (lf 9463472261) (lf 9463472261)) (node (lf 3825541129) (lf 8265123222106065813544) (lf 3825541129) (lf 3825541129)) (node (lf 6241738821) (lf 9127100424) (lf 6241738821) (lf 6241738821)) (node (lf 139104933028083) (lf 846777891189915704) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 774704907479523466) (lf 7516717091) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7583834159) (lf 8265069186607118663734) (lf 7583834159) (lf 7583834159)) (node (lf 1098995421161226388) (lf 8707664920497642422284) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298289549712696230074) (lf 134154512400466) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838921751) (lf 837748699823554576) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 9396019212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 8560172037099036901396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178761)) (node (node (lf 1319055) (lf 7822176177757792567324) (lf 1319055) (lf 1319055)) (node (lf 95509714830349899919622172) (lf 12617244732) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7315742763) (lf 127550328897572) (lf 7315742763) (lf 7315742763)) (lf 3195219))) (node (node (node (lf 13355835527) (lf 107212853608476) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532267570048622626) (lf 1135001672419229740) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16040714443) (lf 103363220307976) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 1044936275599786040) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973581) (lf 1008926176385433690) (lf 1140973581) (lf 1140973581)) (node (lf 133603213631667) (lf 117655261069376) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 909804096717406220) (lf 51133398278219) (lf 51133398278219)) (lf 1153060609606975724)) (node (node (lf 3959660571) (lf 756690501989793816) (lf 3959660571) (lf 3959660571)) (node (lf 136901614297257) (lf 107764957872164) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876069) (lf 8707908119275567382548) (lf 1876069) (lf 1876069)) (lf 3359007)) (node (node (lf 4362346521) (lf 1008892084880785436) (lf 4362346521) (lf 4362346521)) (node (lf 96718788228421268288241696) (lf 13289119814) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8389533805) (lf 8707745999584586399782) (lf 8389533805) (lf 8389533805)) (lf 3473761))) (node (node (node (lf 756683911430455428) (lf 94562496806956) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538124898341) (lf 8265096202707324796972) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438020455122562727954) (lf 1098953083654471688) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259515496) (lf 127555966140476) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10134659219) (lf 79172353589264) (lf 10134659219) (lf 10134659219)) (node (lf 7852154917) (lf 9298167936022699835476) (lf 7852154917) (lf 7852154917)) (node (lf 68725718605853) (lf 909808493555646484) (lf 68725718605853) (lf 68725718605853)) (lf 2105535)) (node (node (lf 51129237020685) (lf 94565516541976) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001394393259) (lf 11140849702) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443547845) (lf 97862709297188) (lf 16443547845) (lf 16443547845)) (lf 3424565)) (node (node (lf 3020234789) (lf 8265096193911231774748) (lf 3020234789) (lf 3020234789)) (node (lf 12027736550504854511682) (lf 778332) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584210991) (lf 9002920928561263624234) (lf 7584210991) (lf 7584210991)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p28735 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x67a7b4c5230ce2103c26c4e7b9a6e39ec2508e728923043c2484f67884a11742094f6587da17542ae438f87b20e3a7b1c105092501fe009801b00fd3d8637e85c50dc93d7e290852309193d762cc85950e213d6e1608aa09eb30fbc08284909eaf1acc1c74f5587de12427a9c7f10e871f5c3a14f5183f2164410b439187b20e427a7c3d90d660e427a6c16b034933b62ea809b04e1338638a86370d91335e2b285a499ab1094231841299a3334466b8cd5088233b266bccd119c210fc66b4f4b8aca0fd2670c44519a3338466f844b19a13d2638086f90d413d1e38b86c89d3b111c2218e9c8f431f5c3d04f458af61b743274abd8b362af27a1c12303113d062ba85911e493cfe38d83de8a5f145c391852e8dd302d405786e900ba009a79ec0070ecd3cee79287290e213ce634786970e213cde04482608efb203c3be4f3585760b4449445719e6a15c42b68ea29e6b36942b48da69e67157431f85ea9e63043c24a432187aa0c82797c55f0f3d3cb60138eef05c20cea795c091086d3ca629185f5004e059c0e8477b903a1dea0c3c5170a5e061c793c7db0eab20543aa4f258d5e1ab42ae40c38b9a181a05fc0bf001a030a10cc1f904313c8e0488438957b07e455e4f1b8aee1a542dc4f19812210ea243c6b5090e13b278ac5751e1b17242f74ef58f2e1f863f187e09023011477d80268a67147c29947f78a420f6435e87108f4b191c37147418c5e043c17441a98c3e15743338652834f069c0dd81a88e73162402984048e6f0894399ce410d8701b42bcc7690abf20443a04291808a04a202ac0551cb215e472285770aea396c2278cc71b12397418a831105fe34ac71e8e0b02061dc202ac05518b2362411e87330522393c2af87370afa396c2de82891c821dac39c87f70d8618342f246c38e6e15f472d8f191cba1b0c72b4771808a0674094473780aa316472287330522393c21f8e568d47167c212469f8d461bec34f4733805e3622148c7370a8e150c14883e31c9a117421c42918e6e015462c8f191cba157c2a385430ee239142be8d891cb608f421c87a5198e011c3998e4104ea0a4418a80c11c7a067469547a5847a0a4c72087338ece1ccc3d28f148ee33c6472e873700aa31643b8879d0e661e942a385431e2a10e23b8c55f1e1a0fd239bc7710e6d3b7611e8e408ee30244663857d1cb6114472b40578f661e7202ac05500ae396c2be87379c8a395c226843f1e35080611b82771c81015e2ec8f190b3e10842c040559e32397402a80571b11016e11b8d8880af15242a3831505fe34ac70580410206009a02ac057040238f42a4854317622ed46c48035198e016c6f9829500aa09c202dc0571b1201646e682270e6e396c0f9805b1c9a161402682a71dea3b7239bc57d1b1200f472242019e3239741888d8880af1cdc1008d8880ab015c02a800b0ee23c861be81d08fdb200c3fb4771833603b405c420180b237340f980171e3239742af85490a8a089c100831105fe38f470582eb06ee09dc6f947379b12013402d8e4d0ece1ccc3b880591b9a07cc2c2822704121cdc1538df28e6f016c72685850ece1ccc02687a507c615242a1826f0e6e396c2be82991c8a331c201845508863bfc727473780b23734113855f0ed21cdc3f6805b1c9a161478fc60d0b453c662bd8f191cb53c7611b8e409e37393c0488cc69e3315fc7228f178896395a78ac45508ba39342c2805108053c4e6c48f1185fe3972787c67502920cea786c4a51cad3c2e33a814909ad3c260ed81b90a5a1d7c40e87d89e0f1a2c34887109e0b04f432f81590d0e3c0e3a887e3101504ce35884ec825b04cc007812c9dff0fb477f421b8b220924195806104353c0677d81289dff175404d84389dfb14ec2d14efb820203fc0e84edd84fa000a374c191032e02bc0e880ff1db91b9e37386f90dd13b760fc80bb004e06440cb8edc9ca307f472847c18bea07423d6c7d70f591ece39987a48ef31ffc3d9477787d21de2003c80f0eed000e00380030b7e098239dc73b0f813be62c284029def1cdc3f647a78e6e1e9a77ac77304111de62bf84b707f51dce3b988110ef13bce38e86829de3203c3b847498ffe1d222fac143028e009a2f8c5f50a8617c2777c1450282009a776c6b102da13b255ec0650435195e08182e880ef01c403b80268ca3195c2a2865094572af41aa834306a228aa55eceed157a0d1451b4eed86920d64514499193223bb41ad834913193bb64c88abd068e267a4c8c35506860d4c4c84cb585120a1c13b8cb49dd736ec1478ca09ca3040c31282e89c8f06f40e181a49c87390c72384431ca1390e223844d1c85394e0b4816d087539267248e53089e390a724c44908863922774c1bf038a0692731ce630622362a773c32506c939060f882009c2307e42a682df04390bd67088e4105ea366c1788e1a9dcb1bfc37c826507213846708830705de0c0c6c242f585ea0c2c6bb4ee3905a231441a82c1112920b6416889d057a20fa720ce411c23384417d83111ae938466c882f71c213b8615f82d5124d39066c38e0905fe3902416c2bf05aa20b276fc05d1dbb01840e84edb857e0b5449a4ed9808e0fea60bc045026100ce0198c17005600bc6414c178066309401a8c16806700b4019803918313b5e76b8ce9089a3b0a76bc44f0896339276ac1e707bd) (ReplayFast.packedGroup 6 0x3be624084d68ebf145c09e8ef90a61037e0af83d303ae40b40c280df01c61d7c3a78150a05b1d5c3a9874f0e7a03840a85023a04605c4172502b8af6193a105c04f041540a679e8e40a0471d0481182e6a04f04640ea81889f9f076c7e750258d4e1b2a3c2c7510f093ede7db818ea04718b427647b98f721f7a810c167024a068280fc2d906e5407608182e4a037052426c50198a5a3c243644fad8e323eb280bc3ef07da13aa80ac6630641404e00b81289e6b3cd40c2501182e20742807c75d031520660af86a91032062a806c4811e15402e03482030b3e095a804c0471f113f7e1ec8fdea00f3a0c69984ab1cd94016081812ea007150c2a98652a00309bc13585d51f693fe61328ff89fff1f343ee4ffd8eb61e5a7fdc7cb0fb214c27fcc2dd004d3fde3958f9a82d3059c0b480769feb02c4794437584b6057c1ba4ff382ce05a4013437587520dd27f8c33105d13fbe3e987b69fdb05ac7a74feb82ce04940d14fe98a623e540ad4fe78df61c043724fe58cda1c427f1c4291fc3180422c4fdf8d6e0e3c314c6290e213f7677b87689fb7174c1394fd98d760e427ebc6b10dc93f560af839b03153f4e3a487df0a553f4614c80be9f9f142c7e6c7190a590dd635483749f97172c1364fc98d963f1e40087929f3b14c47ca81589e5b1c8c7968f9c9f8b1dbc3d146ab8d5610a42724fc387be3ccc0ac4fc19dde0cf27dfc0cf08b53ef635e84f09f7702cc05680269e8317f47a04fb9808a02ea171c6b702de0b8c1c94fb78eae1d3c0aa4fb582ee13ba3b0c7550ec12066365875d8eba20627d9c1650d560dd27d8c25b05413ebe02c82189f5b3cb42964fab8b2208627d4c13d02b13e9e0b684ee9f4b1a9c2724fa38dba130a7d0c1770d7a13ba7cfc70709b13dfe3cb87e10a613d9e29184811dd93d2e77a852c9e83032422c4f3f83163c9c2964f378d6213ba79ac7550e993cce3a8879689c71a9c2714f2d8d963c2640087da9df31cf43ec4ed580121d8a74ec5750b71208e2ba8f6e9043102426c481f821e18bc175481d90021b3a374c0450dd1206e1f68f66902b0f6c79648138af63cca407c5171e11061e0ed81868e6f00bc39b480985863dfa401c4491d391ffe0188f4a8fc70b4c79a47d783f23d023eac3d11e7d1e962e18f368f370f8c77c442f8e521e92100c5670401097e0fa825e84c707d4131426183ea09821f2c3e5085d0ffe1f183fe880b0f8c202432387aa0c8a105c1f3041508260f98208840f07cc103431f87aa0c7a1b8c3d306e10ab61eb82ac85b707dc16d447d87a23b521efc3d107bd0f9e1f3847c88030f8c200440387c6100a203c3e3080d11e61f3847888f70f9c23d44e58a32139222cc51d08b106e63cd81b88f331e6c3cc47878f361e1a3adc7e30eb51eee3f187ba8f1f1f8c3ea47518fc61d423b7c78f0edd1d163c7874480131f5c00447478fae1d1a3e1c7d70f851ff63ff87fc8f731ffc3dc47c990121f223bfc8090efd1f3640487cc9003205440947d3902a1f4a3e3c8150f8d1d9640e87648e7b207439e47d1903a1f423e5c81d0f951ed640e87b48f1320743c44781903a1e023fdc7fb10011ec640187b08f1b200c3c6453f901e14fa398c80f0e611ef640787bc8def208c37b47e990421bda3f3c81f0ded1d9640d86f68a7f1f9c29f47638fd214fa0dcc76503711d7e3b181b88e7b1d7c0dc40098e7a002239ac73500111cc6398800886e70f4c1b9437587a60dd2271c51909c5132e28d84ca899b146c266445b8a3a116a23fc3e708fd14b628b852c8a53145c294452b8a2e14aa7c4c3e91f113e1e2908f869f03079c7c04f7787b23dda099c52102653d863818f609db30fa476c4f6583f63d927abc3d91ead3d8e1f78f629f3b07942974f2b87da3caa798c62f1e613c661f68f189f3707ac2994f2387da3c8a39cc3e30e71121e290848688d31494234426b83f609aa137c1fb04dd09b60fd826c89d3148427443fb87d20fea21ec3ed087910de1f68436886b0fb421a465783fa195a19cc3db06710cf61ed833c867f0f6c19f448d87de12321c9c3d907250e361ec838c87170f641c5421783f2085a10ec1f9043909c60fd827085cb07f417242e983fa0ba224ac3ef0929123e1f7848e842b07e410a44db8a46136a26cc52309b1135e29184d6866f0f6c19b433b87b60cea176c1fd05d90b9e0fe82e685d707f4175427383f609ca209c3eb082510e61f6843888770fb421d449387de124a269c52309a5135629184d489e3148427844ed8a4213b2275c52109d513be29084ee9ca70fb47294f8387d63e0a7afc3ef1ebd33b60fd8cec9e17148c785474183fa1d02787c3db1e1d086e0fc821a8eef01243bb4f998aee193a7cbc1551f2b1f743a7c8090e9d3e4e08281308ec31d840dc4f9180760fd27c7c5770b723e362a6864e8f9f1f8c3e7478390121e0a7c5c05d03a13e262be83fa9f0f05d40994f8580b201942124f8380ca166c20943f587c20fd200dc54f003608627c0c5170e4e14b2772c1731dc93dfe16282c712993df67be84a3093e34f27becd5109563a4a248c3ef09213dee0ec839b02be06227bcc1db0fca06243aec79b0eb93dde359838c8a63145c2984f758fba201e40488069ee7145c0ed85050a593dc605a81a69edf16442dc4f6d8df61c0436f44918c5e12427b5c169015e)) (q (ReplayFast.packedGroup 6 0x3e62a9864e815342741ec8b8501522f0c5af8b9516920f8c0f882f705fa0bc45ee8bbb04fe2d345d4857b0dba18f45a783cd07962c6c25a819d04ea0a5c017805117962ce407c8b86815302a45b542018c46041425a8f54815342741ec83db007a080410b82f705fa0bc413f8c110af61e7c5de83cb04ea0a5c14d8e410eda1da43a387a11dee02a458880590c7a08745dc8bad0a9a335c33c8f4496232d5c58840a987b20f2c13a83cd02f62d5c5978b4701c6020c0544b57969e125c1fa4b4f87b619542a6821d0fdf002c00b812e8f3f1b745de463d848e41a213fc21f07b608dc5a74217970a42745d2879f1742085c10f823d20d22c6210bc27f007a085c720427f87b209d47e58b8304fe41bc5c942178af61db43b487a11dee0fd466b84970cf2194c3118b9909322e7a100c03d170a427431982ff06162e445cb8ba1042e087c100876d0ed21e8477b83f50c72335a100ce41040209d47e58b82842f0f6c8384215842e2e145a4821516ea0bfc5d0421596d62e1484e83db05fe00f45cb8ba316ae085410f863d0fdd2d265af879b85fe2e52262c7691dee335a10bc4c5042e1e6a58fc051029e01ba10bd09d07b20f6c3cf8b1f170a2d6c5d1803d042e152c5ab8215043e18f4720827505062d2231ec21f0c792d5e10b854b007a0f6400a805904e62c645c1823d0c7a0a0c7204217807a0f641ed8217043a087c00a863d1c8209d41418b56970b0f641ed8b4385ce0b942a68b33802e08723cfc3d907b61e7a58fc3d907b62f748438b948ff709cc14f479f972e421c5f3479b87b20f6c60a9087174113162628c028b07023c13944c5898a1e7c5e68c0b0b06087c834844b1655160e01e858305121e6a3f7c2891c81160e84e83db0b06161410e8059163d1316262823d0f3f2d7c3cf8b76898b1fbc2628b6a8f3f112c5b844c5979a00bc2c2805107c613143ff87a30f3e1d143b78ef700da390416685a2898b00bc02883d9092e1314605844f0c7a390417e82f704ea0a0c5a38b8521122cca31ec5850c7913162c283e303ee0f641ed87fb16762fc42218b432116023c13a82731c8216ec2a585530ece08743d9853f002e101430e84c51eaa2fe259dc3d9160b175404d82728ff7113c22087fb011e026c59d47fb87b209ac13a879b9c8218f63b48ef71e3d02965be80a50afe0f6c2a0821d07b2151400b82ed16d6304417f8b9a814b1bfc1ed8709083e029483686a114562ec2052cb7d08421fec0528b2488ab0f641ed9086814b029420f863d160a11545a88051043e0f6c6018c110b0a42942b187f32132169222ac41f160a014424b83d907b612c484f8b5118062ff45f980fb214a1ebc3e2879b08aa425c5f584df08fe184c30e82e717354296016821f07b61d14037814f06ca2ec2582c3d90dfe0f6c38486990c820b9c5828b50a1471cec3d54b0597360bf45b547fb96fa1fbe84e8bde8c7b029424b909d0eee12cc5ef81c10dfe14cc0e3870509da1c2434c821f07b6300c6088bfd17e6161430a90990ac616943f787fb0c7a141c27d8b04a1330d9484c50a181c60a1c39945798af239025abc26b17052d3e1b08bb8969309b45c140a5a13a0f641ed83fb0016003400780290092010c0238215043a087c2a5854d0b0616bc1398b3d0e12073426c8f5507b20f6c1768bdf07c602945ab8b11168a2d1c5a48b4f0ace01440f8828101f3020c07e90a11c8102965c583e301062c945b5805107b20f6c17681f1014a1ecc398840501f603e42628f551731029639f876700da029472082fd0ace2e82850c0090ed9427e38281c7096213b284ec3db2137166c032821ca1332ec4608867d1805425e1ed8435086e152c00a821ca12b172478c5093802a02ea848c45d1dfd0ffe2c283fea11f0f641ed810f0c5e0bb2846c5c90bd51fb63f685e4a1170f6483e4a6594ee0d2c5324fcb87b23f2a844c19d0791421e31282e6a10b007409750838b6e0d92840c62320ff15dc329507d811e09aa83dc58500a2101283cc6ff0e121a8266bc58519ad0f9e30e80fd07cd41de0209075896a41ce082812ea0e341ac1b1506f8dba0f2a836c3db06c141ae37f87090d3141a61ed906780b20852331c3af0fa904fe1ce813f0cc60b641a183210faa41963c087909f8b3f1472046298c5a18a2365c6a90d953f860678fe0a0c70eec563506182ee1af4276505f8e52191c34e50198e32406282ec0d101a6009a82dc72d1f3541660af86a906e5415e1e18f4ea0ab19cc19f4f098e3213d429643238cc604fc19144cb827a197c2654d8d8a26206262ecf090d9d20661d48818987330e412182351b1930e662e82371871414e3ee87df100e1ff434386f30c211e1e298904f0f0e1f92828c5f509b1204604781fb10213ae61a78eb8a09f0d3c09d8661064506060c08183191d3bae7758289050e33a2826c14909b525b627a896ca09707840ac50498cbe1a0a75cc13b20813a3e66888031d1e113c75c4109821a04240e85047827a4102504c5070a1213cc50449b78bc617844db50458902134a76bced71d29410e28385090a02280a820c71f1f3b07847ce503f80160054060503d83be0ebc38d903b86a60f7a81cc3d902d6074281bc16b07213fc67088ff0a02b04fc80a503583323bea819d01d05e940c62e5826e9fdb0f147f6502f82d63d5a816c6250ca5) (ReplayFast.packedGroup 6 0x1847f84e278b16389a58ac03516293e462b28f908d57033c7f1416582ca1aaa68dc1451a353b760178edc972f08c45cb4b77807a2dda82cc3a920b11ffe39585328f4b0f843ff41f583ea1e9223ec72708f93bb62908eeca16f42dc15882b710c142de43582af10f942960fe81fb21430f2c1e7816b072530e661c82330482310a80dc675203540462c5858d0e213fee33083208f7314b43dc845a9fab12047af4c5d8e46177c62e8fce9ebf05b42764e77838606f40d04e698b9a10f2713c5c50aea15726a5c70d0e0e148c0a384d900bf017c0e84d1b841a0cf25fbc23f18712e065c08d1d05ee34025c0c30f05f235f25aac1e901a6074258fcb1f05fe0bf46a54b1f9a360c547134b0d8c520baa47ac52501aa07423f8c1f907d6166c79247e783b2078c0ef88f48f8b1f1422584411ced1f1673784451cd11f0e2828d528ec71d8c0918119132d1d8e4b2812113dd1866301855c819303242fe845a8c171bf438186de8b831ca434c45a58a42404229ec1db031114560ed818a89bb07647ea44058e3e41220f8c71f03c23fec265400980122d04600844717de3d442288c0e80134354023857f07f600242b38b6e801343545c090a517de3d7c5fb800907c642dc202861b0b821d8c0f88b6e880b435425b8b55170230048528bef1ebe2fdc26f8421165200b402880090fe203ec24b8b0d0c6642dc28a84dd08fe1f143df82430e8a1e9c2d285a3163e101432f871d0d06182c85044dd9ebe2fdc30d86190a7212dc5aa8b0d0c6642dc28a84211652090c2d285a30e3a182c3f388070d060c245b74009a1aa3d7c5fb84b716aa03ec24b8c01214a2fbc5c087c309ba14f486c8c0f0e8642945f7804707c610845948051005a090c004806d0102022406e8b8f053202f286cd0a5088a2fba26ec0fb09b9435e3118494a1ab43545e88c0121ae03bc2268b40a1af147c2928472a1ab2e04351c3fd0d45434e3128b7ca1a3189432750cfa0921f2c40250cd8f5a1db2865c02d163d04c60818130a19315fc76c50c79de21cfa862c5530a8a17ca861c5cb05324306047826ea17f1d143d750bd864a0b9a85dc2e9072542e60aa8f339e660f7a85bc5870b0a2e0285ac01d02511cde0278736a1671dbc78e50b1820604a278ec0350ace0a1c78e50af958a0b0454850ad8b0e013c11882089dbb159c76e50ab8ace39025c0c5230a4a2e047c18be29f1301247c450a98c4a429e08182ea977315ec36e8bb8973f18945cf50a58a42149479550a1900e1f9a84fc1e10e3e14b484ccf750d0d425e09e81e10e32423e7cb852c9ebf12c47af4b478a822d1a838cadd16022aae15f8aaa819b189417540cb8196033439849ad867e0d924b3c96720e226a428589aca0e313dc27f89b2a0df0cec4c8504d878e1b92819cfc70d913d7e3118f5e9e630fbc7984f518a421494797c5c90869335e35e8177072130de14d80be984f141c3418f750a5930560fc825092db3dd4341496792ce25b44b44bf984863c7a5f9c3251c220ba25f8c05304112f9e5f382ff060230925f3cc27062a30da5e6d0a308f12f2e35884e89773172c14b85f2975b172c2f74ba58b9210e25d1c5d508752e861e382a4973f0ddc1754b999e160ba2201c58500a2100a5cbc58704152e4e2c285a496fb0c941744b798cea41323c6c78d0ed52dde01a802f18392dd600e80c096cf1c841ef8b658e1e1a0a5b1c3d920dd2d6600e80bc968b2dac07b8b9b05fa2d42598c29521152b2e07e861d08fd29f62bd8654901b0bdc5cd470f8f322032309c5d9053d137626f847e81ef2cec5be8b31211e2d9c5af83d907b60b9480e82e701ee00745a286130aa618941398b5916f21c3c26e83ca8e1f2d9c5af8b4509421c141ec870f0dfe13741e48eed16e2130436f909516ca137c5658aa504ba29f226ec29b16ee16fc26e83e1014a07cc3b185890b0e2d8c20d8b7489bb12843e1847f09ba110478c8b6496f32de45a2831316b92e16778820896fb2cec5be856f16bd2df659d83d907b6421c5bc4b5b801e007405d4b3b96762d4422a831518212d3600e82e496770f641ed901c966b154c1734b19862a2d3258ac2931c812c3e0368f530b4500de01b803100562ce201bcb1b006e2c3a159c2b305922a7a177c5850b4509fe16082d5130502a625b812e814b2df41ed80a501523d441258b4f04fe2cec5e682ef007a00c458a42ef87b6164410e801700162c645bc8e5116b62cd41778b5c966b04a40ce8b31089a2dc258cc3db0b22087400b804d00163d4410f824b0ae60c0c1788b8517262c64094819d21422cd25c1c19d01812cee5a78b6b06122d4213fcb4f07b63d4410f824b213a2cec5c1856f06162d8c58a8b450062053c255827f1e5e0fd25c1c30b16bd2cee5a78b83179902160418085170e2cec5e34b8387b6164410e8017002a01340058f51043e09241258b830ade2e5c5c880dd17320c2c0718b30973318cc1ec83db017606748194b9786162c525c8c03107ea3cbc0364b83892e04ba5abc2a5053a172c1394b4f87b63d441248bb096930d3c1ae8a60968f152c2f940a9814a02a45a385670aca2d7a5a3cbd50ae62dd2054c0a501522df2597c54b0bd519362bd864d1623154c2f5479f827a41243a3cf0302a918f616a82c1152d08562e48f22815302a410a427f80a201ba10bc57b0bd5))) (q (q (ReplayFast.packedGroup 6 0x30e28bed191154524868be8920a337002c10e51998772465e28386370e3e465a4b6c71f0c7214044b651978a521f743ed880710021a0c8cac6f119c1464e2288cd2a2cf13648b384d2a313024c1374fef82ca3fbc3555143a312450a8c8caa10c6a2a5a8c7c3b306ba1f528c6c35d22411b1e31b86c6a3171e0c190518984ee0a247005187875e3bd2626c237044231328c2c715207a0ebc31b881ca2170d54885496d92da14a28c1c2351b71460638a850703c2406680c86f1184d45d640f84be9adb090c11582351ad932d68ba8156851f32d41474f4b8e4e077c2838f4b207945fe38f86370a0e1a0c37886c4a2fb29cc15e8a588bc71d1c34140a7814e04642f18513031a1d74367490d823224321b8c71f0a610c7e3ee87d90f061e2418f82a706e13f4e7e980e6a2f73e5c295418782320d6c38f818714293f3e0a4833e8a7b04641dd8fcf0a161f743ed874f0eaa054c0d8853c921b0eec4865179823204845005177827a037a4e8c11913a1438e8718a14a17f078429887db0eaa046450a8fe90362038c0c24f799ef214b2623c05120f642fc0364a139426311a897c93d128204ec89751758e2a1d343a8880110161b1e36386f10d0545ce08c81548e731ce45f851718e92039a8b7c1bb09d90a2e142828b194145b628583b51de945ae0f09154a2d33fdc2f8491f8566247a66fc42919bd459e0a18492a2cb0ff480d41878362061a8b1c1c3067d458609d8ffa8e6b01b42af8734a2bf13bc27481711ea9457609d897b823225ea3c3c1e10f0d3cd6391853099fb1c8c2944b1f963e33f24bdc1d51e6a05524bcc97b12f20afc4bf515ba2b60ad41658982a2b726741588988a2b3014403651579df6052a88bc045222d455639190ff0a61454663b860d18f13cce80d84090c0d3c0e88085430a8243a2724c1df02320eb479981569997042c0e8481d903a1e4a0accf0302b131be7248ccb198611046624c21a2a231bc2218c20a2a70afc52c5151888231b28a7ca59057e29ca8a6c589080d452e0bb816f092545260178edd00a21b0a88aca5b057a29d25c2c14906791fe62a185410c0d1fd65c287668fdb0f14372476b8fda1daa001c7f50ff2001c3b780031c814406159910097e316245f85101923e445287dcd5505fa38b2807c10b22693f0e0ec83b50fa91f4e3e98792986738dc17e8d5e97cf05848079024835b0abc0d64a1397ce30cc17e8c5683db07b437e8532835b06b4509910083571a040c6c18d0356063a340c6370e2e1d5c3ad8807102e338436786f10d01285e01c8e40835b284c50b415b9f86116a0abc15b035a055a86cc1b1031132fe17f8cbe9f870ff426c4f27821e12ea486c50b1f9e3c9c0c746818c1a1a02162c2c5121a285c86c892280ef05bc03b4229848208a46b64d7b8e4235ea560cac106b60d244c74ac195820d1c4da4dab9f860b2c15a8daa9f8743ec1588355156d36ae8788d7386b6260a147c28f1ae535ee0ef8fc299fb36ac67e83011af5451e04880bca28b207c19f4db39b4a329c2218db2855f0abc16582b5058e287264cc17707250b261648db31b4a10fc6e042af855e28d41588a229887019410c4c35986a08b462147ad8f5a30fa159cc9905650b1664c82c4a28736ec13e8d709ae735cc13d8ca699330ad416682cb12510a3e147827d1931311e5f38c46a09f1c840ef904ea283077c89fc3df0e1e1a1a89ecad922322bf289dc99d1dea26ba89cc6390242356289bc63712da14c289ac37905d5202657282b115610b0e0f0866102761c7c89a42b3856625341588932855f0b0c1578a9e858b0b144048918a26b14c43ee91338e9e1e0c4039132a1c700b487151339ff605541808682a2631cfc036512f85b23fea18dc1210c720c6a896c6fd0e0e1a82895c7150c6e1a0a894cdb9045a35a2880d10114e9444638f81e10a611eb61158d688eeb0114888477382763e72104c77304111ce63ba87ad0e71449e2318606a24b02340ca80c0a24736ec3068db8a0cb01445c8504fa09e41941ef4c3b805a30ea890c1df1efd447e7648d55060238b288ec97b057e25e250acf970a61284e50a82bf05a2284a50aca150576294a88dc1b1030944660f38f7ea22f1c34385819d1e013e060e580f49deb3e0477a847c9eff1c9c7bf847ca22b29d449182bd14b5297653b82bf14b9444e33e8ecaa2230674094801d0171443e08c8fb783aa3eda48fd10f05820afc48f510f94a60b5448e510d8dfa1c1c34c510b86b625ea4e8c12113a1442622f8efea20f29e415f8a5ea20b198434342c9859236842228d9c859311042258dae858b0b241628a34921b441448f82d11219441616982d51429440e7ba8530a2030adc52d50ff8fbe1ff430850fda1f60d541a989b4a1f72bac1ad899ca1f32bb431b8aeaa1ef0ebc54450f5a1e22baa879d0f115d60ac455b50f185960ad45504a69a1e20ebc1cb8a68a1e3299c1d18a78930329dc1a98980a1df43bc6ce8449193943be2278441193d2cce59982e8a1db272c15f89cea1d706ec0e280f4a1d311b430350e7820e0ba2872c03121c7013c85690c700d94386077803f0179067e0f4819ea1bf117c79150dd827a3e7286ad0d51511436e0f480f4a1b30b3c53a50d5875e29d2374c1f90dd13fa60f08fe88ebf07843af4ff18b9a10ea40ac55910292fe62b08bf89fc7) (ReplayFast.packedGroup 6 0x21c37e8ab9153e077c8c787970fc243c488ecf9b101143c638a90d58a0e14b2847c15b156e1d740438a9f0762311c2388808988f0d7488e491f88ea12042658aac8f0f0d748e3475d8566021a2f0c11903aa1c5431b91b887e7207c19d42cd8d4e13fc0b0875c858f142479f415b923e07b40438dab010e0ad41658a9d15420b34163815b152e0fcc3c3415b923e021c15a82cb21aa27640f48aa1153a078444a8893055e423c78187030dfa46cc8bf86e50c161864319807d1e6a2a543ee87d9100e1ed4202815b15310fce04382b505962a8454e81e10e3a0b3416385f70bc23cd48aa87dd0f92201c8948a990a02078431c812122f63fa425784ad036a0fcc23a8c4716f21ee42048a948f0f1e1c54550d5810e0b2c15a8aa1153a1c741db8119237d423e04390f1123e11c484750998b9e09b2847c087056a0b2c54e8aa31b56466246ecb4911b9402e09e865f06b6469253dc20306ca095a3a3c65f027a1d1c3434a638c6a46e252dc1d52015248e3288eca8f0f07841b887dd100e1c8c3c3488d88fe1ef439f4889822646e239ac13b0cc244ca282c505236d047e1b8865f2131045e38c908e822b1b7432a4087810e04544918735035a467c8d783410c8e43542388a85223229d2043c11512fe2a0439a811514ea077c0d6821f14b617dc2388a850e4e045c531813b0696021c2368a7a822f248c0d6835f035a467c491408781ba223444485170a6228547ce87d9022e047c04351d783b20eb41ef51d583f2093a8e9c2351891461e2819186a22b15342a98606a1db077c39086630a1a0ebc3e0879319c31bc44008ce09247248c87650d982320eb486c4923822a44542388922a1b3075486c83dea3a3077c1d68eb907be06c43cb875b1e85471e08d81df076a14443ea90d98f2a1e5c3a7875b21b11d760c4875d19c146e609d86610bc543b608a897f022a2a1c08a8a8521da442c8dc8f030e061bf48d991218dca0e5489051b9822a29d24e6c3ad072e27328a7c3ad223b142477a50ed822a2a14885811521d9441e19d8339028a0862876ca7515122d961d78b64a01704643a34fbf8e061c1c16f8f75a3720cfa5b2c63723011f061ae903d0c6e2d9229ec1e106e23dd429e4735822a248c08a91148a7b1c7c80544838906135a23bc0e30a79045608a911c823b070c0994115923e11c423b8f030e061bf43e081150c8e471a08ac1ad08ee04541a0919e822b3c0c52b9107229e078439185310fca1e6481e887f10f6220443e8a530f82453c0f081ad0e4614c43ec8517043e11dc48f80dd1e0617dc03e85b7233e46bc1af91510c8243b409d8a15022a0474043861914d5021e1eb87b5019e3efc7f0873d00a2021c39a51cf8aaa181a3e0d1cf14aa04848a781e1035a1c8c29887dd0e9e11dc3e08154a39f0d040d6919f08ed47360968d328f8304ec876835f233d056e2fb870716921f0406281cb02b51f06386870b01ea02c40ca80ab0f81423e0f081210a06423a7cacf950a5946e60e18392a2ff1c0c37e86430dbd29962ef917e88ef247c23b854d0aa643a252ec40909a51e1608c82d902aa1e147fd447794ba11dc53291b921d9472e31985e2a3730b0c8dc51c18236178a876ca4f057e298252bc5c50bd911de37e84771f36453c0f08a5d0e3a14c43ee88071e061c0c37e910b21da470452b84050c66471e8d986dea383078438e85310fb21ed42fb91c1072a406c8c683fd0812294c7df8a6aa1db297438e8f030c9e441c31b90490d0a295c30691c71d9511de48f847114ba11dc876914ea39307e40fe8338a38f171479951b58b9e4302876d0ed03aa1c74383910b023246d4319879f14ae052479984d70b9a171425884b5238b355c6a684411a79470e7ba8684a3833d8479951b58e3a43b40ea910b2032441c08c8f03236a0e548dfc509236d3cce0a48f32a36b1c0c37e91b4a0330eec80c51bd903e3c2a8dbc1d50a5a1f743ed874f0eaa436686c8154a033142c31b90189e673da479944778e0646dc52e8a5514ae1c7488581210c7241243cf880b03be07543e790ed099611d423b8f5f14e1295e52b82bf14dd46ee2c585b8a36f46dc8dcd14f03da247a8dbc91f01ba06b410f8a5d14aa46dc78782d723711a0e39186350a061a0c34286f10c1a1b128dcc1e10e4614c43ee88070efe442c09086391fd2285434283190d8704e436151b7835a295452e8f030ca6048431c91b693970afc4e551b7923e0d0410f81e10e46037478185311fd228543ee8139100e1a1430686c323663722361c02f0d863b7252aca55057e29b28dac6e1236717142f751b1881230e230cc6050c3146be37e87070b6e1a62341c7150c6a1a0a8d6c3bb139d46ae6ab860d1aa946a63068e98992b048c0518c94a34f396c722844f198d3ae60ef8eb8a34b048431c85e2a1c7028c66350b9a3422de275cc119075a42e25a4c3ef07d6134a532cb4914c91e1e09d8eb90f0e438c88251a382920cfc78591a183fa0fbc317855ca33f1bf4383919d8b6e1a82805c7871d72402c8825191862636f27cbc3011af93dce0f0811b1f2e3dca02dc05b1cb144a609e81f12092128c50a47cb8f96201434349d1882610924bed191225125864e8897d024625828c8c237232133fe67d8cff0882341a8c8c2211bc91a2631186528d0b1a2437686849873120c2694bf797ee)) (q (ReplayFast.packedGroup 6 0x15e430d888c92971f3c47cc9551259186e1a0821f0c3609fa446c8f91295186e771858b0b8a181c2ba85d90b3e17dc38381e10e3e186c3b287cf0812136409a9155111a0af44fa88c11ee6445c56c488d9136278488b8f7315511f3e4ac82c1057a2b7a3b2c71f03c2047a30dc1e10b16171430382990aea167c38185f70e0e256c1eb84cb12aa102426c901b09a6070c8d083930c36253449e8909128219841cd913e8c3717648aa44cb8e3e078428b8f050cbe04f42658687101620143f087cf0ea21d9429684cd02aa138430d849d00a2044c07d888d23fd256e2ec9155126523e647c82d52465256654c82d51559252e4a5895892ab251c15f895491f32b9415e8ab08af315e447c8aeb057a2ada47ccedb1eb515e68bf895a88cf119c2a7827e80df15e4037427fa46209fc47d82bf11f148d64a691d7121148ce1608a9c92771a1c882865f127548c64ce88ff057a26228d8c3ad227d252e49882bf129545fe76d894ea22f1c1c8d8861888cf119c20d8fbfa0360d924eec1050971119e2da83410a9e029c771922d053e3efc23383cc936b207c85484ba88cf107c2a7922f014e0a7c1ca8ee303de16d42cf84730c32119c22f9117238a26d44ee917f22f20b543b149dd8232241c4ee89089f7f029c2da854f1dc648b41b282491f7e48bc30c8472a45f004400f80baa45b0d9437e870d0e161c0c808870703f6173c04791e90aba0b7c90181c323e5019e2068066a4570f347df8364a4532e0469950938016424a913cb5b05d5153e03e854ea26b0744912913491df0d9447742ad855a096c14e52258e1a1c2c0838ccaa09b1c0c37e904ca447099404e407782e601da910c72507bd487e19d8247067d487604b91e8a43700f401c8d3c91df1d74128489f91de231c15f889ea4333c2c1b2454f8a9e171423691990c0d485e2218e6ca42b04646995213857e2a9a908c119236d483e901832504a527de2218d40936b26d408c89f6a41b0afc55a520b8bbe3eb2904cd070602360a8f2cff923ca47a2903c62505d147b64f291ec93d327a456283a113e93ede7db81b12275480638f872115c9277615f81df227e197c4ee47cb85fe348a265c65f0f96132a8f0c5730e6d44fe390913e9613034c033454f814e153c58491e100ca1d7412c832b240148166808d5905fe3472901c703052a0e3c8f4520180ca07e42c983eb0e1a1c2c383846d0c0e3e0c2e784d7054203a407881091f7547861298b098836153a559c58517f11fe6015802d191d153e2a7846d0ff2445421283e90dfa11c4053870d0e061c2c129825903f23d741a0855d0b9e0a7c1508395013e02d407480f1222e0d94195832503a2057455991eb23c22b944fa8509161147ae89191ab05fa47aa8ffc06d005e47f60168d00a3e301448f7c02f0e65450639091408a9f1bf4386870b0e06404423686070b9e155c2a780a70e0e0a8405980ad01d203c48f88341132200648f751f1814e107c37e870d0e161c0c808846d0186181c2e782a101e203a42ab854f23e247ee7278e5b088239128fcc0610eb93786028804f1bc1281e28484f3140d47de0f381db03c22592700cde7054e380287dd0fb1b7147d674d82ff1c3d47c605680b30e1a1c2c383824923e20d928f9c249135947be77791ef067547c65078eef067e47be6658fbaa3db2bb41dd89f4a3d738b43068e2ea3d3173c1395197a32e27ca8f3c1e9016a03d28f2c01d05d5478e39191b6a3c32b940f0899c9f0306f47c04a0f81a6051403349b5a3c226d200cc019002a002c1068eef00cd27de50789f6a3c3267c15f898aa27707544bd8185027a1d5456f87930e42475a559d119156647848cb872102322842584cb092276061c4fa51e1935e266c15f8986902b346c40a5051969241424f5c397075a0ebc4f551df8b0e37828eec1df03b2079c4b451db933607544f951d9827a3ae288ec6252239473e0fd82a0a38f1c0c37e86e4a37f181c2e782a099ab33542c98424a35f0eb48eb8ffd031d46662c5859504a5283e4f182bf141d465e50582bf13bd28460ec83ad23ae3ff40c249e9875a0e5c4f4454f8a9e473a4f2ca11057e0eb41d789e494230eb41d78a108ebb1c34381870b0dfa1d72584cb0922322baa8c7c5cd087145ee572919715d92ace5848ae7057e2aca899c70d0e164266046808b03a13c86386870b21324624790508f8016003406d501582160de41724dab85b240523aecf5d043907b627a8a9a82b7064406040a7810e456c0538087211e0ac40ad875d1e0607b45758dab226645ec57281e10e061bf42368ad123661b7c1b886330fba1f6440387b5080a1aac56f8fd515c545ee043908f0562056c05381ed15d644cc57281e10e3e36ac78187030dfa2b6431c8121201646e456f8abb22f646cc37086530c463c2a8bdc15b014e07b4043908f05622bac56c86391b5644cc572871f03c204848dc8abb20162b7c1e29099158a09747858e032286188c7a251339fee029a0f6c087211e0ac40ad81ed15d636ac4fa8ae502320edc38f91be83db07b43ae40a7810e423c158815b0dfa2bb45758dab21f20ee40538f9b23022b92053caed07722bac38a90f9014e27d2894c3ef07d212e2890d03f043944768d084bea11f056c0438f030dfa2adc84789e1236644a488e8a9f06ba1c0c37e9120a253056c84789e1156e) (ReplayFast.packedGroup 6 0x9fc77181e101ce30543a4835b12aa02dc05783710a7a1f743ed8aeb100e200468d88151dde009c19e833b041e479416e895914ca0f1c7fc4a658a4e4534532917b1ee70e8c562495985aa0af47bf8397152525561ad81e10e3e027c4ad91b112aa3dcc23347498186039c60a854f1dc609fc39c80a70e0e1d2405b80af12022d941e389591a362054777833d0676083c8f28ff9853e3e2e2e28f338bd21572613cf7f072e3b844a049598186119a3a4c54f04fe1ce404f890112b1119e12c825100b21d72073c0a708ce030c39c854f04fe078461383710fba201c3ed88010fbe1d241b28ee306823ccc07383c70e3e1c0c37e8f8b0b8a1b8c31990491e093e2e82680a681cf02bc1a08527013e1c0c8a68a65153e45ec06383950746039c562806902d6483c81b4f33815e02dc1a0870305aa0af47bf889b072a0e5c549816b206e0e3c90780751ff1309e05384670682153c13f81e10e721c7c38186fd06ca2d941e383710fba201c8e385c50dc618cc8248f3311f12d960f0871f16ca25344a8863721e2177c2838c270fb61bc4687c8010d892d965b2894688cf0d0439c854f04fe1c7c04f84671a1e0d944ad91b11ee704640f0871f217e28541ca813d1ec23c1679987ce92b70b5415e895b13c12bae7b982d515d5343e2a7809f0e720d044ac827e95bf0afc91a89090f2e046475c83ad0eb6446a4acc1e10e3e0dc43f28799246a132c4838509030d119e1a0827f03c21c7c233895505aa0af44f090191571255638f91b120324532233c34104fe078438f8a5b08ce241c80c89508f9b1c3438591f91f16087239cc54f0af1030e2a7857901860f461ad827e823f1c7c08f40c38186153c2bc83d10b16029c39c8adf0f99247e16a82bd13c20eb408c8d268f9b029c2a783d10af2030c39c8ee30b6a087c38387cd2392346c48f80b7015e07ac40a8eef004e186419d80db2449247e13f81dd0af2167c053893912aa46c408c891f22da1f3a4aac1dd013e09d416a82bd0e4227841d691d70232284469387951a5e06c40af82950e9e343c67b81510b7e097c2b6802f20511f3637e8f9b04fe15e404f87030f9a46c408c8d2b12732d6c148491f8e061bf432f813d02aa1d4440586870d0a1c7431986df21f11f360ee82d5057a1c8454789e10cc204ec8eb8119142246943ca815d02c22aa43e68aaf123e13b239cc27f1dc616d42c5859f111a1d943e787390b8a181c49c85f703ba17648aa87650f9e1c7c4aa81dd12f62aec88b86610276469456c47398b3e09fc44687650f9e16d42c5870712b2346c0a48f0f0e72181c88a85cf053e3c140cd81ee9e0b1c34385913301b644d24acc95505863dca4aac2d5057a0b0c54740c38a9e240406144cba3ae105e15f89048187162c2658adf01850d36204901a8187132c1a6854f04fe0f442c5859f12aa23e480d84170812030c8fd49558af2380c32f813d12b225344aa892892b3197c8a087c1072a471c4a344cb87a20d342a7827f0af2087c2fb84cb111924e678787398c06102485c434d8a9e09fc2bc83d10b16029c1a6888d15be153c05383d10af209fc1a6888d0b3e1ce44a689391252198409d895592aa24f637e8f9a8e73153c05385790b3e24f409d86611c061f044a3904d12b23c121a6ce030b16167c10f91f3069a0a6439c51f3858624e21a6c1e10e061bf449e8661069a1f041ca86e5128d253e0878492920324044a7835b11f524061a9835512013dce7b98abaa36327d48bfc2c113b1453657682c115450d36330834d227d2ebe029914c8997167c5d784cb11f245b620d901a8e731714303835b0bee1c1c5d784cb11f237cc410840923f239346e682a70e71257649c893d92ba24f27b9c2c11515242e1d783ad1215380e390871d129937a641e82bf10652bae15e8a8e92bb0afc492418f857e241c4a2876312a2075428883bb0d02063a233c947057e45b448443d188ce1bf47cd83d10a9e029c2338579015e02dc1a0859f111a1c7c0f2895d023e1f3a4aec70712ba24ec4bdc8c10582224a4aec70705aa0af444d893a87a3153c1e8827e928f24dc15f895c87a3153c37e80a708ce15e405780b707a224a41eb882f10660d042cf821f0bee1c1c26589471277106c82843d18a9e119c1a0821f0dfa029c2bc80af016e167c20d83d1105f3e6c44643d183be1c841e885f70e0e132c1b887dd100e20bc80d88f8905f441449d882f20a1119e233858b12f62b7e2e2846b0c0d25ee2a7827f15be153c2bc8ee304920d0404f80a70e0e0d9457582c1057a27d408c85b5245a0a7c1ca8de907862b140af897b227604d4785881f23e537a687c922b0c9e380c1538de895d72b7c2a785791dc60d0404f80a70b6a48b414f8f73153e2bac4f04f73872a0d942a7857904920d04053870705aa27647b983c31522057c4bd8135027a47cc8de87ce9ee70b544ec81190e3a0e541b281dd06822a8c9158637059a193c3cf8d5915361f3c806812c9eb7177c5514adf8a9e2b7c13f4f059252241449281d90cc246c256fc54f0af2119c1a0809f15be25344848aeb8e42256a56fc09f0682296c2c582bf120e046420f846b16b6030c14891c494b724a449989050e4a256e08c8eb9036228424acc955129a24243908eb892ab0afc38e890714b61a1a30dc92912662414496872523b1119e233854f014e)))) (q (q (q (ReplayFast.packedGroup 6 0x380c161895d078e3b8c381816b206e0e3c0fd82df034e1b940898f8b1fd201a48cc42cd8dfa153c0c48579120220bc5b2827e8313030c2a7827f0312178c166812d2362046426542cd8312029c06185e10a9e3b8c166827f0bc646c408c897b090e15e41ad831b0dde186c22d8ac50906037c09e894a88b70f0c22d8ae3014613f4667461b8e061bf41ca861b0dc63d84571864b0c8613f430c80a315a210d466f431b8a9e09fc08c897b0af20d6c77180a715be120c1ca83c312960c6c562461b872a116c4f445e3890e153c13f857903120d6c39082bd13c2392407188ee890f153c13f85790312030c2f082cd05aa1c7416091b10232121c09684cb8146323a243c54f04fe04644bd857906b63b8c0538adf072a0f0c2418a9112960c6e28d9176859b153c13f818903ba15e42f080c306b60c6c7bf91ed0e2a18dc24391b102320b343cf8ae30f9e40340968651192a2b62243c71506b6077415e89e1023247643c382cd0f9e2aa48068aae863709fc2bc835b03ba0b5438e82c1229a46c431b83bb02321e7c16687cf153640340968651192a18f20c4c54f04fe15e42f08e030312240418d894d1212121c2f18952890f153c2bc827f1c0624044a691d911f220f4241431b8a9e029c2f08189120209fc0d5857904ea087c20b8119090e1d3439a815f0996186c4a2831b0eae143c7a1431b8c721d3c3bf880702aa055c361831a8c37153c2f0827f0356062448084170232121c265861b125220cc3a6873502be0f4c241894b0a3604f40aa874b0e7a033c23589428c37223428491e28997153c2f08189014e087c243841704fe24042bc8e0304ea132c15f879510561dfc403861b090624ac31c831b1d723924361c6c30d09120e0a4854f1dc6030c05387072036120c2c984631f1646fa3a6c41704fe046448081ab0af2029c1e1874d10663fe48e6474d814e0f0c08c85791c060afc4158ff91256178e28791d0890f105c13f8119120206ac2bc8e03014e1c1c1ca83ad074220cc49f8ff9128a18e480588f90292121c2f187b71042251a2f1c9450a1e1f1c25684751e15121e38186fd02ee1b94371838f0bd240b222dc703238e335c0bb85e91f6a121c30c8efe8313153c13f81ab0af2380c2f08739120218dc0c4894d121247b43c3811912a60b343cf8957201a23e20c4c6370356380c20b811907761f0422d8681031206c40aa85e319c21d3220bc417120d0dd63c483748e6b3b8449f45e18e6a0e542a780a70af209fc4ae85e10f0a0f0c0ee813b069e29ec8d8811902aa1d2c3c0916105b242ba3c2c5e10a9e09fc2bc895d0e6a0e540ee8cc114f645322f0c54f04fe25742bc8735072a029c2f083c3035604ec1a78a7b120e1e1449f45e192ba380c2f087388f83177c15f91850a2624122f0c661069e1f042f089068e6b030c2a7857904fe25741b2873515d609fc1a787030dfa1b8c319888921c646c2444c1dd069e247c390888895d7030c2a7857904fe25741b2873515d63dfc660c7150cc20d3c3e085e123612bae0ee813b0cc20d3c38186fd05aa1c748d8811915d645348e586e2974f06f42994aeb869e0eec0518cc08e6b153c4ae813b0af20d3c1ea87031c0606ac39a9235129a242449987950f220eb43c1904f174e458489782ab0e7a0b5c0ae838e8e6b153c2bc895d03560d3c70187030dfa1cd43ca84cb120e04642f091b90e7218cc3714a7b8cc20d3c89f859f02760d3c6bd904f00d229ea4aecaeb12b9344e1d083a313f1296e01f80ba92b70eec166470f823246ba331c2590656094a22dc513120d063e09e910e81cf18dc38a81e306aa198c3879048818f465489540c38186153c073893d1119030e2a7827f014e15e40c78a5b06b6077404f85f70e0e030c47791b1153e0464063895b072a0f0c562815f22ba44ec0c28aeb02921d4c3da901b10420ff422d8ad092b7029c2a78579031e296c13f809f11de46c408c80c3153e2d6c148835b238e0a644ad4d0da3323e2a4adcd2b1a2634cc1538b811dce3432477c35b0e42256a061c0a70a9e030c2bc818f16b60a44849922f04fe296c77182d523620464477902902321c741ad81dd0e0e2b7c31e900b0f9e05248d585c51ed220843034adf83ba1c0c37e86e50dc618cc321879f1f163edc3e74a5b814e153c061857916b60a4413f89011c06027c52d8adf129a241c08c901920530a6c8d55019814e153c0618579031e240404f8e0304fe296c56f8b5b052209fc4838119120234ac80c80bb007e094c7739228a0330464047808d20ae24fc1d08d329ff3380c77187030dfa1b9437186330c861e7c7c588f91f6f164c80d48ef818623ba704c63d08cf382456c41ab83be0754483418f8a9e15e40c78467013e09fc0d58f7f0c6e1c548f68b5b05220d6c0ee895b2362046428982cd1f6e2b8c80686511ab106ae1ad82d5229a46c408c851303553dfe8a682bd1571119e061836508cd382615e8aa8929338244a2418f8a9e15e404f89010e7218dc13f8e0314b62b7c4a68907031e075408c83bb059a1e7c4a488f9201a17844ae41ab877606aa56fc7e715bd38264a982bf1255349e2e285ea982b07941b84a6595460e8c54849559a4e382417e8d86928f24a44a186ab12911d260b583c1071d1ce64a389508a7b1c7c29890410fbe06d48b840e78e72030c2a780a70e0e) (ReplayFast.packedGroup 6 0x8f476e8fdd17250d263fa8e4083630d2416c86610d5206c4402912a83631e043c481b095df05b40f581a2957f20f40b58f4d034601148024a3b8cd2134a0aac12103c205523e4c6490c82157237ac1e9016a0692377cc1b18460bfc60c41af83b63cfa08dc51d0a2e2bbc4fd811b035e1a542db8a3b025a0d5c5a541b789021f2477c41af8a3a145c5778af90a362bcc31986f5035e06dc37791c106823bb455f902d1e1d05d60ba8e48999f00fc6674eed86962b3a76fc5530ca93ae635a8ce109dd3a7e3cc903c88631ad42ae843109dd3a460bb86bd071d188631086231ebd1c3e1a9870e99c30fb42bd8ce09d1f01241fd4e4982e2009a704c00d216913c624088c3208a13543808671038617d42ae843309e1380e7e483de9bd705dc7de46b58d6a1ae42ae4dcf8022008c0954d7b8b1a19b42ae4d79808e024405d4d6d87fe2c826b5c5c70b9213a2686cc1316da0c545a94ce18b9215721f2c5ef0b922fb2044c51d0a3202242e183e499bf152c2f74cd58e5a2bb2668c3ff17c1333e04880269983428c64d43ff8a3a146c1ff4c9b8a32146c07d847a992b04140134c838f6641ea628c05108011cce00b820d05c9030601780c1017609d406e8732989b3cd47ff84cc962315ec5888f44989718fc322861898870f6c33587109747026c5d14b59801e2d6261ccedf0439309e613831505fe346261ac67109b1309e67d83011af12ed631482e697630a5405f4b858c56189c38844db8cda1c4431584da96eb188430f871096cb1acc1c94b15976a2ec40e84b0f8cce19942ae4afb8bce3cca4a7c675129d2bb6334869895bf16ac56f4aeb8c8e170256fc5b11e4929ee39486de944b320c1808c9a944707a40d04a218c7e170250ec0a516d6089c60149e99e26382a48cc1a1013e2d12245c48b09e1243e4878a2312320af451a49499c122522488c5970e21243e48882d5057e243a488ca1d058224424f2c2210466373a4dcc4c321ae12ea4bdc3af0e3640cc81e496d8b8e17b24acc6470dcd255e8de8f0e929f052480d8f0b10da45124a3c6f90e021a62004c009180d25162ba854b0b8e3ce42dc48bf846a22fa4a1c0510c1a15841218585161d06ce0d98458927b26e44e382bf137524ae2be85ea923f1c8c38c8aec8bef2c0c58584ff1415178e2fb85e29213289415f8a3691f3041c7f1478d8b9e1e32385c5730e15123e2ec848e835707740d548ef8e3a4802461c66d187122fe2b68b1491131ac47d348738cea2e12436c59b188521962e690de907b0f14817442b88563352417ce9519ca110c758481d812e0e0c08581788b17162c30348038aea17ba3e7c0590d051f260e184ec8f8f13f42848afa89cf026427381788eff0adc1688aa884631dfc118823d044a37aa3e1ce59045a37322fbc5f7056e0b4455845e38bc628ca3e0c97312e20afc4b747b78e4643fc296478d8b2a181a3c3c593224d0a066668d95050237d23c2cf8717491dfe6258c41044e31f23bdc57d23651d360298ed4846336fc1188d6a8c7b0a9c31e473d9ada313461a4735943e28bc15f8a3c8e433df46de470b8ad615946e246c38ace15b42b98e9e8d07165410c463d8462439230bc6150c2e314231cc00f16e9186e15d89828bef2b9415d8a9c8bc7290c15f8a208bc317842f188c5057622522f1c2d1056e22722f0c87310ca0afc436454f98b236241128dcc89cb15b42b08db8899734040a78d88895f18bc4a744ad807230aa247c56b0ae1121e2e78606890747748fb91da88ef042424744678022007c060445b82361f0a215c3eb07d210920f6c3af03da475a20bc71f226d101638f910308090efe6958d8905fa382a1b8c31913ca0eec8d8431b8e1a1c2c2e78273243a024c0e841b19ff606c41b943199efe0b548a64317882e2422163c1e5058d0b5e67584491d6d0b366688e8f100611442268e90858f028c16342ad8ec634aa0f6c513103906d60fd829c83130eec4a840c383c211dc486406b8186153c05381890af209fc0da81ed055a0f1c0ee8ee3043e1c1c38f83710fba1f643e488070fa20d6c161895d059a0b5c4ac8317118622fc56c8639024225b42808685142a3fa4378865d095e12b40d88137027201ac2b284750b463bb43f58ae30e6210ac272431786b607744ac83710fb21f443ee87c90e3e0b0431e8a910c7204848058501142a1f3c256813508ea3bb426d8a9b0812059454a42d7878e1c7c0ee83710fba201c1ad82cd0d8205ec13a870306d605ac81b838f03f60b5c16f831708ce0d6c38f81211fd201a468682a4862f0d6c0ee83710fba201c3bf871f05aa18f431c81210d0a0c5c18c8fe9077e1e3476e42cd8e061bf438386e3034e391c31984b52092135c3e741ed831224f40f64159827a056482441ed8a9e062413f81b50af222340f68f7f21fa18dc1669181075e3dca166c54f014e062413f81b5111a15e406181ed1efe43f4161895d0c6e1c7c0ee8703078240dc2e781a702261e7c78241ed8e3e077438182d5058245341b887dd0fb6201c400835b0c6e44ac34190490d0a1bc431e87cf0c1a1b147ea81ec836b06242a782cd036a0ab67fb888c836b153c37e80a70312030c2bc8901059a0c6c13f8e03058625740f083c70e0617dc3838371184e1f64494877b034e1b8c723811321520cfc50a8203036a0ab218dc6fd04fe)) (q (ReplayFast.packedGroup 6 0xea61d488b1117a225427986ab0f6a1f6467e88c4875311c4771425f918a0ea442d86c1112a3b8c12f88db016a0ad444043a992360ea441a88c4875322f40ed87190a2622541f683ef116214b43ec87db0f6a1d5440086ab1fc222e46f588ab101a11241d44835912a0b0423688349237231444a82c108e220d246dc3e907da0b323b0c91b10310f5609d83d50ec2409a452c3eb07de04ec09e88a516f2236a67acdc305fa38d2677ccef11d61c8c4784cef8e3a1c7c4744ccb8ab2151c1f483ef0c9e12e263fc3ed07de2f2a365ccef01c631fa1d4c3a90d9532be0e181bd0345329675e8e95093e3b1246ac4a11aa522ce0b69016910b143427c88e4906f20dc05a88d5110a0b2c4594837906e22cc16a88d4992f0c446be4c95819a207c0858132984f43bc6d942f985f20c4440c42f985f2342417d8cf485f30be41898d84984711745d24493970a124a5c3c35522312d1e232908e93fb1b545a349e582e6488a27bc1db09ee3de2484c90914911f8e27985090a0227f23e1c5d306fe09ca114c9e504521f0a116c22d170e110c61182210fc5308e6578237192d21c62218ca08f37309c3cd486390e2218c15f886a8c0307843004c1b8506292a514c353068e28a260cca2714960afc51c4c118b8a171c3884601819e18043dc482790d6209c15e8862965f150459748f78ae62f52207c40f0cea468a169c8f705a60b4447d4c0b8af6300e311865497fb0c2c1818e8292d745e4091896a859f0b3c4b94beb8cd62f9e39486a097bf17041b44bc39b2a0a1c66640f98a8603e24c7c2bd13c123fe4c7834717850b3e47f82cf133923de47b897105aa25ca5eec4850e17050c5a546c38d861c2c6d285611b452f6631f86450ab92f5601e8fc507e92f366dc867d1b792f1e8898ec697870d0c4ce4abb8cd219d41b3498f931e0d4c55d4bbd9aae12ac7654bbb8b2e19a4209474d8e9a09fa5cdc66b067d1dfe3bf8a9705762b625cac29720612e2e68282f91b0108b65c58d65045a368a5c5c237044237725c3cb87046e08846f14b879b6208b46b347e3845a329215cc7e3170e0ae415b894c970f24cc1678a9e97070354068843893cb08dc4f24b6b8c4633825a8c2a5011e0a7a120c241046636e25a5c66909ad2cf62fe916a95db1f245764b3b8cea3f3a3cdc79b1b4d2cc635d8392840f081c7c14b25979a41ea402c02b1009287604a8461086d25462288e2a92370bfc18883151a2d206640c82fd061e386a40ccd3705ee34921bac513103220342ec875306ea0a7a406c15f0752062a3fac4ff17cd17962a18ede88ab08f48a442838506246c16a8a3887e33b043068ec285070b4416989508007070437f80a508aa2ef43fa8c0b101a2dac2b68b25167a2cc45c5828317fa0fc42998c03143a0a9c30680031562141c2f243f187e2107c01b4b258fea2cec60547f596d60fc401b8455177a02941ec8b4b0dba0f2c14d8221167a00d43fa8053009e2f7c20c8b2496972e0c6084b3b88a22ff2406c3d90b7e16f45c58b0517d5115659d880d16a20be422a8b9a968b27ac68989e6967720345a88313182120365b583d907b6407440647f584ea02945a587f517150fc65c38c0b07e22cec5dd8b3d172a2d125ddc44d17f92cee5b58b3b17360bdc5de4ba98aea17aa5cac3d9053642225c3c44b17f92e0e1ec83db062a0bfc5a8901d173500260048b748a47148c7f24b638a8a17aa5afc57b0bdd2ce62bf83fa89a313442094b1b83d2068a115c0510456162403690c704152c660208c9495f30da419e43738de20dca55ec5410a9a19520d8c3a30361294633586a0949f152c2a982eb220d286e8ab81d08be7155c2a485f2943309848e7479b984e389417e8d428b4715d413e85ea86db391472a84a11a5509f62a585430b7109862ab85490bd5097e2aa85470bd5081e7858abc81ef406c4368872810b0f6c0a08ccb010719ac19d4037814a0db41308b1b0456013c13e80f7172a00dc5ec8083170e16fc57c808504ea2d7c2b6802f1c821d9c0038ef104be0b64103436d84fa03dc5ca808315f200dc5ec83d907b62f543068a9305b22a3a130c26101062be41ec85a3049a0db450d45a396be09f407b8b9505e22ea21b6c08304fa03dc5ca8af907b60b6450c427d8106021401b809f05410986052822116bd020e0418b3907b22c145e3803708922f62041c09f166203dc5dd808316bd021601b8bd907b20214676908b178e112459c4085806e2f645c38af904fa02145dd83db149e0f64528826105b22e52130c70507b21bfc22a86df079502161ec8a5114a61c1437f8395073a0db452f8b9508aa1b8201bc3d9006e02147e58b8715f209e4529839714a1096e2c385a2810b2d7c01b83d9010a2e1c2e58273003a020c1ec83db05c902165af839504b60a7404f80f701070bdc5ca4037814a2eec5a58b8715f2021458d804f04561e6c13a829b167200dc0418b5e810b2eec5a580a50f3609d414d8b3916be021401a826100a610745e1479b97762d7c5b18bdd16320f641ed901d0f352d2e14b8fca84c32e1c0528af90442098257cc0a5054e2e1a47ec1df03c623f23a6c34712b907ce0f9874c900b038c4a147f5854e020a29dc045170514de2be908c8693011c05d4083810609861a485370a6a08261048260869339041a487670a76001c13046618ace) (ReplayFast.packedGroup 6 0x21f41ba882b11520fa41c58825103222dc0ae88a30a3213ec42c814d004607e400888450252075408c83d50556342a415c1fd03f2209c451882b06be0082415c8c9029a156c2a481f903f6231c32786371baa0a9c6fc482785b21b3e0a681fd03f207ec6f782a71b950dd643e81b511920dd441980b5077621621bac8c906ea0e8c454437581ba06d440c922e840b08144358613029908160a682b7040a21d44308869104e06d404f871b016a213c0ec837486e707ec1b94205840a21d40a682b7119108160fe81fb071605ac10286cf075e2162367c3bb0409184e15d88c0840b05344158613040a1b3c430482b904a053445182b710cd1b3e0fe81fb071605ac1f4886b10de213c38d81d90d9d184e0fc85490aae184c2f58dd28c2707ec30990b7029920960fe81f903f60e341c5870122c5203e05c8280845f08bc6b442f39a0e0bcc6c147c596ca0f223d6c83310620e6c41243b1892a12f21ccc39910a60e6c43c439987320ec442b43a790fa23241d388a88ea3222c4608399115905360a6887711360b2c449428183f60a02143c277050e32c2367c1fb053e0a742ec809f0fe9053636788550f5a05343928891078e1d44449839703fa1e3e7448d9705fe385a3a8c14d0d9e21543c7814d0d9e21541e3889b112613cc44b816d0dea1f12367c751029a1c9436788908e4b07f40fd83c31eed1b3e44983ad03b2226c392882f07be1e5c3ad8f7b0a122264449889b0e4a20bc0af8a11014611c4415414d8f5a224c450880f10aa0ed441687970f221d6c3c4814d112e0fa444883cd20b220d408983010d9d0536449816109fe0534421483591260ed40ec815f030a027c0da482f91260d4c421480f9126226c50c80b50f891eb644d87ad114218cc449855b03fa15240fc864f075e203c44c872d20b6215441687910f261e24400882f112e0fa4448853320b20b640de8b9b111d20be27f80e6901f224c45083af0c66203c42a881911221aa441687931002141c7a3482d912640f4421481983fa07ec1e08012901f224c45083af0f6f142c62e47ad91361edc42a881907861b74448815f11261eb43928843101e027c8e748198f6e21540fe81fb1eee22440af889b0f5a224c392829d013e210c407c89303b204640c287550f2640ea3dbc89b11261edc3e2c2d510551ede1e3878a8f5b224c0fe81fb072a3ddc1cb88908f1f3fdc44c478b816a06d21b9c261053d0c861b983208ea3046442146cf83fa20646cd43e982ee0fa2366c3c71ee11b260f581a08ccf19ac1b046178d9e1bac36645e1800e191c3808adf0b81157e0488fb88ab3199c2ce45558eee0b322a3c61718ae187463941f38b1207ca1f4c1fd03f61af41c942d3a45e06d215cc2b9121d0b3e1d783ad1405097e16982ce800f097c1f480068a7b1c0c37144df8e5a467224fc66b067911f67218cc888af1c0437143ef8f8a39e4738843f1d0d0fb60f08a1487d70ebc1aa847c87d30ac4165889c83671eec3c7842903663e921eecd0f0fb507268c5878a82a717f43db414d876a409c7fe903c81cf1a9c38d86c880ff09dc1438cb2804b072438840218cd60ce2009c16b0715001e0038559004a00841f4801307da05341f5849f01ce3a5475884411d8603bc870829b053239f418182f7061e395c7158d5300fe0bac174812f06be3fb466540e7800e03bc459809f000e01a41f483ef01ce141c279850111ca20e446981e50972191c22b884706b614f2073c8b301ce20ec41c8ff709f62102073c8b302a6221426f8f9b07ba097c37d872d22522d2446b88d901ce234226fc8ed09f6237a0a9c8b3000e01a41f483ed07de3fdc46f84f9106e12e425d86330c8e044c475807f1092087c45281dd02a60d6c3a8880b0d0a159c5ea8e8d09be3a4a294c1e51fa51376188830f1ab1127e1f483ed00350fae1f483ed0036001c010801301de02ea00dc82f00363a342238cd287bb15642a3905b0c9d0f4e72282f11c3d08867888e0a829b0fb46d683e90a52367a00dc43f089a3372003c007043e006c3d6822123a5001e12f814d07d60fa421285e105960b542db800707a617741ee8e8b18ca01448f78d9e87bb15642a383eb07da0fbc2208c6d1d5e3a940288b91092e127c3298eb687a705341f583e905960b5463c8eab1d320144018806d0abe1da46dd81f58ae63902003c14d07d60fa421285e105960afc16a85470aaa0fb42f784dd1d163a3463280511b3e00bc036873f000e3bc40fa8bf11bf6376414c829704920f4c1ee8e4489bb13741f68dad0a5310fc6db44dd829a0fac16582d5007a15cc7208bd50eda1d0c26e8c7522b23a9a26ec3ed07de10fc24c8eae88af141c27988f318fe238a1e9d217199905361f583e9084a17842db859f07da0fbc4788835105a20fc2368471119e33bc474814d11c213cc214852918da3a347578ea50fba014440383d30cfd05361f683ef1bd622bc0a688b310bd05361f583e9084a17842cf85b7105a20fc23888e919de11b446788f1106a0fb41f781db0a621f743ed88070eaa1a1c33f814d18da3a347578ea500a20f4e2b7849f172105360af850907a60fa41f584dd1d16319422b880f029a212a26ec44309ba097a41ac6590cbe2372416c25f01ba20b2250cf7d1d3635642508ebe901b1a6c1d4c7010dc1097e771846d04be232c1d48c7f1171))) (q (q (ReplayFast.packedGroup 6 0x3c43e648b983a22064448451f896a302a265c4cb187d017e28f805e9067147c41945f38a3e17ca45bc51f176922d628f8c108927147c24948b38a3e286a042c51f010911de28f847689b7147c26d48b18a3e2c32457c51f213122b628f8b849157147c5ba48a98a3e30e2453c51f1289229628f8c429147147c5aa48a18a3e4042314c51f0c51227628f90349137147c81c47cd8a3e1f32084c51f0211226628f8fde912f147c7ae46e98a3e1ba244ac51f1e711e2e28f878a9127147c78348918a3e3c02447c51f1df51c4628f871083a3147c0e8488b86822fda443c8150d39221628f81911e01016602c824b1f55220e3b48ef705dd13de0b084f68b7315142dc48818a9a194a43ec27f0242252243cc00b2025147e28f8c0090ef01048584875808204a2435c13d07d914960f0835b080914862a985450bdd147e28f852117dd147e21f8bd1083e14845f7843f17a2147c20a8be28a3f147c2108b288a3f21d42be8c070a4a147c23980dd16de115413a8bad10d521d62908bef088a303a290cf510a4121be2be85ee90d72e3c13b8b6e8a4314842928f2b181e11445a0486989e614ba3e5d209062a1f2a0f6c5df03d9219e38d851301460e62431c5071de92186436901a8cdb12cc7c441438cda050c26a485f8aee1a54868485d862a34521b9c16106e5216e59d836490b3197c1ad912a90af071c0e08918822b15ec08a48558aee1952244c489024a12ea02fc06300bd214e2d885ab0ab9212e283852e9093026c2ea826e908f05ac1e28b1a908b425421d85d10dc9210e6cd83011aed210606c80268fa70d4c77a411d8902047477c44e382c2138c3e98fc2907f12d4840466d89a6406c33682e8907715f4786447f81f611fa1c0c3810799056e046815a836713ec2fe81b290731c5c2ef9024906f14cc0de8ef8906b0f1c0d345a980920414259812e8b4f174c2ae45358b5214d42d348338b262442003c00717b120c60038afa905f001c576482d800e2c623e4c0070f9120ae0038eb89053001c6674431800e10c235ac0070d6913c600384f0904f001c6bd4175800e05d2412c0071fe920660038ff2902f001c56f4815800e2c3a409c0071f8120460038c4a80ef001c03b4169800e05a200cc007003118660038618901f001c71347d7800e41723e6c00710211f1e0038fba8dd3001c37447ad800e1f5a3c5c0071e751d7e00388128ea3001c79441a9800e06a2387c0071e491b3e0038eee8beb001c2fa4027800e009a2aec0070ab9185e1da8fc31f8e185a363c4fb0bfa177c38b86a70366205c36243218f2a1e443c187890641184e5128ca88be7001c78385d30f91165e224844f1bad156e09983cc804b071c01243a58a8a0e92140c28110c50be61ca82f88013029400444ff8d621b7a1bac08f06e90dbe2ad836e89a3429405c41f5807a07d2245c59709a111be0f388fc87af05c424543d58cca28821d9c727123d0e9e38a86c683db1c6c0f643a58a9a44720c3c1e1030d0e660ef870e872f173c7904375a40646d21b7c66f10290b4e1ad90ec85870d4c86c42b183aa2432155c50f0f8d0aa61cb8d12850f16543e6406781b2019a12ec35b058508162ad85490d2a193a05cc205035e02e43c583bc840b08140fd814d074a09746b781af01721e2c2a485570bde13fa0d7c14d050e0af40d742879bd20532102c28703fa07ec1028f7705520aac15a814c85570a1c0fe81fb040a3ddc3a842a990f20e5c43e4287850e1e2c05c4287850e0e5c14381fd03f608147bb814d057a20c2143c14d106606be16088c0817302e41d98858817302e41698471035d0a060a682b70c2502e605c81fd03f608147bb801f00220a0441487ad101d0a060d7828108de220c0fe81fb040a3ddc43c814d0a92155c2f781b5110e13f47f74281840a119c0fe81fb1eee0e9c4548399050102e605c82bd029906d63958fd68173037416981fd03f608147bb88a9003e004405c83a710f906be0d781fd03f608147bb81b510b20e8445441b5835e07f40fd82051eee06d41cb8856836b0eb40d7c1af036a228c0a682bf114d06d60fe81fb040a3ddc41382b0835f053415581af050e0e941b786ce835f0a1c0a682a903fa07e459d814d07ae0f540d788b511821c8c3af8844835f0dd41d98727036a027c0d743b3876605321eac14d07aa14241d943d58a1221621bac287077a09e413b8374877b05341ea887c850f053414382ab91760afc4734287874a0a1c0da809f05562164460815f03b6142429787db0eaa0e840c542ab813e0534155839b07670afc42e42ab8e4e053415f885d02be14240d74287850e07f40fd82051eee21f41cc8def1ade008c00882fd02520aaa1d2c1fd03f608147bb82b1915207f40fd82051eee053415f88ac850f07f40fd82051eee20640fd82b1074a35bc13a8467050d0ac60a682b110b10e9e1d28280840b053410283b304ba0e9c13a81fb0be60ef46fb43b38766081440cc14d056222a21dec1fb040a0e9c0a6825d051235ba1d9c3bd076513fe1448df6877b07f40fd838b02d6081413a846687670e9c1408204874f13fc102827503fa07ec1d983bd074e004c42c44ff840a053415888c886e713fc8134205840a0dcc0a683d5857e222a1bac14d03f207ec6b782a71ac50aae0a681f903f634441538d0a840b08140fe81fb1192) (ReplayFast.packedGroup 6 0xf7638c83dd0a59260688589809a2f03cc07581d08a47148c38849d793ae46b453c4d15800633f2689c81515d5343e40a85c099fb205440486d10e210dee1bd82e68133026421b4cf7815602c40134cef848608dc61f416b82da05aa421c3cf10860f2a0a3c1471049334e62c82351b11333e455907e98ff000c449416b838e00940b58c7e93af0ebc1d689d6989312ac2518e6a904f1c0441347c58f8a0f3a111c2390446312244bc0a5112d21864308b3a99970b7c1b04cc9817206940d38041103132ce0ba84ea9387365c630823d1d0902760e1809d0d9d13ce27985091385267e283899e996312442504ca9872205bc472838c99330f6c367802703a2042c19f43d7804e2e941eb4c5b803a2e9261ac13b022d2f8e62d8e5f047a362a333c6670d3126fe2848501137d28fe51f84fd1389267e28989c489b7136c61a855c86b30d5c1a88359133d2c6e1ec81d0882317d4367867687c7104401341f387c607ca4bac97106aa25d233bc58d0ced2bee1d583b7077227e24fec203014a08744fe8944917b049439fc7d721b51aee5da833a85672ed419f407f80fe0aca13bc277049d1a1e36783608d0b1aec35b88528adf228478d42af8d9e0d9a03fc07f055d132e0018710891f0484091896286fb15bc2b9848f1b910b2e1c986b717c50ad62bb88ab0c9d0a2e048846884f32c7c3cd9065142509de2c888a8841722d42f7407f841609d413b828b0aea2eb403f427785160ad410590c30aea09e413a85f123661b546038003112a0b2c13b42b5851609d413c820b21e6456c2ba859f0be217bc36d8471056a23bc00188b50cb244443ee880715f61a1a0adc04502b5082e775807d04150a2621f8eb484170a2c2db915b043e0a2c1448341049211c413a80dd0516167c13c8395056a000c8a1907d06fa446420d8c3921ea04d4477911120820fb43ee8de1005a01b4403873f220a1a143438ef10cba0c541058d688513093c10180a504ea450c07488bd09960a2458d4c938e0e1bf434e48278bae209a646c6b7072523fe3808c8c9013205434c42cb91fe456a15ac80905960ad454e482581562092136c5d304d932362eb8bb4935f26bc08c8a0a99131b3c1b246bd8d7a326263fc8b50d7d302e0018c0a96cb15ec07c85ec85170a2c5b24ad3915640aa0a5c0150295256e08c895a93433e1410e426d86fe09b2300caa3134218045694c478382073c07a496ba2f225ac4d24c438a8222a2608c2dd0fad17de50485f6956b28244ef851315691d4606d875082f330e44578178981f080c05286d50db644945dd4b65855e303c6238b65182209e413a825304b20a3c36a86db1885315e380837b067d2d9615982af188e43ac6078b6521b607a40e78c569777225c4544b559776170247fc8ff068e0d4c5aa4c5784f209d4129828f115217c436a86db112d2d9613a82af181e311c1598279079e0f241ec86b321d6315c5b24c5d91820b3262bc27904ea094c14786db0a42312e44b8b32988f303c15982af04a609646089143040602940fc827904ea1b5436d889718860874890800b002a034c0f4819515bd310e10180a5014f0cb41af80a70e21304660782750be2450a607cc11181e3baa608c27505660abc13c808f21164304135854b06fa094c6088663187303c407481d0982303c44544c0f855e09e413a85cb172a3f2c136801506fe2eb42f885411e061b6c12982590e220cb410e4c0b976a1c42180cd911aea0c0467b4b859b1e2e146974c078e522292526c6390521142e285909692ef272451c8977149a311c5234c038e82050a600c111004d19c62e386b70ab9148e29186710ab9237e90288df1f2e36f25f8c4ab19d52fbe0f088fa85c70b8c1c98be38d7615720a7c14f18f12f660908bd58c7635625e8c1091ea927de4fb8d4e97873224649844119192ef625584a91d292ed6339866f0ab92e6e0ba84ee971f17443884b8585fa383a5bccbbd1d312dd634686930e2109ee2e5855c829700740a5407f80fe328413d8d7084ef37cc13b8d88943322740cc819314312dbe36a86db0e212d5615a8a8a969302e403b83909683205434d4b298b3a1c3a58dcc79029e396a58cc09917492c3e77f82cc829f053c6ab4b0d9f06109257dc35b06a643d2576c14f1a652b7e10180a503a21b3c4544a258e521b82510c02d128522f607888bc943719ac2e048bd808a22f40ad88ca9433052c0e84a03902a1e2a146c6d711550a16234847284f3280c1468279050a36ea145c2b300fa0aba13cca0304f20a1414590c31ae1280e6ca82858516280c8618289050a3a02501c28514052856192909a94234454407430d861a366a501c2771be9251644b821c85170a2c5e1491f8206009a48dc57f0962300a48cc1e902d60682488c70f0dbd243e0ba84ec921b005c24a48fd813a009a35ac6b509d123ce184830d1b7923c67008bf091db418458248eb8bea1352443c7c9110d23a616882bb1545239e18a8e8291cb18a4174443d8ba210f2471c6b509dd0e261c4827291c3207c7d08f3091bf481446ec31511b70bf471848d985fa0c2470548d782e605bc013484383d2226a3b0c761108633e2469c82720a1141609083530e4e0eb428248d186ee207a467c45d1f05232e030805d03a12326087862f16f9231e0208890918b025c0e848c1887210dc2e884ec917b)) (q (ReplayFast.packedGroup 6 0x1e2c4558854846708cc61f422f845e30fa5fecbfd1b2a0c1c6de4cab9b1238f41888e5c994f13141754c9d85d21d043854bc3a0c21d0474849ef8d3e2f0a167c2cf13dd32467158d5305fa36da4d9cd3d1aa212646a9498da0c226321dac3b513652c5664882fd19792bae6dd8d5705fa38ba528c8b51751293e8fa8d9e93ff3a8c17f8e22855733cc65f8ca682eb0aac4ff409982ea026251dcf7513ef0c9c1bc81d08b2737542c98cfc93cb0c4417b8e248ec3179c64e42f985f21d824b7c8711b3123fe36b86d118151f3e10b872f11691f0605c819d1b9d1b360cd819503a1186e38388fe856f15047c64009801203bc15c40798f8201e44c482b7133913160838d7686cf082c2f84073911e04ba004c42108460d9c15c80f301d6002402080731c4d0db62a1827280e70db415c80f301d60a040048041083a01cc23684c50d3e44b47a484b51476186c2ac81ad0f9241e444788c71172009c664814b078219ac527461b801212d415c80f301d641a466188c71ebe369416644c5857201cc1b680f301d60a04004804120da0d8445c866b15d60d8419583410012044c034897d12dd0db615c80f301d60024020836906b20db4097810101fe2c521b6c49706d234ea004c42100110d9e23882b886af1cb4528423786d20d84396822d8cd61a6203cc2d10c35002621182b9045a01e420e83570cf208dc39a81ad0246048415d87c100b625f434982030f9e3ebc00486cd09890d5e2118357045a0d8434f435780f2107480d88df13ae1cd2116c07908460d5c1b3822d06b227dc02a868906d90d5e2118079083a406c1b4835913ee34ac6c488d909220db2116c42306d20d644fb8e5d1c8a12ac6954079857211c403c422986ae1f0203cc42300f208b424b906704521f041ab89f680f339a415c822d00f102160b68a2280f303cc07580850502107403c8073084611b434f912d004e32ac0108559019a06b43e489e50b92368a655ccc3035a0a8477f865598de309c1848654945337ac3e4422d857201e4039828101d603cc1b08e690cd6108c5758cab004e11b40d6822d053a33141ed8327074a28a2116c5e307660d841ed834100d23bfc04b8d17026a0cac1168f9d0f81331633582a1165e3ebc19f8e0b013932ae1ed8109097511f6721847d195610fc6624e6986d2108c24b8d3b86b227da5e1c35900a928a68078d16846f34f46478d451aaa08dc680435786ae28a24fbce591b12380c7224655978627dc224844f1a7517b62bd88b50da217b2262c5410ca908de78e82370989380e03f823711ed330e6618e029cab22d47014e498b9a10d2713c12f1c3f000c4474e1ba40e189458dc10b020e2c6c173498d9ebe0f321a8c8e313710d161ab8351068a263270cc59519f9385e59789cc8d371ca434d4c93992646ea707c6250ca9382e2e484c31c07191c10b4b8fa22a22aa2e6c5cd171d10f621e8e69114928de07c821682af055c0f08f9492eb179410b435986b225d41a9835b146d380660383609bf71b4c4a34df98c8e1a7a170c2e1004d37de3c58b6f017137d608288749be719143c54def9b460baa6f5c5d30b9e2dd26f4cda30199378e13e88029bbf0f6c33588b4939b1a4c4e64ddb8be21ca4105869889b73e7c26d4cc38a963eba655ce43198525de4cf89768b2f377c2cb8caa9baf375c6ed84471955378639486e29bbb10741424dd587aa20c264ec5e919f924f68c78439086e1ae45ba417d99ca05f46a942bb993a0aec168893c9b43026c15147358efe1cd26cecba31d222c1264ecc9d13e92c2e39787f68b7315342dc4ae589323afa4b7c5e307663fa4572896f057e25ca513ca2714712b96519897107663fa2513c2bf144d1c6e572871b161533f63948cfc99bf0a74658c5cb17510906453880280b7090402d4c9f892a12e264ec93d056e278215dc93d05762762105c57b0dae082a5b1c54119bd2bee2a98b6293af125c658487190e20c3c17b8d2090e3386417e8d3487030e044388da1088e32721c0cc9f1b3a11346d7416b82d60e024e6c68d116a1f221a7c715069d20e61d589cc8c5b2bec4eb448b89f620e21d2c55307490dee316837a80c7018c2454a6380f601d403e81af004d225e1018896823715dc08d434f869e298a6e9c71d20a52afe1e28abe881f103c80d48a78b8a229a043c07f010d2bfe57f850d1419372e8218aff13fd28be06d81d0943f3a5474d84a91a79244e5178913057a287a4adc1d512b536ce0af90269aff0c4417d8d7e9b630cec8e486ce9b5b460c63b46bb8d7607e419b47318e621e741fa4da78542368c1394da5886a10dc2a580150431368e1508377054927be56e83bb13dd366e18882f71c612ba65ab80d123cd0b5e16b8eca95c3120c4cd8ae913e62b844ad8ae68b4f169c3884813a392204a6c8c3c31b0b207c25d4adb86b62b6a6c1c35506a6269a6c0cd8911ee39126bdc3c304e535de08581d09aeb000c4554d7194123bd20b7c16f18712e061f78303059105ce00e817321752bfe287851315fd26ce0ec871a9353077c1d7871b8e36380a4b4cb811a66365417e8e1492cf32842248dac89c726cc4b489a912ce138a154c2a920c5353e6a78c609adf17d426b4d679d8236dc753845518e9359608487c69ac712ec08489b89a9f3a146cb86611ce9350e14e8d2f9dfe006a692c7c30541) (ReplayFast.packedGroup 6 0x102c4188465213a285456f828d0c7b065c46f42cf813a0a6c3f18a2f04a602e41b083db1476274431e84c3059d18f612982b9057601e406e81190c7928be04e87e3145d28ee57d8b2f1afe25d2517c203014a2bec14d80b9084a3e144e88a3b16b62df45174a3b8406029423680f101d21f1c7c181090e164862517cafb165e21b410e835f20560be24e8c291135324e407f81011871253e5c786528fc71f8c04e44f9840602942f385e909f11f8e2f385e9053602e421287e304a6164e1b4836107b6164a3f1c4250bce17a414d80b91f0a42743f8859b0f0e426c50a883111fe2ed431887e301e203a46b247e39272237a27cce191ba905d63f184f902e918f66888d311a6a30a431e8d0a8f9f382c88c87e315850e2e19683648657232c1958a2e859f0b3c154838b09411a96418870f0c61116e10e835f043105ae07c82b306c90276709829d013a05ac1e0845b0d4a1f3c3ebd0eb14451f3e3e78abd0572094c1af89a08f9f237c39ec81f0e3712844a446a59c260a7404e816b08b60f040cc81930d4a311c7c088a311ea17dc1b0894f165e2742352c6a5157a0ae412986010d6f080c05246a5a0d62cbc326c2b90c03094c1af88a888b71cbc1b4865106ca094c1ed832d064a22d446f836904a60d94106866307b606640c98ad503a2116c5c1801a88b7036c232842482d705ac04e812d08b617de12984f786be38aa22dc7350bc601e422d82ba82d705ac271c25306d105ae04e8e1306ca1934096832511bd027604e84f704a6080c0528e1304c205ac59789cd098505ae04e84f704a6384c1b28203014a0cb43e784c2813b13dc1298203014a0a74709809d06be05ac0cc81931c6905ae27b809d1c2621e41af8253165e087204ec29d09ee094c10180a51c2609841a083651dce198c196816b03320494093819303a21f5c04e416b853a0e542ec83cd0d7a05ac8758c8d07263d1435284b908ea041464f901b07fa11b424184e315c20ecc5048fad0c01138e2418d7109c617dc4d4920d0e3517de55a82bf0bed05ae1e6872f04c207bc45a84251ae61e1c35b816b03a22d1c04e44f79c76384c14e84f706d241b413083610cd61cf41e0894f05723e04042833f1e62385c25f473d9c260a7427b8e3b06d20d84335906d079a1cf47c08c571ae61a4c261473d9c760da483681ef084a1cf439fc46508e51cf614e866b14761be46e7894689ef41b414e8e1304c20d041b483610cd638ec39e82b91f020cfc081873f0cd63e04089839510f20f3462b842508da35cc5978713082640342f182bb09ee453c5184b47968e1092721c1250e7f049c39f4e3b90da109271acb2f115138ae84d8424993f2bec3e78c9e9c4702545d248b995aa04bc3678103067d12be40f90a9097102761ed8473084a1174232840d013a22e425781ee9c270a7436d86dd0bce17a47098e2304a607e440483649c470d8c14088089c270a7436e86db0daa179c2f48e131c46094c0fc8e2580d6302a711c6dd0daa1b6c1b48e13a21a22926b9cd7308490e1e1938329070e00940e84d7f939a40aa5a2c3d9055126b67238d7f0df626b24f5c46b16190aa65a289eb05512b367288741097512be0938125103212ba317c62f09712106566871081af035c4204d73916a1e1c38849e591ee27946b9453d8dfa14f251fc4f3147d279647b89e488af1bec22b47858f0a3cba62dc48d1eaa316c8af4b5d912e20c256ac00d21092b3644b860695872b5454b8ac31fde2b3247ec03711ee2d72257c40d08ca117447e42fb85f612bc73e4d93817217a438786e29ae7364c70982ff1ce52ca605c85e916510e1e0e88387194d3296367833e96531b8c3818b289387270c572cd9711ee39ba315cca50c5612946b9462b95ca3a6a0bac7e302e912be74184a51cd90e2e66b84af071a0e2c315914a89f313e42878a049c172b5c9098afc8817109420584729a0b34142574d7f834e3d348534d0599ae207a3c7cd7f0f1d139e08684e6995334141898dc68f171e2c1739115116d1e2e1c88ca9038a44543c548a7914e2ea26e7c68d1ca9369625f8d998e820be26bfcd7f1b860bdc71a4c979b320bee6d282fb192d369671882f71b7936667418e1505fe36526bbc7010e0e1c242914b1b96360ba26b9c49b1d2512ae48584431a9a12ac75b4cbf9066157230ec2f90e8212822e8c5d11e4509166b98aa0847308e41228dbe83e718740f948998e3e440c38f867e868b22641a28cbe8dc31c3c3704d3b80be07440498026918b024c4624cbf913232fa4d3c1031161265e4d38355132d33ce12b81ac999f000c6674bf180fe2602145c08b0515242e5f88c8e920f0c447254189921606244834ae7839602724d8cae71362266a573c35b06a62b9a669c6b307911aae5358a530d5629c24d8c35513613316092819100be009a0dac1b51371330e321864b0ab9204e05b80af102532ae0108228893f127c1144bfd84d202ea1a2c2670ab909a604882690bad08a61a282288ed71dac72046bf8902133c724437f86fe174c35f478b898a0ba22f9c8f71c75153e5fe8caa847f07ec2f9878a8467334c119823f19a5088e111854e945728ac5da833c888311047584cbf9fb21572526c8cb19ed224e42985cf0ba6224a229c42708a522ae0ce8a4c90ab0c0c699422f85e20c2c7184223844608ba3c5c6910d16))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168c38f8773081e257239ec07d00111ce62f385e90daa1b6c16f4631848e00222d1c57904fe2234823894a89571074019416f87b205ba246c7290a650f5e2bc863704550d8e00188b4863312e40e6849484570c6439c41898f0e069a04ac5e70bd22ed447f8b28806700cc23883d7012a15d45d48d270b8e08ac01983d7031206bc1b189ad07820a6c04a8ba90b8e15d48468fa715f607ac2d18249091a408425c82eb10b61252246c1af135a2ea42e38575211a3e9c57d8f9b08361bec8b3848d0fe10d8e04a83d71752171c2ba8d270456062404a83d71752171c2e580330aea42347d38afb01f20a7405b80af035e0d8c7cd81cd0df6106c25c905109290d8e2bc894906c644e413f43639ec618aa0c4c18908e200ca0c4c09507ae062434a80f9175106261eb809506c60f5c255829b1272062426189488313062480344ab8c6202541eb857515f6423439e84c3129212ac50f473d879a3e8420d812d039a12e47df84948e4b252413f91390af118c604a8cdf07af00cc23883d70571181e65b84471c39163e0e0853287af00cc23880950b6e00cc1b281af0e56179c2ba85af0e1e302c2358a108457000c44a40338066025418d8095006608ac1eb829b175202d42db872f06ca03e41ed88b506520f6c57043d7812a00cc5d483d70d2e16dc6ef836087af025401983410e5e0d941ed8a510cea0f5a23bc19719890f5e2cf86fc86c71a5c34785b706c20f6c528434589fa2c1a18dc36107b6229a170c695162108ae04a80330aea024e846801a80cf3ba48f3403381260a6c05c803300ce02541158695102e3782115c29b017202cc05688231d3a0abc2c7858d161203c40748c9906c5024e01980670bce02542ba8c471f0243ac049872507861acc82b8f5704561bec34b86d71d3a163c2368eff09b23cdc79884b90c561cd2115c8a121d20d12049c067188e00cc2f380950aea11b4049868f0b56181c6fb4093988e15d474e91bb0b1a2dbc5ab829d0136006a019c033012a0f0c3928249012500ce0338033078e02d457441cd93ba130a0a6c00317a100ce04a85af00660a6c05c88310aea1c3c1248067016602b410f85e708da03c4074841b0c0e234c0a68cc30986364c37f8890829b085413a814d1612070c0e684ef051a11dc0ba862b1d2a23dc6db414d853602e405980ad01ba09d43e383d702ea0534052803716e24784595414d851a042426284570c6100ce04a85af0492087c03385e704ea0d0462390eb08da00cc1ca82970dba1b5436d860705c2007c5d284ef0456125c0a681fd070223dc6eb82a71bfa0bfc6f8422b8046124c11542e18bce181c41888ad09da12e4115c62b0f9d00ce04a8067083611b47c08c470b5e16dc124821f01ba09d405c883116ae2844006801d051a115c26c836502520c7419f803313ae08aa16fcc0b06c908ae16f88f71bb23a2c1158c6485bf35a46d4822b187d019e2f38095035e0c6c1e380670d6640dc41e829905be0b84665885285c320f44118e9d0b7216340d38e4715f2195a16fc067063606bc04a8249078e024e2f385750b6e0b7a033c2b9012a15d42f3831b035e16bc41885b7049206bc2398093015e02dc1b28bb50d9e0cfc03382e08dfb22342bc894b0eca09fa049c473083616dc1e3829d16ae2c1404986fc86370ae404a85b7012a15d42f381af06360f0c12482df8b5e20c41b28bb505be458c7ab431b857202540d785e70aea16dc2d7870f06361b6c71289ea863706bc04a85af1062179c18d89390e7a330c1d282f88e7b27ac18d8939035e02542db85e70aea2ad439e82f8863702540f7829d0b6e11cc20d831b03962c1437e49eba106025218dc29d08e6106c5828b570636024c23448a98972207c64b41db83b614c2291d0eb11510bee77f829c813b3d5c5ab4095813a148c13082fb012a26b657d8a3b1e8a0f643a8d05b0799025604e84710129052647b91f4812b027404a8253046d025617d82970536148c130809d084a3e144f5909b142a11ac3a8809500962064364409583d6052410180a503260744195809500351d461e686bd1e5e006a17dc75105f6148c130825320da28ea3a8cac305f6094a1b8c1eb20b626b47cd418986e2062217dcad3013a11c429182fb053a080c0528261013a10944f58f8508d628545a381eb015e02dc3a84b47853a2b864e882f885f70bec56149e58e5a202217dc29904ea087c2129091142a0bec4f2838095a7080c052852304c228ea561c2370139164e68088f71a79148e291809d08e210940d785e70bd2164a3c3c12f02020692291c09d0bce17a412981f9084a1e1c2914ab580d623fa3f8c62b1291148e212872b13d642742914703806200ec61245238fe2148a205c8790439067e8758e43033d0276205809d053211b469746fd80d611a2205c40b0e0e1bf4381870d1ae5118e129835f2135102e15c809d04a6080c052840b052e109450a909b06be1cbc5698c96881711cc212840b08c618f404e81fb10620a5c84e828d142a325a517cafb165e15ec6708d2708d11f8e057840d816e009a167c3251685027604e82cf016a103431ec2530571103604e82cf081a2cbc05a80b7015e0a6c05c8203014a28ec2128f8508e6119440c8adf142a18f2206c09d059e02d414d80b90816375427180b7015e0a6c05c8425016a11cc206881908c6) (ReplayFast.packedGroup 6 0x2cbc13d829d211a06bc52d8b5b08d202347878350905f19ac41746b5946e1fc22c7d009053914de20f842104b10f661288423049d07063f881af006625d448d85370af612dc59785eb146e28ec35a868d0d26071c0e083d90b1e068c4cf46c58e2a1b12502c59b084927ae40c8c00933f0aa41a28bc08f9f267c3e789c8868b0d145048a0d09f6281217dcf2305f527766e5904315fd221e63a80e319c91f3e2848a468d4304943524239847231f411d8c40861b205435085ab110d0c1e3e7830d060e0c0c6e149d380d23ea24e6ca071415123616e848c9367395c663844d1c8926b62db869e931f190c36886d716b9241e1818906908b071c4224765a1261d921a2c509068924fe0b686f487570eac534491f83fa247a13dc1fb04f523fe3948d1491fb0a6c607417981e205e2413c707104d22160fc8ade908b06ec442482b812221122fdc57b105517e62fc85fb0a7d23ae586825691cf15d4469c5af0ab90f5e1e883d6914f0c1485882f48ce30c1432b82f4877319c481b43b7903206921cfc3b710720e7c4f343ab87560e7c1dc8ac690eb049c092802690b7068c0b3816d0929214e42983b7075a29ca429c9d3075627ca417cae7067520b627e89d28fe31fc488047878df63e6a1ebc3d71cb91ba6160893e8d4b080c05286e8861b365c1858e88860b1a943c38305061a33e2182c307060a3422414c6fb1aed20265fb8f6f044517ce2f98d868fe302542a747cf9cc638fa3c3c30906060c2c69b47738146276239cc6fb174d1c6e597821d04a1184638e86108d4b397471e83131a550f461e885788b8b1314172417382e613748c88d00868b144c1a245a39a02355461686611a89163e2c788b4846f0f6c19488b482e734cc4738d94812b025414b8173006617142d1872d0a66416c210841f125606ec0e083cd15f6251c11b8ddf1662312c129466d99ea35722d1c03302e6171429b857d0842107c6938b2f20d6168a04ac0330afa19b42f585cb012a0a7480484bd02e6025415c835f1b3119b60b985e70e521b8c6c9854d035e214c4a345c5806615f40b981af0bce20542e285c08c9b0d7c3ae82528b8b16dc15c45a3839e07140df864c862f0c5c2d1898f13e9168e16a917e899b1084255c41f04a505ce0b984a3883e00ca0b9c17306d11236772802686e3197c09e90cf099905ce1b88173006511a614e80bb16b63b941754371812a0b8e77388de85bf354c76284a31d79025615c8033083e0252126d0b105bd073e20a8284812b025414b829b006601242be83fb035e073c29b85eb165e2bec0b98203048e0294126835f05c6195c16f42e38326066430042df82520f340808b30849b0f5c75b8ec5088e33aa0e7c5e70db6344c03582de812b00cc2be80950bd601241fd85cb028605ce21082528287080c052829d127204943744095835e00cc024857d07f6179c689866d02260d041b28f0b028602548588ff7111a09fc2bc894b0e3e21aa04ac3db08ae06bc19f8095038606f40e5848d034a22420a1c3651dce083c22b86a4812b14f404a4105820a23aa04ac4570b3a1a92019c033012a0436126800881372dbc5974095812a00cc04d80090b8a085c886806a813700cc0a1809515f61cf4255809b05c60a5c08683c1039e00241af82e711bd04360048afb0e7a06bc1af83cd07b228ec4a3837102e61d04531810d07250b8e0198009012a12ac019873d028611a40e7809b06be0b8a0e7cafb165e06bc6708a7d139a416c0e7828488d300cc004809b0066050c04a8afb165e1cf40d78275043e0d7c2348a7d139a125c5a288fc88d31cf4171c2f90e820dc204dc4ab0066050c04a8afb165e1cf40d7800906be195c04d829705c6416c239846914fa27340e78a2e88d300cc39e84ab012a06bc597814300122bec1af865701360a5c171905b08e6066402080751032044c034834120d6168c09280d708d228640e885c9105e04d4389822b111a09fc0f081510e9e1f7486a45a386821ce2171c875079a040417183930af6251a04dc09515f6050c019800906be195c03a873d035e168c04d829d015e298c416812512ea1fc204dc03300120254255814315f60d7c32b85a30532026a2d1c21f0e7a09d449c812d10ea0a7424b81010b96085c4a3838f05521dca207c0d708e5050e255809515f600cc39e82750012087c0a1902b06ca406c1b8840f0922237a207c497081d0dc625f871a8287025457d902b022600cc00480750956025439e81af00d217640a1882d1bea02bc3c3809b80ea1cf404d8cc91dd207ac14241438066002439e8143127202bc53181cd0fe1026e14e83710136040c5314143806612ac04a8afb02861f3a1b8cd9d0539050e00482470e7a01a41a0814310ee429c1e083710b451f3e08980330e7a025403485d9192e1e1e1ca834107ae15e413f8cb504551dce73688f71b291ce6446894904fe08ac61a895c89b70f64172448d835e24e40578476881f0f5c74d88f71b790f5669f82fd1c410256019873d035e025439484ab0bce17a41ea8d13101213e46ea86d10ab21c3430c84731fee123409681bd09b6316c4a4887d13650256019800900d6025216fc5e70bd21b5416f4095881e12ac019873d035e1ce43958009048e02541b2440f8066179c2f480090e7a01a41a08247081d1d960d78b5b1051103e446857904fe)) (q (ReplayFast.packedGroup 6 0x169a1f6ce0921d609d42d4846d082a245432641818e220cb44a2417f82fe02e4401804501d203c44e8884503a202ac644417f900605f60ce89d0827320e408c82a6826f04dc0c0817c826f34cc666817f1cf902862418841054e20e42848119229e29d443d887f14ee1c8c2978187213e0fb46e980a10cb6197409c81370bba176c76a4803900605ca421c723150d210603f8a7322a62a12401c065108216dc2da84710836107c4ea884321d60d944eb88030db6288c5d682370f89275e1b2901b0682237c4eb8eeb072a130c126484393aa0194420841f009616dc7c0824906ca210c1e58c5711be134460849d580ca210420f846d006623f658782a0908301942db884106ca03a407888fd0d9a0c9c46f48fd86ca209641283c8908301942db824906ca03a4078841b141e237c0fe84c50f8d20964fb88de8faf237c40f84bc8ec3111474645418a82151459943978afa00ca136c26d072e1c42032c06502e5168e2f3857d0172343a2cdc0dd1acd0196032859b04a617c43b080650b3614842d190eb1446094c04d8015002e2e545be87c48b4701942cd80f10be2094c2d18761865a021c5b745a38136002c47e459b80ca0a6c12990eb1f0216641af846d144602122ccc1f9006615f414b809b002e228c1b2910d0ec217ac57d83cd16fa2cc204dc75d043a166404d4523864a2c6a171c52304a502160fc80330afa0a5c1b28ee7041e0cb416583cd0db61b542f3884080cb11c40b98395010a03c4074825303f211b417185a300ca166c2098825079e2d541298ee713a9168e171808501e2109402391251872198c1b289470cc6094c3008bbb0a96153439490c121ce4282171c46d010a03c4074825303f202cc05682e300ca166c2098ac30bea04245a5921885c7021412982e306be19e405a8275072a0d042d187d7024612f446488de8247277409147d787862d0c46f42e385c6094a399ca5f14f20afc5444085810a05ca35cc0511d5119361a28814810b094c46f8ee70c9a118c03f8679054e037435c85a3023220e486d8085143a0b5c18a89668c9b094c77387d71b460f3439990bd0e52193431449d580fe275488f860d0ae127364e68a071421273e5828ba307862c2a4e5c46d0f1913a628484e8907301fc4e589ce873f20e41cf8a82948b329c19f497999ca3b0c7608c75100a3a9a153c07f12f108261538053041128962c285891bc91f2e03f87ca93ab25fc5428a87231a29d2091c7631dea048a44acb3b20aa104a39bc0d11a49121e2d584871129165e20f8e8f1886094a2b4c597184e1cdc2b4499f91de29243918a448ad330844cf43898ada15a2091d1970246275204bc6b31449009604b80250ba60e224ead13d24262b5a13bc27704b1272e4e589d48f97295454045718f9638e46e482fd1ac10df61be8570958707e40328026847308e45f148818a82220255ac0b90e1e37824b7d1a91d2d0a2622582888293293c0a48b91187d21c64388b8b12dd2a0e53383a1139d29fe01982a094db178451245ed8e021be42f6455ba0c2156a534ccef1b5915a62b18dc50ad2371a2b1c5670ac615846e44a5198aa311417f8c80818303046dc4a47948e30f2416ced305fe38da35ccec718f236ec22a8eaa89d320b45414271a0c233b413886b909d1291e62782ff18d5290676482ff1c5928ee6df8ecf05fe38ca518c451088e3ad2517cda3166a369a50cc7c71f01284627e8b0291cb1f1c07a446f88de2392506c267053d24e60ce893894171fdc1948e90941306bc367832b067d14c638c8530933f319c6318449183925d68628a7c8c5741cc3154485803a12146b74965a036300a31ec0030c790d5e2bd83569257092458646f1812a4402362c6f10d8923960f28bee89b7136c4724915918213aa120d06d048120be04a82c48c7b22d465f43d7832604a21abc5210ca50936536911914fd02560d780430572025436e85e70bd21b6c31e824d0b6e2d02126c043012a18f415c853700860a6c04a863d07a226ca04ac24d057214dc2668203014a06bc51d8094849b24541eb82170af60ae402185b70066094412c807b00ea4234597829b052e06bc1ab821d105e09341e090a886af010c14b829b05720f5c2db8033165e24542bd908d04a20964693897500f606bc4d08357105e11cc6ee8f2701ad1f9e3f38964922b0ae41eb803313590f5e48a8a3707ad2456019892b01f20252473cc7b18a60bfc61f488799d632ec17f8ca088d311a44d04815910e359a38dc5170a36147457946fd882a359a35ac6951f1d18f636e809489f33fdc09643b9808a04ba17bc91514820b5451841439c7e362c17b8e0c80871fc40a185e70af606bc02183b9000e20542d58be688d3466c1fd43b9835e1fc40a182b90bce15ec55a87f10286010c15c86d70da2179c4c88351084606bc36886d706a2239c30f86230b3e093c5a7909b1082134c23586fc86a30964128807504f7225c10e40438fe2050c2bd81af006609ec34a864709f20fec021863c84f7050c3f885e70af606bc1b48ab506c90706531824e82870d4415c81c10fe21ad42db82510772083c2bd8afb12ea09ec0a143b98b6e096403a871a86a3070415c85370fe225d415c81c10fe215ec0d78afb165e28dc13d85b7053a0964128807b134219ac1a880af077236146d84351946e15ec2f58ddf15f6) (ReplayFast.packedGroup 6 0xf1c1428095016a1bd421090ea850b124c2bf8ba108b212c41e38545195e3f9c26b8647016a18cc7fb82848a8b1ddc249c3c70dcd01761e3853f00ba1b9a176c0b90e5216b42d986e080bb0f1c29f805d054907060358d7480bb0f1c05c84930b6e14fc05b80af1fce017417681c10a4b32941b24485a38644420e0c3c70a7e3f9c02e88130aee124c2db81c10aa6190c31084591e3226448fd41c1878e01742bb80b9092616bc05785b70aba12148018125038112161e382ed12d10f8e828848507c50bb61e380b90aee124c2d786250aba14fc8e380b50b6e3fdc14f8a0d1eca42a481680cd103e059c0d181bf05d90a162bc888d04fe14944a5405d8aee0f1c05c84930b5e14fc8e380af016e02d42db8ff7053e0174312855d1eca2834854828502ce043c0d181bf20060bb60e784ba850b009c10682ec80bb124c1e3853f053e09242d791c71fce02bc05b80b51fee36c484d821d1b3a0174142404380ce010a29fc3c70a7e019e05a873d00cd14fe1e3804287531bec1d4449384d602d415c447f812a0a92135c3c7054a0f1c021873d04d5116605b83fa885b15b43b544038d661fb21c0c54b0a86400c48842e386ca00641b4424d88e2010a116c2510011051e05c81471c8d082e383870d0a7a082c8e340cb81f600b42c287b30f7a17e429f840308fe10b4065845880fb136426a86fb0e0213bc2494037806e4402038c38108fa0bc4126406580ca02743338368806f15ec2ba82e3006e01961ed906b06c900de01b82e30af615d404e836906c219ac6ed403785c601942bd854501de03cc0758009006e231c038835f1636237a038c365104a174a032c5f100ca44040f4857d0af615140388857034224640e28ca711bd01c603291010a921774032910103d215ec2ba81a50db600dc1718071045a0da403e800080e30d941b085c10cd2027403880eb11650b8e8808575055f1cf42ed40378afa15ec2ba83db006e41ac4c8836505c50196880857b0aea15242f880ef016202ac2ed806502b614ec22b85c1055e1bfc38286e2855f03bc04e82af187101962ba910101de176c2be857b10ae01940d645dda1d605a60b48008870f0e1c58d45db84b206b22e9c1a7026e20e22d3c74120c2408a2d1c89b1489166610180a503f237ca2cbc6dd12e910a62148f4082ab04ec1a3815489bf19ac26f45898b922d7a2b4c07f1029134607488451871008e0088023025d10fe6558358877b01fc1de43cb85422d4413283cc84e309c476b42e3966e11345db42098b120822138c27123263a62147c1270342011c25d4271889a112c674426d890220dc299870122dd05fe3888329116d052601a8e4080df00bc03740a7944a477c75440a1853622aa04ec803000202740a480a10172029c13681e906be05fc5b182e284db00044018879013a052405080b9014e05fc5b1835f043a094a0bfc033072e0a742e585a30bd5029e07480f113a206444478a4d04a502864018001013a05241af817d0142029c5b181e905c505262d9868f0d2e107c45a80330bdd029e401809d000205f4050835f0be21b6c43c89fd04a50286000835f21d63e042cc8252813b00042db80a1014e09ac04e40a1800217dc04e8803014e02840008049128e29ec0a483fb200a04bc2a190a1231222720a4c94714f6134402488bc80db01b47a98b92814f02740f48803008a03a442280ab033a223c05c80271196094a050c09d016a43ac40181e9239e3e0432d800106be165c2fb409d9006000404e8471014202e40968a6d128e18b4053846d0972125c10f807f04a62b9449584810689029e05c88790b520124858890f068a1e3a050c001013a0f3c1e487290d661b7a04ec001100627442fb846d21d609d470485a90092105485888c10bb5021638f8842800305fc042841f000200cc78a801a80530c640964001900602140bf841f1f0243ac1b2800103d2228c86d88f501a2106c80d82cd086e10e42a9855710ea3d6448a40019006021420f837d0b3e087c1a080dd025a125c04e847100fe028401480012162052204ec803025a125c042817f083e0df4124821f01ba09d4150846d1dfe309c47b8568810b09c41b28085013a17c436a86db014e094a126c607089a10fc65c409d849a05fc401809d025a09ae0f490eb034909362d3858104a607e4401809d025a07a40c9817f1f020e542388ad5010a0d041b28ee7065a083c1368abf04d60a3c12688410a023b5a136c3cb0e5e09b416545a79006027409681e9032605fc7c088f50fde2b542d48049082a230448f8eeb0b4e166a04ec09d04e3094c7738c9684df174c137409d82fe3e04875880304a607e404e88a30c9a436a04ec17f010a200c04e827107db212416642719c1216a4024827121622e8c77585dc813b05fc042825321d60d9419287c4810b05fc40190eb07da00cc7c4804908da021437a8e0921620e5c875829d0b9602742f540859f0243ac401825303f2196c04243ed82fe0a940bf880307da04b456a87ef078e479c1e084710e5e094c150873723d206021f6c17f239e3e04875880307da196e45191e70c9b034443a43ed82fe0a84129847104ea200c70483ed07860d9477391e9065a273c16685dd882a176e40a85a79462221a1f6c4710e5e200c0bf82a104a6473c7c083ed0b0211b43c684b9125610944568f69099e))) (q (q (ReplayFast.packedGroup 6 0x121a439c0031451171600185c490af000c5044477800611da3c5c0030f1515be001856e87b7000c1ed48458006269a2dcc0030b711afe00186be9087000c653423f800608fa262c003098917b600185ec906f000c6f546cd80061b322e6c0030b9920ce0018e48904b000c5c74823800624f21b3c00306cd20560018d629027000c68b4179800605e215ac003056920360018c38851b000c14648098006232a02fc00300bd200e00188328fdb000c45b47e7800622c23e6c003115d169600185a48f5b000c451478f800622823b5c0031139042600181088e6f000c44841d180060742398c00303f6224a252c4a709491c4617883091a311c361858d588e13010409840db91d2289a039c0030fde036c0394629800618a2382c0030ade1b4c35a46ff812a0a7a025c3f9009510360f58f6b1fd610340d346fd8cd23be204ec7290c8e000c334869d0e7a027237ac00f05ba36c2371c0031142225c12b46e1800e3f4235bd09b1e163e0a252c4a51ab11aae02490b08d372b742ef8ad88d132f346c4466796a2296c152460185d21d0400b8601085510be21781ab0fcd19760018b748cb712c434443e187c20144398464d989239ea254c2df0952127475f4649943e2ef42538ec480db014403641db8fc2076a316c55d0e1e22d437246299352305a303ceb3088a3b02172c1c3037a072c26283271e9e0b92300c70b173102a602480a88bf307e44c7450380061f32137c26f2001128e28184a289b71c1c26d45f786be0022237c52708dd17761e3893e82d743440b543db8c020962195c3db0655172e5fe80be8b7f087c4044477808a11da011c0231171118e23182588b7307ec69d43b781720eda2b4c00313a108fe2bb823e8a9f191c53d453d854a001c14e44a383c23f32246c5b511a510be0ea81d703b223ea0c1ce3d1cae331c0c18838852f02741b04007800e172c2178299052e17ac5d483970e7a311c04d89ee852f10bc14b80070a7a1cf4003842f0532123414b8c47013a11b429b8d42891b10bc2f482990b9607ec0048c47091a33f42d58a02891b0da42178297000e153a217c03717590bee2468a39075a2722126c3970bd505d60fd9061160a32ca003c73d049a05d42bd85cb03f60bec36886d7175a0a6462388a11062001c2dc828d1396093a17dccb102e909360ba84a30b7d05d62bd8bad02ea016c12c8bb9053243ac2e586f5049a085c368846d05f613bc51f827501ba1bf400d4175853243ac5dc857b0b9607ec0198217050a1b4421783fb049a11b420a800d174a13bc0ba8568885f1b44217898f09c516fe2bd8bac8b7b382448f45b38c9216c434f453b862a3a82274c2a51af60a8211ec3251b3901be11e8051005e01bc72091ef0cc215240ee87670e3a1e7c6414491843e002222bc003013901f6013805f0bea352c03e43d788de2232186c69506c90c1e652833f01663e020e3c9650921056e39e841f092e01fc1198d80820304041eb4147813a0da200ac1ad0e7a00540008c470135029636d80648003005439e80010db60194000801505360aba04dc09d04b1000604d8457002a1cf42e080a504a61adc00040a588ae2f7a04dc09b002a0aba04dc0150e7a179c29f825900b611c423682fb0136071c4e8830481373cdc51f8306802b005429f809b053602e420f81cd098621e43e3409b802a128c04d841f1365026e00a853f0bce15d439e809b0db60f0c7c0841f1f46073425c8129103e004435d80a1861a264204dc0150bce15d439e80b90142364c18685af1f02026a050c457017200542f385750e7a1ca47c0841f0972026c2d791a120dd026e2ba88231455005600a86fb0df21bfc36d872b0a423c54236809b083e03a407884c302b613bc61c8319028e01fc41c84e90b79026e39e841b083e3e0487584d909de0c6200ac09b0e1200542db906d20bd005604d83db06ca378c00a85b2813700540d6873d0b6e000412740158a421eb43718203014a1cf4050809b083e00540698fa30a76436c43c40a18aea07e42c8855d0b921eb410180a5101e1c44371873d0cea107c7d18319014243ac27745bd89062104153883900fe14ac3ec87b50d561c9c16145b38e7a093a2d6c73d00c90e1e314838689b71bec19484da846b01fc11a91ee809b037413a87c7009a47ba2b6c6dd16c9152e2bd896d14ae2dd45b245498ace08f44418edc8a8b159c4418a168a53159c11e805100dd12be335869a892716fc2de8dfe891b0eec1d789ba818b14fc062828504d739140d4cf171cb5043e1e3853f0dcd031629f805d078e03144c88729101a0f1c0628991021e1abc394853f0dc9043e29f80c5132219141e3895900ba02e40d48be6818b14fc14283c701720314373864b1fce191c1ac8d1b021e083c38786e504d602dc05786a11b623c9c0134245848a0d541a9898a84d70f1c29f8fe7050a02e441a8e47024e0cec24684ae821f204c723833c818b01745f584d71fee26c41ac83db0a7e0a1402e83c70172124c0878f0b0a9209ac04f80b5015e240436785010a8a01a4531852902ce03140e88ebd032e23522a2c257084a233c220c4411d85043e29f83c70a8a0f1c8398969103e043c682849104ca21cc561901a8a930f1c29f8545816e0a92249c285078e124a26bc9971b062b6a249ce6d0606367a22ccb5114c5067e05c819e850b) (ReplayFast.packedGroup 6 0x1f4044c1ad0b6e176a02ac0b11672400c4408365132247ec78c8f231ca6188402a843080fb1a541b0865d050e094a02bc1e900ae02e477481a502d2436a02bc46d078e0ef402b8193078a0e5403f8ff70e7a436c06980d110820a9c43a81e10f9614043e9852b14ce294c53587d91fde1ed45388fe1084e3cda02bca23106a43ac1de816880a706743734037943e19242528d52803f0a242204005800a106c029801f180a046c5b6401f96da015c5d9801f006e0c24178830316a62e745df8045096a01f202bc05300ae30145b6808902372fd41888e028113007c01b808902362d4a044c26d0f4a1e7417e8ef1173a1d04464831d172e2dfa002c00517c1015e02b8b2680fb06740984057800a10745f04053800a2f8420a8bce800b00145fa821500ae014c221808900fa1ecc3ce82270aca0fd41368b52844f02246024215806e046c00f405780ae007c01f8005006e2fd483a8b5280af014c0448c0504da015a08dc04520e902261cd8c0d011200dc10a82270bda440401b851d0a32145c23684710e362bd44d184811f4e046a113c01f006e147428c8517012a02d43b084710e362bd44d18481023502261cd8005003e2fec2118b23044e1ea43d8821517d2022414c8b88842b007c01b828d04290e6e029844b17fd014e0298bce844b00bc1128e4080a700dc2bf8005003e3b642588bf4800b00dc23a800517fe1ddc5a98421093a014c5934005979e0014188c49917fd0016002879d0f660c42002c5190a360e6c23d8479000a14e41fa439b8f7e1e9c188c22707fe2c9c2118c04803f2ffc00f844d167d09b62538bfe80b309b437d80588527134c39c84d4851b1d842c4423b8af61b5c2f540598df206da01ac16d0d91007e5e7801f006e108420a841f006a125c258805916262c845918cc100f901665a98be100a7089c3d5858517e900d65a98b3f006a014c5b6830f177d014e5b6841500a61ebc1138be080a7107c602876f07ca3b7413a8c0d0b2e00da01ac41f082a10845968b1716420ffc85987ae803f2cfc01a841517a62cfc2288bdb003e111c5e4401f88ba00dc2bd8c23211a3cbc00f8f870da21b5c1008623099e18f201ac037006a1ddc5e24035806e0c4401a857700b21ebc3b7805317b60e6c5e4908d0da21b7436b80b90f1e2dac670878508be0a3202cc401044e2dec02c8b1c80a70c4402984231639014e18888bf16c100d6188803707362f2421c873d006a2f6c04a8588806b2f5c1ff87af0ede15845b080350526014c0a48b7b047618c45d54439862210921cdc44717a50c463bb803680fb0ffc1138b2c80af015c7c8403787362cfc686857d084201f424b8037164d01f618880f101d2387c2be80470f820fec314846d08e2150c05581910e3610e403e40378e760c442be80371826147428c851b181a18342598bf50c2a17d45928be0896712cc2368af08e7715f420f8c048beb10542be43118afa108420f83110f6610542fa8d6d165917d62be83110f66105420f822719a22f92188c57d0ece108420f8c13164e30145b683111dba2efc13a87748afb2f3c5ff803708963032221c03100762c4a200c51d0a362eba1cdc037181a0e6c20a841f08422f842008c0487370e6c5e74401900a2c9a1f2c2931db90e6e01b844f181900de1cd8b3f0bea0f942e4803687cb0f942218bce87cb15f42fa83e5083e10545f084210a3a146c39d83ff08020144596473b8afa1ea43d88089175a2e3201bc0370bdd17d61cd85f50e76172420a857d0842147428b809508da11c47c088cd0e3620a426c473b8bea0e6c2be84210a3a146428b809508da11c47c090eb119a2bd438d8f6911c517d60198bb30e7617d42268c1306162dca39dc03318262eac1858b608887110c5f645f587362cfa02bc05707fd0e6e39d80950a2e03bc1cd809b09e311c42f1439b8e76147428c85170ec20e6c2388af487370a6439d87610536107c2ba80b3015a02d466b84710172147428b871b15ee27ec5678ac9083617d426a82bf073613c47c9900700cd1cee88080f10be2145c3ff88408dc30004804429980fe0a64003851712420a648b486e08b0b1cec64d44078ac225f478f42278a3a146c62840538b0a147428d822700a6390486684068ec311b404a428985121d8474c444188823a52382c22901060d6235ac6b50db21c1244dc41f234d224e27584611229224604384ca90d3019c4a440c9a2ca032238ec0330549197e76c84248bbb18dc08c8d5880cf197c0338a970f9626140ef8aa906a648843cb87e1229e212c43489db0bba41c2033c395152e1f2c1d6806713b517762ee8aa48cbf11c455345a189961ac441941f18e2e363208fce270082011407a40cb874236ca016c1e1027a197c38e8f35189a3e743ee87d900a2201c3da813d0cbe078462681f10e3a412408f886b1f3a18542d0802d019644c2447c20f041a1c3c0c0462d9fce1674316485d849e06b2254c6e719a61b7a180c3010952236c6ac44a985fe217224dcd2d190e111c69442df89520b7c6ac849b1aa10a5e192837a8007000c14b42e580060b92316c0030c5901f6001807c8137000c04d41478006051a441c0031189152e001854a89a3000c26845a38006168a0bec00302f905fe001817e870f000c1c3487f800627da0c0c003030121ee001894e84ef000c13b44878006)) (q (ReplayFast.packedGroup 6 0x3bfc14f914681d700bc25640d586121c3203bc62501aa15dc322836506d2064c19381fd102603ac07980771085035606681070216189435982eb003a3f6c17390a903fa1abc06a829f02b20da4246819301da068a085c10b026e03540dd81bd10262034066853d02fe064c043865c83273b9c271417f8c4a07f434a856f20fe1e3c1b281571986173c265413781aa06ec0de880d020e033431287290ca614f42e984b704e1042e06a81bb037a203408380cd00a60e441518839215204da083c0d5037a06ec06686d70da2001c1c8819302fd0356066862503fa041c36b86d1000e03543c582e5065208dc31e84cb0216064a0d1c53d0ba5064e406853d010d042e192800703fa07140858843034643ac50787c70bdd041e31280cd020e386c42183270d6607441c1819303472d240044193819a189408388431c360c9c0e88383053e01fc29186b30c66014c262832703a243ac14888390682021c0d682a702720e1c60382531a661cac2cf8853075a05a62428a76820f041c0748270820f0334083908706ca1acc39486e4820f0c940838ed90e7a191c2558368820f014c35580cd0a7a041c41c415986be06b2083c0cd026d03560fe861901aa0e1a06fc01d05ba09ca066c0df0c8e189436c86d3020e421c1748acd0786005c13d8365083e0332083c053020e037c323864b0dba05640b481ad078606e464a81a308e20d642df8a3f1cad05a606f864706d1056608380df0c8e055c035805482af0ca4199824e820f037c32586dd03fa1cf402981a3159a06e44da837705ba055c5da86750c360b145318877020d055e36e873d01be068c0dc8192820f10cc4dc40df820e021c312808920fe041c02a80df0bb60ca41b240df80120154312808920fe055c19480de82af1b7439e815900a61c24312808903fa1b641c0810705d2169c03f801d130225841b281a48113055c08386d90dba1b4c3128645011205a4452865d210e0ddc0df873d06a20b120b4c107010d022631281690d2a002404441bf85d2005c3a090e7169607f421288030aba180440d85d682af041c31286d90da615fc0ab82e9001e2ce20abc6250ca6021c45241078c4a0f0c175800f167218941e182eb020e0074173900f0db21b7436981fd02ae22941c081ef09d1055e31283c305d6005c00e82e7103e3c2c64a86dd02ae15dc215873d02b206fa0abc62507860bac00e8c9505ce1b740fe865302ae0b3431282eb020e403c0f7c80d02b106fe7f882cc83730f0c8548d90834b10ec24d41a3837e11ac0df862503460b9c0dc805506661b64369817f114a107c0ac8053042609540f78359108611840d242138c4a068c17381b900aa0ccc36c86d302fe107c11641bf8c4a068c17382eb0372015436c86d3114a05fc20f801d02b2403c199881f0842230412b8359034906e631281a305d6003c59c862503460bac32382e7002e041c0dc806b06d106e6383833d00d61a0a0d2ce5b198e112472741a3878644020c9c08700a905b620f85da82d316dc83f415980a605641e180be82cf0d7c12741598c4a014c91341578db21b4c45288110879037e1998250800b001406f4131800a06e208fc0050ded046e00287e880ab1b6436984ca80a7014c02a410f84b2094c32e838a819b08b467940b198fe333a029c0c5050a00cc1e380b100a60a9414f810f1dce046c41e86a10199043e142803301620f1c14f811f021d046e1b2823d01a5014e1e382850066047c02e83410162014c7fb82b9111a09fc14f8253021e01a42bc88ef0236192c4a4887d0a02055a08dc053050a00cc02e83c71fee0f5c13f82b904a601a41a080b10c66047c14f810f0af223bc0ac894b054a02dc0d783650d9e3f9c098811b0ca607140df901b1fd616e2098c6250c7e149208fc0af1b420b3208dc285006601741e3805304fe3fdc1eb8fe7068202c431981af054a2d4414f825300d2043c1b285790ca61b3c2d188ef02b2065c4a58f671746034a087c729106e100c13940cda006160a058c10f00a9015e48f8db080ab4404029c05701d202ac07780b503d201540298647016206740c88e1f017233dc23b880905c62172058c05500a6190c32380cd00ae03a405580b103d2211c421811b06ca0da408f81d10d9a059c05c8fe719ee0834652411f80aa014c323811b06ca015c05580b1195e1b3c19786d90da615442ab90e90995046e02b805500a6190c32380b5035a03a405580b101de07a412c91d5083e106c0ad89910976406c36786cd10b5014e02b80b5035a015c066805300aa03bc04d841f0985033602a8057016a148406686e1098602ac05880ef033a134405c86cf000619c2066c05701d207a405a852100aa02ac05880ef0dba0d9c2c4864701723fac4448cf7023e033426884770822046a08fc41f082a046e17185da819b07a47f580b506ce033433a89b8819b03bc1b2899102b6176a02ac05701d203bc05a81e9023e0154804807d06ce0d5c346808880fb00dc3e5405580aa015c05580b101d21b9c36680b503d2047c1de86cf157e171446f405580ae02d41de81e9157e015c07480ab016203bc05a80550d9e074436681671032082c7f380cd194a36c456182130b320b8a02ac05701622ce40f480e9023e0154394807d02da065441580d3a38a0b2418783ee80fb015c07481e9016a047c07781a30da6) (ReplayFast.packedGroup 6 0x43ac22b812d03d2014c55e86510d2a0f6a112c1ad0082096401581ad00fe16dc4c0421b825a014c2f24217a21a180c30287c88407132c7a4823f0d39053e2ef814e83df115c01541cd932200aa0dcc363049906a60af901e834f3ee40928a62833f16dc2574183825a0ab207ac1470055013e3288bd48057013c62c873d2202013c62c84230842391401581a8809f013c13580150de1013e027841f1cb1013e2cf81831cb601a40cf80f5033e013c6e6859f00d238ea0cfc59f00d209620c1c59f00d2176c2cf802a809f161c03f804f1cb615845fc87f30ede08946c4404f9b12080c2cf806919e6013c2b3823501ba025207ace59035a09d462c8d891dba1da477b841515663932015c095005602a639e8258805700ac39e81ad016a396462c801508e2396c3068243138e290c2848e568057331c0158e45002a113c72d402b998e396439e8c590056037400a84151cb6250c72640618b220872009c19f0496086c0de81c300260cc413b401380c2067c0de824b0396004c10d80f50b6e02a444d856d16ca014c0c140a9812a226a030c21b13d1004e10d8013060203fc0d340138026086c07f83be8027086c0fc806100261f8c14883be8027067c10f80610436072c0de81b9077202a43b882910a06125c03f80130be6014c1d541b984360efa0d3c3010ee20bd20cfc0611f5506063038d5e807700f43814039807600e461d416d8302067c25d87ff037a3da40b6822d0c8e1cac02c846b034e406c35f801e834f26441b291a71e5647ea0cfc7ff037a3da40c0816d082a12c414941819fee0164235822d0ad2382421b85550ffe06f47b48471035e1cac11689111eda0fdc26c841b0b0105b623881af0e5608b40dc84c282b70a84880414b8e5213fa08ac0ab0d9e1b3206cc7cd0cc6052a068c6071d9901f61898d06802b00a400a841b055d005601485f101a21b7400a80290be201f4029812c80fb010c01485f101a21b7403e40d18052010c29080d10e7a06b421285b720fe1cf40d684250b6e2fc40ad40d1805217c400a80290be2014c0968304808700a43bd883b045a010c0688473039e06b43bd85f110de171c06c84cd03021b5c36d87f081a3010c014886f0b8e17c43bd8421083e024c22b810f06cd024e7008368808700a4210816c805301c405080950002098457d873d0ec2010c14d82371f0200a40f487ad0782288c86d90a701a2388c041887504ee08a47c4847c8053025439e8043046e01c40508001165e098457d800704ea0f340498575083e106c4078685211a238c165896518fe00a40cf4093808600041e680950e7a0a6c7c0823700e20284597826115f6001c3b08275045a1a7c7a48259022a17ec1c9834501262d2c2cd80f7882a104c43c84ba81273cc407b8740808701c4050809500022cbc1308afb000e1cf413a822d0086069c34f82590af6085c53e8ce1092e024c1a28d6b19ae238c28f82a9103e070c3828954812708e417d8092834f000404a8afb014201c41308007083e2ea440785c718fe069a038c0a1012a00040388a37000e0a7405a80b3114d069e13a829d016a15a40cfc4c304e5024e03c89c31c7e31843bb8aec80e3000457d8f45012a1cf414d8237045a000439780a104c22bec049819f0aea107c5d4880f211a171c27783450782288c4228070833f0a6c1ca8bf701360d6466384471c9e17245c191e712ed024e05080950e7a024c04d83591cad024e14d80010aea107c04940a1800200cc11680a10e5e28dc20f85ad0129028604a8001072e09342e38033082a107c84682610e7a09d411680a1053608dc7c084ef0b360d143d690db1446034443a8f88814300cc04a873d00020e5c693824d0b8e197422b8679082a107c8468b2f04c2000c050832508b6002c1fd819f10f20be20cfc0b5033d028604a80070e7a09d41168a0f0b1e069c1fc8b9b068a08c417d8d4e800317a42f380a10066107c00083fb002207bc47f81cd221907be05080950e7a051c00081cd8dba08ea000c0a1006610542f380950bd21cf400080770dba17e432380b906ca0acc50780a582822862000c0a10066107c04a873d0002029429e40a18bce025429f85e90e7a03743b0827504aa0a6c36a86db0dba3e041368287098612e40e6823d1c1204a40f78ba50022028423e4287883e105429b8df906b2362472c8e4d08aa3162136c2550dba17a404a873d046e14fc06e876104ea08b40968273083e10541fd8537001a2e9479b826c84e700dc39a877f135a135c6c04255850e09cc11dc0b90bce025411d80070ec2163c12a8825106109ce1398304850f09cc05c85e7012a1cf43b0822d050e107c20a83050a7e037413a85f90962095c3c28bcb04d90a1e14484c284e702e404a853f000e09cc146828705390a362f380950a7e04b425c828984aa330a143c629096a0002139c095000e1ddc370829c84db359c5fb8a3e84ab1cf411d86d1047b1e3c4018424846f0a6c875422d88e21bc2113c047017e02ec04a8b50842b00fc15242138aae06bc0fec46d1e4507be8d086ba834f07a47f580b919ee069c09383b683ab1ca432385e100021b7a0dfc1d506b645ca0dcc3f712210696212857f0cbd068e6188c2b1c0630920bfc2a505420f040accb05059904de1e68da3079d042e6f388f11d55041e6dd8451194103ce78c801e81db)))) (q (q (q (ReplayFast.packedGroup 6 0x5e2019c54b146e1a3434981b88003005400080330dba0b82019c043002a1cf422b80330481000600a8575000e049434a8a37023a1b5c0298077043e11c47bb846d0086000443d839f092e01fc41c88410a122b92092c0150e7a115c18d80150e7a115c2ba811d0b562ad208ec369002904164ce811913e903be380810e8027264400940e789f6039a076c3530055035e06b8a8501b311c488040d792fe29d41a980d701b2142441c40d980a6141c54440d79dea43dc77a805304c1023e0eb80a3011d02f62478868815702f402980d701da141c05580d9146502ae05e80ef20b602aa077d05b06b103b660d80d7983211c428385e2817b00b43e78471017a00b42898c1a805b00b406b85e281b3245c16a8a4281af035c27e850f01b211c417b40d988e21ac4489822d06b202aa06bc02d138a11c405ec9c713760b5448140ab86d200aa016c50909e614044df86b112be02ac2a78909138e035c05e890912be2134428802d1382047455d802a81af271c16a89ba8157257c055882e817b0d744dd40ab8d6202ac4e0848109da2f2c2368b18815703744e385d9109a2144427846d137a2cf40d6859f0bd2179c68989bb12120d740164095893e0d6202fc2490b6a0aca00cc8ed174500260cb81910012017c00c82470492025405586630f9a11ac19540ab812a416c1b240958032065c0c8880900be067405c804502260d0404a8875004e41cc05583650e16014c13940ab832e064400c8809033a02e404a804510ea41cc029805f02260d047858272812b002400c8249032e0644404824700be1f3406c866308e610243ae8094803302ac057805f033a02e40cb8045017a006423b873f1c4d006605e80ab015e017c004819d017206440cb801908e616dc06b8217034e15641ed40d7833a02f402f805301720114089834107720414139401984fa02f405580af00be00240ce80b9032e01147f58875034e0d942078018817b0024266846b015600cc0cb85330df2017c0ce804501da3e9c0cb85330df63fdc82d80ab015e017c004819d017201141b28023194a11dc0d3896504a63cc442f84b8815702ac21080530be2011402f9147003d02ae022805f228e002402982530be2107c00f405f8012067405c8191032e0114055880d01de115c07f86cf004e202418682528013067405c8191008a0a240048687101900261b4819703220024143905b00be11cc144819d017201142128777128e02f434381d0817b011405e819100121094021819d0172035c092810304da197c1c7836c80bf0a240ce80b90322065c022847700be40141dc8e2720e603fc232870b0826081c82a8360850f0a240ce80b9008a0da4347893b06d21a5c34a841f033a0a1c25c88a9192e1d044708f3110ca282a143c3690d2a0a1a145c7e322010a2605781ac850f01140ce9005192d09f60229005033a014c3288c9684e7252c446822b04fe25242809096820b0074082426d853e0674150426b978e00aa130c3ad107108b6116854e844308bc11041a9874206a212ac3bb06e5067e1af819e849b191c0a540898c8e0222125c0cd21a103ae01e80ea847f007437a42258afe196a10cc8571b6108261a0843e83f7011426841f183f621ca0b0c161058d042e283920a814f21e400785bc812b0a2c239408f8bbe07c2038c071010b1cf43b2407188461cf452d808f017e01c461b86fe80e30024038873d14b6023c04080bf04ea087c04282470c0e3aec7038ded0b86082420e8ea8810b181c73240718e7a296c04780bf04ea108400480710dfe025449c8247043e10742b3859f2436029c72087670ed23bc477b8407021501c639e842100e230dc135407194b6023c37f80be80c30c2442a40498c821cc2010c8d10971004629e847e801f0214024802100660214024804502fe01c4042804505420a940108061001e0d7c33580410092004400681370f86218415c846d060e121c5864071810a011415082a500c2003c008800d00a60f0c394812d0bc247a4452400f80420da410c8021008a0214024871d001a29fc3e1804100d6132c0078471028e0154397400f8042011404280490e3a003453f87c3043201ac2658713006605fc030800f00e20104089842f047e138c1078021010a01240228a7f00660184020800b044a0d34587423f84fe15e41a0859f04922cec3a3894a843302140248045004200cc53f806100820cb433786730432094c118c5b51eca0b3210cc369004101c66f785531b4d0086042802900420214022806100820124007854d0ce637bc19c859114090086010821900e208c411dc359005508c60228085001e0a841528b9f0d3d08660388061043219ac883421980e20d641184021801600340228041010a0184038800f004208646d383371f020ae2010c5531bde0864010827c80e3018402082590b6a16dc0428049008a003403882a1113608ec11ec5d5059908ee6d386bb1f020f42112c81b059901860308365044a16dc02082250092118c212406180c2089211cc57323e108c60228049234d08961b08127845200aa030c00b00820964030824e810b44040d6823100fe0894093883902260a9c23885b7083621044c0808510d6453c5378a7720360974530423780fe1cca118c225035a0104024825904a6440422b84b508da1adc2124225a20208940d68041008a) (ReplayFast.packedGroup 6 0x1584228846d048605a466d8091042623040b8804d1b5105a603f80dd08aa47f44a141639d8e31e47558dbb00fe11520a7c0dd0e7a107c00084150eee04f40a1c607088a35346368a211d4905060f491e7016a07140d040ab883e1cf405585da827b31d46a98ec11d86288475340ab8a6e107c02d80ab082a09d439e859a8263397c3068e60820f359c5758451020e339c60f845519b504962b08efd0859047e34f8259121104763bb869e822b1834063410d801e247a072c02908b1036608c89f2817b36bc6e08449194501ce3b1896b057e02f2011c497001e04b4097900515aa014c07f822b004603644a5813d01ca045c44681eb08d601ca072c34101061d3206cc023092e003c09780ff01b22d2a011c497025a2b5400780e503a60f5c011807281cb125c0968053045615e438a80d902420d3c805895d1e16252a02bc0570456014c18b850f0242354a02bc1210a1a354a011c0530456048424b802320b6013a011c053045607ac24b81af001e401471380230012067417a850d0bca2af4328875f0eee050c2308b808047125c880800f03d6389c029822b0c7606bc0c483c101421aa4286897b0046179455e86510ebe1ddc23082cc8047440400781eb03120f040509005057238c416c895d0f0e04bc07f8ad5200a1fbc02b8023243e018c12486cb1da228ec306894c81b3003c83940a181422a4437480a1158902661798d8e80930c241788d22808b00241484031883e012c02280310d221a2c2d585b7035a00a415082cd2212080a022c04b01320364022819d032200c4348868b0b5616dc0d68029053e080c024900506e90366018809900a6012c21185b7035a00a405a802b0466031c141814f04bd026620f84230836012c01885b7035a00a406c809918ca31e42258c74813306b413a8233005615a407081f501561db43a1809881c30c2469e40d9806216dc0d68029083e367c6dd844b1b6d00c602580310055026675390cb1aa500c606c8591083e108c20d804b0aee08cc7b780630132193c86886510c46125c03f810d187e2da46d48dbb1b3e35f46da803100a215ac5c881f701fa0fd407280e107c21e743d180810f7a1d141f38acb2196131c26481630b2604c4007836f1b6e2b0427086090c1e047a086c07f11ee0f4a04cd0fd1322091410681f900a601fc03582c1130224042368099054a0a7c5a880b30ad21f1c07480f10d9e22142d2881d12d102660fc805511fa007c19a80b30132203206cc04b07b20d6202fc2f11a39012e025806301b20a7c20f805f08d63bfc00f40d981b2017e34a805f021a01fc2cf8839068218cc1538841229e05a2086c41b00be1a5408683410c66120c1b2901b040d0436025801100be077c2b489688097012c880804b00be0f3c02586d9021a021c6ba410d8da6107c35a82490e7a012c34a85770496017c031907f06ca0f2459d810d0c7205f423389b9091a065c35e843304dd043687583ed0f8902c6007873680971a541b2857704960da4124804b052a16bc02f80b1067e070c08682cb00d606e2086c557035e0814236858b00a902c634a805f072a0d04319859f0cb202c40d784710906227c89f8899117502c634a86fb0e0e0ad41e1870101620d94197861f0aee017c1b4804b0ad20a54031811d083e12ec273880d024a0c5a025c57700c61a5402f8365021a0da412482a10496045402583c3160a107c16641158d2a018c3bb883f00320b32025d1cf0c9e19441e5861f0096329202fc5770d2a082c029864f0c4603e4328820504960d941b4805f038606f40e5814502820a3c10b8e77022a0a2a10bc6950416014c3288369040a03e42bb824b06ca017c0e5810d00c612dc00490db02fe4402105c6950aee02e41b4824900a605ac7238009195d081e4468579080a252a01cc03919f5077e03b885e83b308ac2898316811300ac2db85b10b5600a414082290e1e301c3358c93220e18fc3988089053d075e0148f6c839b08340e641c983922b644a982bd10d1072623881d715b2269457e8f4b0391075e4d281d715b22804238914f15f9075e1a98ad883a304b44b58d2a8393014c58041a982be0d4c0ec83ad02760b6419083df0dd61bb40e481a8837301541e641a78326237a0cbcfa11f4e0f220bdc73d08ad019e261803700cd013e360804e82f30eec90a412582f6157c0bd80bf04ea125c10f8593023209fa08ec8270c3619da07bc5430b7d031e15c8a3508e2031c4e3897314861c9c09240c7818e03dc48440c7823a25cc1ae83af207a1e543c98807100202ac063412581560b0a07bc471148603dc0bc8125147905e607b872712e6077c00080ab1dea14b41ca87e512b21e6481e8a4a824b25cc2829187138e04760298a4a81ef0d4c4b940a19dc22a4c15e894080f3003c802406380021bc2021c60d006701fc06b40158e7a051a003c07902320aea000c0150066010c00080070e7a115c50d836880871cf40038002806702842f840078142001c01980770dba1b441c6805300021cf4236804316c60d9c2c4842500c603dc81f811d0826133c5e540f78e7a00cc36e852116c602e407b90eb0bf503de23683670e7a010c000842500c600cc36886dd04161974290807706ca03dc1968675121a225207bc73d0086000421280330da21b74105865d08da2d8c029835706ca3c2c07b411d8c72)) (q (ReplayFast.packedGroup 6 0x29604e806d0e7a001c001c66b00061a7a04ec007013a19ac34781270b6e0276000806d0e7a051c11d80070b1a00bc313800d012f08c4150409380da1cf407a406d800e189c016806d0d163e62036c73d000e01dc0368259045219ac1ac40778e0e1c04346810f06d101b6000800d234d019e4c1811913b1001e0068001000e0b340178007000211b477f82a0809b000400682cc800f00bc07480f1016a02c40038077009a00561148014809b01dc39e8259009a16dc033404d805a01b407c804d0d22173203bc097000f00b401780b5000e0f340368557015a02cc367880d06f2024c6d8406d805e001c14a802d016a0f340368076812f003439e800306c2012c04ace2b04a5024e016802f016a001c1e6829500da03a407880b1015a02cc006873d0d9e21fc406816f194a235c561820d10c2021c40a804b0349021e00684c3006e1cd2036c02f0e7a05dc1f486bd101a01b42d340779e320132033c02f016a03a407880b1005e02d400684c3006e019c26b81d1057e060a026c001001a007a003c001001a0134003808701e600bc05a802d055203c4074807702ee3a4440683271c35021e026800d000207f41f74007809a00bc07480b501e202c4003830480ef00bc05a802d05521cf40bb8e91101a23e4127822305f5001e05c802f01d202d407880b1015a02cc0168001001a1cf422b80030d9e203403b82a902ee3c6400391c480ef00bc05980b9015a1cf400186cf101a0d0407480b501e202c40168001001a11c4699812300ee0d14260817709ce0fba03bc02f01d202d407880b11a6602cc05c80ad0e7a000c367880d02ba115c1a084710906027c016800100ee041404383b30a5a1f6c3aa851513f2177c743408781b2266a03bc02f01d202d407880b11a6611c4241809f1dea26bc91087970eb6062c16889c4809b00bc05a802d0002003414f8a0d0baa0aa41f7402d805a0134025800d0e7a021c212807708c60d8203bc04d005a021c025800d0e7a10943468077005e0d7c140886d00da0cfa043c02d010e400c026836906ca012c01780010e7a01ac0778055054a00bc05680b3005a013403b80010e7a015405c806d060e203410688d70ff5021e026836906ca00b403b802f0002003439e806b010e015405c806d067e0a9410781fb053e330c2ea80d2810f01341b4802d00d6012c39e80ee809b021c026823a810f013401780c5005a191c0968015005a021c383804d005e000439e822901264724066881100da0a7c3c68094812708a438391070b2a0822043c04d010e02263358126810f00bc01687290002003402a84cb053e1abc359858302b101360168031015100b601681d7005d00b6043802d0e7a00bc1ac834123aa013403680890002003468d833d0676024c11f8e110f8e37ba049c053014e45d2026c02f005a0d04026899081130004373802d00a604b41a0802f0002003439e83c3010e0d644c884d723aa01b47b683f30941021e0168341005e0136044869e805b11b40178001012e3bfc14f802f07860f1c1ca8097010e0134000800d0e7a182c7b685a10df21ca4049802d234e03dc791409780021cf404b8147010e013400682810dce027428082cd03aa1cd204ec04d072a3bd40298001005e0144394809d15a22b144fa899d01961d4c3e8816509fe2b8a04ec04d072a3bd4000802f00a2014c23884830e5214bc3ec87d1013a26544c9816509fe266204ec47100a6120c026852f0fb21f4439183951dea000401780512422279c4f68165029627c2016c4710906031c016852f1dea1f6c51689bb12e21d540654097810e00bc000800d018a31bc2b48014810f1cf40f7406d828a0292026c04d005501461e18096809b1cf422b84f0805f00bc000800d08e21cf403f81ad010e035c15380531082078441c81390e46142429687db0eaa032c0268a670d6601440368a61180e29dc0c391b7013e0e548758f4f1eae2124637807708ad01b603f80d7054e11c4420802f00a620e402681390e46021c28481e10a5a1f6c3aa80cb14ce1acc028886b14de1f743a781ad04ba055453b809d0f9501464c08347180e2982026c353229d00be00684710e7a01fc11b884101ae0a9c1d9850703c2177c7a5846d14a629ac2ff80cf0f721a8c0a94015800e34aa006c41f0e7a29a439e841f00020034017804d002a36e40368688802b0004006841f0e7a1054017804d0712037400a805118ed0056000800d083e1cf4017801518f619f4015817b22a2031a036c17b0229005639e841f00021054006802f009a19e400a802b044219f41ad80d51d5a14a44db80530d55013633c814704d500be00684150002107c39e80dd009a3b1c63c8eab1b76158c330802f03fe01b2026c00d083e000420a804d005605ec39e80dd071229a4063915122461834028c6b90469013639e83411116047a006c04d0156014406e873d083e000420a81630eee15fc2368b391db2003477588230286359a028c7770afe1054000841f0e7a03740268ed9205a3bac083404d81ba1cf420f8001082a058c1fc84b1029e037439e841f000210543bb813d02c611b4228804d18ee339c7548f2b012217440288f5f14d21394060404d81ba1cf420f8001082a058c3bb807f0c1a01346348c2d14d2151461f404d8e7a1ddc06e841f000210540b18043028204f4238860d139a) (ReplayFast.packedGroup 6 0x1fe407d8cdd118220cc21a8081003a136c19685bb197607cc6564185816604a20c1c72b00c63fdc25480630e561b7c35686e709fe3fdc0b6831907f2060c0c2801d1a49061624a81290979060e05985690761060606a802b11e6340206ac0d5005505ee0318ecb0c1a0bbc75684191d3505de29d8d3e825702cc095417186b63bca01ac03500062bba0b7c0ad02d705ac09684b5096e018c166801902b505ae0b484b70012018c0bf80f082d3030400080ba82c70724555869a82bf0a94078414f850a058a0a5c3c701b5034e06880d2824f034434f40d380c6036c53d80d31bf5048e2db80ce81eb03d42a740eb82be0b1a06dc0d100c60ea406782ed0b810346068864700a604b402bc0570175034632380c0816f018c575404f892e013a057c35f09bd02b60048568815701ac0674091838a224a046c1150c6e02d2045c11f00550216007812e80ef2d4408640718206011201fd1c7029d00ee055800300c6052a01cc03b01d600e2016cc2f00de351a001c0cf0006014c0ca8009033600fc37d80710e5e03c405d83c1016e02bc1b2805701821f5c03b802d136901de235812680e3000c1ca834106be03c41e0805300e100fe0018053072a0d0407883c1007e0d7c038c0a1022a02ec06586a902760b6482d81390172141c43185311f5a0c7c024403f8006014c1ca8341007e18cc08a80b5017646047cd80b8807f000c07883c1007e207c00484bd02b100fe001805300123e6c05c8115016a141c0b5400597e60b3a001c0cf0ad202ac045803f0786000c00282cf04a602140384005815600fc2b480cf0116027c0018143078602840af8395068200140358365028a02ec08c81850eae1d3c03b832d0cea094c4e980be80ef050c08c80630372015c3cd8571223e380c2258d02800b018c1a0835f0176032c08c82d9027606a46918d21000a183403b40038096106c00184c3018100fe1ca808d012200fc04580cf0ad2036c1ca83cd015a094c02580d101d302ec0a181150bba02d2068c25300960d7c05d811517b2237c06083a5193902b604f824909ee0d040c986bd017605740a18115016a046438a895b031a0e643408ae28123022c2b480ad0122018c05d814302324712038c063068201c467f80bb0232050a046c09f068202fc0ae8143031e02ea045c41f01d2033c2b480630286022c05d81190302015c060808d02ba37ec2a7408d815609d403183411a06356c038860d08c630bc2a48d468117023405a80cf00d6058c045808101d215a405580db016603440b4812281a3087c13a8063022a05740688563079a18dc1b58d591da2370c702849304c63cf450b416b8c6e19b20b4c3c30e561f9c46f408d8286058c04680e90ad2018c2bf90c9096213ac1258c9123d62bac22284fd1a9a04644d54165903e237a026c04d13d5008e02683e28003000401140a18002028202bc00100ad058e000834882bb00040ec415b8002056a0acc0010e490556000822682a701343f1414f809a18b20a6c04d111d052e0008666828f01342064145800210ba0a1c001062d05060268ca4827b00043a6413980020f5a098c00108dd049e0008218824700040e7411f80020f4208ac0010455043e0008a5a821301340b54107809a2792082c0010b9503de0268bb481eb01342f040f380023ee2078c001220103be02687c881d300046bc40dd809a206206dc001176103660008b5881a7013440b40cf80020ae2065c00112b9031600081aa818300044a440bf8002252a05dc00104fd02e6000888c816b00042bc40b380022d6a058c04d0d9d02b600080ba8157000405f40a980023b6a052c001124d009e0268026813b0004497409b8002241204cc0011239025e00089248127000449b4089800224a2043c001126101de000894c80db00044964065800224d202dc0011265013600081ae80933d6c54f402f970a012404c402d8afe092a00ac34b0645004e51782a104ca2d32006d1110fb620043ee880706b60e8c31b83a70c1a1212003c64d1a65000e2508497038e237a000c00700060004347866b0b6e049a000c73d000e1c1c01686fb00060ad40a3802b005e001c0018001009a163400689910cde025c000873d000e1c1c01686fb00060ad40a3804d1322055c1278013001a0df420d821f002a03740fd84a104f1004e19a8012809b1cf40038707005a1bec00182b5028e08ea001c0070e0e1c0439e8003021e026a001c0070e7a01340018077011200b4026873d000e000c03b805b05f6031c2388633090619641ac8909133e3bcc5b3880b1376076c519404d805e000405a853d05420f04582804c8007001c39e800308e2120c000800d0b02001c32c802d0e7a0da41ac85bf018e24242f1841701b50056016802f000211c439e806d016a0054032808704b2016c1ac80c70f9e04c2043c02d000e189c00a8f99005e01b407480b501e202c4043801500ca01b407480f1021200bc39e91d5049e07344724065802a001c31387070e0200b439e814706d23e640874015800e1bec39e80150d1a1a3c0324015800e00bc03680e901e200543348627029a02d4058800d0cd61c0437d83510d16130a00ac00700da03c4074866b005e02d40588361002901b6052806d06b2024a036c06d0e7a02940a3809d000e1c0437d800d04ae1b8c054867508da23aa054c00d1341))) (q (q (ReplayFast.packedGroup 6 0x3bdc47b84970056060418480cd0ca219e401985351aa900ce184842300c646aa00dc01b0006012200dc04900360334031803f01f2012c02c80331b4629fc6f480df210d0166031896e807f17dc349868d210e0dec6d188908037018c211803f003600ca024c0e10055006e6d18a7f160a006a01fc1770c1a350418a8eca806b1c4401540319bd203c200ac07510ee040c0a9400d802a00c402d800d007e45f402480ab0052248a018c01500b62a84006803f154618dc0188a9f0e2e02244c1824503ba1e7c54c805908d600d202dc01501122a7c006803f009200c455187171306077403289d90266023c28983bb00b602843fa875915361de42298fa080cb416c006405b8146144c1dd818c8063005401888690242260a01aca9b0d8e2a52018c015153e003401f8aa30e2e016c5508063006200d454c805908d62a6c54a86a70bfa01240d986c70cf6302408d4035802a044c4c1805b15420194006803f15462a7c044806710b211ac01a880b152a2a6c3dd8428806300540898065001a00fc5518067006a00c427d8a9a80cb016c122802a80b70054006905b00cd00c6760841f0062130a006c01500b600341ca8089153e02ac391806d02e20f1c032406d802a01b4551805b011202ac006810b07822764061898280db016c00a8089153e1c8c055800d072a052c032c3c313b203ac050400d8102016c03280151306005404481e50156027c360810b001a033c15889d900da021e335835f1a3608fc0a9408180c6005415280aa80db01b454d801501122a7c78487db0eaa09544ec87d90f6a1a9c27a800d15160d1c09d811710d2033c2db80ab0d82042c0248f2d07ba10a41898633152a425c4a38a990e9210244618c9c80db1b045e1810a80cb016c00a8aa301b6019202dca9d002b016c05d8081017200fc08a8015015240f43ca880710b21e4c40082d503060b4c245806d10d10206032817080db01b402c809c80b7005416a8081010e079c02d80db0126005405d903d0f2e1f84425408180b6036c04980cf0b6e1cb40578097010218cc66a869900da02ec332905b018a026c09f817901ce029432b8e910139020606780af012e0d0c02d80db0126020482d809a810307b400a405b810202cc04380cf015e025c02d886901da024c31d807f013200541a180f50782026c28885df0c2d03d604080b301da1d4404340ed80c601fc067803f01a229640cf814b00a22a344c389df03520282059c01505aa016c434807f013203b4049814b016503b603f809900b621a4360810b078202ce04d85050175016e040839500b601fc059810b002a033c04980990a0e0f0404d8ef50f6e0d0431989ac8167016c00a80cf0172416c04080930136144c05940e78a2600542ef86a7076a0d2c05d40b38b6e018c1f8408185aa005202dc06301e9005602d8033002a2ae401f806315621c9c04088690166052c06d824d13c20e540b08aae8167005455c803f00ca2ac2040c989002a2ae401f8ab100661414032814b13c1005601989890262278400a808107820284354903d0f2a1e444038789016621a431d850d12f502ce3608063078202841ca898920b62adc0598859155a01644ab8aaf00063ec47d940818262278400a89890d82039c82d8ab7030e40f431b87950f26201c4008859155a016404040e78d82039c4348ab70c6a19440c38e8281cf0054098905b13c102060738aae802b2624558801510d2128c74f87e4802b0ebc0068989019e0054547835f01d900560068679006604c44f086c102160f044c4805b03c60504067834b0faa1e543cb874f0f061f842db8e7f0a6a1fac7788015155a3c240408aae802b0d2c09d8015215a412a098c98910ce016a085c10b15462ae416a809282170284354813500b60224098839d021504d60f28135153e14c43f28799207a262209ac1e505aa02843548a65021503260258c9680cb09140c88065032a1c7c4c1911104ba1f743ec8a8b0e9e1ed402989d900ce06fc4358135153219d454f882101922a520cacaa103230644029819513c5064602980650322258c0cac245229d0646393911106ba0b543f280530f32475c4f04171801a0452032c06501120d540b8914f013505c6006805301250036098800d00ca016c42587e50f320fac044400d801a02d2055c07f14a5003600686c1153e061c5c3400d85aa065c3ee87db100e20040ca860d01761b04293872f01560234006819102e2028427a86590fee2a6a0cbc1e50a61065616a87190d8230543ef87fd011a1b0433f86f3009218420c8c6370d8a05c20a0c21f019d03de07b8140831f018c85380711b45062e06d872907861fb20c4c30b1ce5061e55c83af153d060e04983af011105b626e8ca882c7177c0b1414d85fa314a099c773011102ce55b8ab9152606c454740078e42137400340818cd23be424081b70102391c52e85d08103120437e81c309d500fe01f84f900af015c060403f8306034408f87ff0376060c031816d08d63fdc015803f0102080407d80b3000606d207dc06304e1020625d85691c12317201fc18301a200ac1b4872b06ca012c3ff81bb00c611ac3258643082a12c409980810006471c0a6803e810312c420a8421096e012c03180811d8633a451888c11066007426d80b68103020422889788103339c6728c1f19c6323c66d8561088a) (ReplayFast.packedGroup 6 0x84444b8caf0b060094013838502210066210801b0032001c068857f157a033c129835f08d1006e210802900060a841fc8007019e094c00c869301a200bc0f886410422225c0ba837e8033001c06782530052000c1af801b07822d0c00c401b800e443400180cf06be00a400c818b026d006688f85711426006c4028415163d001e08f80068023094406740078056001c0b48010802f01cc00b401180ae001e014801f000e02b41524007800600a4138801f02de003c01485a9015a0a840088101000e014c046801905ad001e150855b17460074003401f806200ec0148b51053e0a941b4803d01ca043c2448ba3003d00f60c98968807700a45a882a506d20d941fc83f702aa053c0588173005e4344084820d009900c60018031007300a413840338f36006c227857080630da41fb8003006200e402980330c9e1cbc0e040398176050c08c801680670fe436481c501ba108420a82e2806310840d3402d85be0722010c1470075000600080bc803b00044b3401b8002184a00bc0011a0100560008d94802700040e481631b75002e000807d1b91001e6dd80018002033a002d09108490006000801b000e000400a825900c605f420f802b05e2002c0028cbb089e38ba005c00507a5001e00b8001800a000400380c9000a21c473f816f0015001e00180630042001c0b7800100fe087c0028015005a004c1558a5101c6007411c841b1d55007600289fe80270084003816f000a004c22788868027001452740078042000c0318005000e012c00e40078002018c00283d50026113c00340218006018c000841f004205bc0188005105900c6010816f0002107c0028a3b083e00c417f845119e100c60028951197900b60028a408043000420f800521f5004e0028c32800f001458a4001800e02b4000800512d1001e000801101e10006001801302de001400a88e70026087c003816f002a01fc5bb90ab0eda1e8400280bb00021e945274013800601fc2cf8063000a004c8f580d68027167c003802100c6005421283fd0c66094c1a0909b08c60cb405d80b500d6015408a871506e202fc1a688fc800f000c00985a902de00542cf82530ace018c10f8005000e0bfc01686ef0a8e3b2c6398f1d0c1a010c07e87670ed20a843be8ef7089231c4582836b05b60c7484d82ef148d00b600981130ace01fc1a0800705fe01bc0b784151d59001e07880630542018c009816f0b5200640034013800600c417e801300fe008431984150ace0d040378063002a322c6a48451005900c60028cbb12a202da010c0630006001400ec8dd0ae2356417f89511909006e0028032802f001446c805f0055004e0028015029a30b2005c0051b35001e0028e29110e11247174005819e002c002841f002a0964129800700e205cc86980d921a6005c00e8005064a421c031829f070a1d7410e865d029e0ada005c005083e005412c8003000f03c4002841f002a0964129832500c6004a002c0cf0042006c0188497000a01e400a82530096125c30e816702b1001624b88c9064a150401c8007020640140058004807340b406d8e0e80630084018810300c6006c022815e8063008400d8031006b012c0b94031802a00e403f821f0042018c00d82530d862854720876911ee3bdc018830f034634e46a08ab31a7d00c600a8c5f1cfe39c45598e668043033c010801b002a093c0318035020603c435282a48043033c00d801504b2018c12785910042189459981571a3600d403b80f08043006c031830501e22d4407982a4803703c400d802100c6000c009401b8036008480a8015019e09dc0cc801b0042195c2a680150816093a010c0cf00360084078816f0206063c31780848043006c0108199002a055c031824f1a360cc4078810d110609b2010c0a70037033c00d80210096005412982970326012c00a825321a6005c192869304f50086067801b019a189400a825902463e6200dc01b0006035200dc06302b6234425f84a101810056010803102de005400d803380560c0c1788e14806300840198015003602b417a4021803625a400ac01b00fe12440188021008240140b78063092e12dc01588f7060639c401e803f0086183400a80c6807b0a94021803e8043108400d8061006200ac02580211cfe0c3c6aa4021803601840158063006201fc24880490042183402c803d03ea23dc3b48ef70a6a049433c804e80b300c4031801b00c200ac69e804980961b0c00d807f09220c3c50b87691dee3a0430680c704b6091c6e8403f884639fa01ac061005500c603f8491006201040819005092e23dc21080310066011400d802b120e0622019c0630036057a018c01b02e500be11280d11235006e210801a8043018c6ab401b80fe12440108041005e05bc00d88f7092e18aa00dc01b004200bc0b78a4e805f0084020801b00fe1244015822f005e23dc24b8031033a04aa018d0770082018c097812d15aa086c166876b012210ea017c01b07a50086010800301f5008600d8063005600bc01a82f10612112c68f401b80c6006c020900502061dc4018816b0042056a018c01b02061dc4020900500c600ac018806306fa0c2c248807f092e23dc66c81490ed23bdc0bd84231d41006e031807f0922006c47b84970066000c02480cd007e1942024c90b089e2de2019c07f0922006c21181f50ed2)) (q (ReplayFast.packedGroup 4 0x12fa001c001006a000420f804b019e16dc46f80171b2203a2000c0070006001434f812700162af400880011f0a003c802808501fe020c10e400b8006003c002801100161a840c2400b800200e2002c00302d2000c0568007019e000c000802902de16041af8341001e044c53f80bb02fe032c09d81450252050c5ee80bf012a01a40a8874b0f0236ac050805104ce0454083850b0171000e02b8007019e000c005825900f600a4015800100223d248cf8005027a083c33580ef020a09a404389b51b61002e00280070c82000c2d980cf00220004014802b054204f41078f650ca90016003869f0007015c00380cf06820004014800b0d1a03440028003053e2d440f8800d00d2085403a8021004602ec05c80bf07664372002c0070d1a00040148a7f000a07c2006ca0504a500161669109000a4244318859c8017033c1af84bf1b4a000c3a080328003001c005811d000e002c06985a9005202b4067835f02de251c1a082a5054226345d1800d0002032c00a815c8017002c29b80ce802b02ec09d839500a60f0482d8115014204e405c850705b21aa418f8fcc801710840148019054a005406782530036002c20a81a48017002c0b682f90c1a2324016401b800e033c129802900320a940238b51053e05540b986930d1a00bc0f888370b2a) (q (ReplayFast.packedGroup 1 0x40918003001e000420f802906d209242da80a71c120d9407b80ad047a0a82001c003006a0002001c0290006000420f804b0782017401b801302ca) (ReplayFast.packedGroup 0 0xf10002000c091808a8007000c00280290002107c004817e800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28735 : (runProg 6 (evenMask 217) (s28735,get4 s28735 0) p28735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h44 h76 h82 h87 h88 h90 h96 h100 h102 h104 h108 h110 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28735 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z887,(R Z5175 u120 120),Z887,Z887⟩,⟨(R Z1787 u36 36),(R (R (R Z6676 u44 44) u108 108) u110 110),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2826 63),(R (R Z7481 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z194,(R Z4272 u96 96),Z194,Z194⟩,⟨Z1082,(R Z5400 u120 120),Z1082,Z1082⟩,⟨Z2110,Z6883,Z2110,Z2110⟩,⟨Z3093,(R (R Z7725 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z437 65),(R Z4749 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1298 26),(R Z5851 u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u38 Z2359 38),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u127 Z3253 127)⟩,⟨⟨Z690,(R Z4950 u76 76),Z690,Z690⟩,⟨Z1483,(R (R Z6276 u44 44) u108 108),Z1483,Z1483⟩,⟨(R Z2593 u82 82),(R Z7224 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z971 24),(R Z5218 u87 87),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6729,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2943 113),Z7594,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4366 u87 87),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5462 u87 87) u96 96),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2145,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2145,Z2145⟩,⟨(R Z3122 u108 108),Z7767,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u26 Z475 26),Z4795,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1364,Z5995,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7104,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z719 u110 110),(R (R Z5011 u76 76) u96 96),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u26 Z1506 26),Z6438,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2658,(R (R Z7253 u82 82) u110 110),Z2658,Z2658⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4048,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z988 24),(R Z5304 u120 120),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z1930 38),(R (R Z6760 u82 82) u110 110),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2994,Z7642,Z2994,Z2994⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4542 u96 96) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1192 24),(R Z5650 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2187 u110 110),Z6971,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3177,(R (R (R Z7843 u44 44) u108 108) u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),(R Z4846 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1394,(R (R Z6084 u44 44) u108 108),Z1394,Z1394⟩,⟨(R u113 Z2525 113),Z7135,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3352⟩,⟨⟨(R u79 Z745 79),Z5067,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1534,(R Z6518 u110 110),Z1534,Z1534⟩,⟨(R u49 Z2717 49),(R (R Z7288 u82 82) u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4190,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1046,(R Z5341 u96 96),Z1046,Z1046⟩,⟨(R u104 Z2007 104),(R Z6835 u110 110),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3025 63),(R Z7683 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4700 u120 120),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1277,(R Z5743 u96 96),Z1277,Z1277⟩,⟨Z2301,Z7014,Z2301,Z2301⟩,Z3225⟩,⟨⟨(R u15 Z622 15),(R Z4905 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6195 u82 82),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2542 49),Z7172,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3462⟩,⟨⟨(R u15 Z765 15),(R (R Z5099 u87 87) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6583 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2769 38),(R (R Z7365 u44 44) u108 108),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,Z5186,Z940,Z940⟩,⟨(R u100 Z1796 100),(R (R Z6681 u44 44) u108 108),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u24 Z2863 24),Z7567,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4301 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1089 24),(R Z5416 u120 120),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2116,Z6891,Z2116,Z2116⟩,⟨(R Z3097 u44 44),(R Z7729 u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4765 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1302 26),(R Z5869 u120 120),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u38 Z2363 38),(R Z7052 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u127 Z3259 127)⟩,⟨⟨Z694,(R (R (R Z4963 u76 76) u87 87) u120 120),Z694,Z694⟩,⟨Z1493,Z6327,Z1493,Z1493⟩,⟨(R u49 Z2610 49),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3589⟩⟩,⟨⟨⟨Z35,Z3986,Z35,Z35⟩,⟨(R u24 Z975 24),(R Z5236 u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 Z1873 38),Z6737,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2953 113),(R (R Z7607 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z268,(R Z4470 u96 96),Z268,Z268⟩,⟨(R u24 Z1132 24),(R (R Z5491 u87 87) u120 120),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2155,(R Z6916 u82 82),Z2155,Z2155⟩,⟨(R u63 Z3128 63),(R (R Z7788 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4802 u87 87) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1371,(R (R Z6012 u44 44) u108 108),Z1371,Z1371⟩,⟨(R (R Z2475 u40 40) u44 44),Z7110,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z723 u110 110),(R Z5047 u76 76),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1510,Z6454,Z1510,Z1510⟩,⟨(R Z2673 u36 36),(R (R (R Z7260 u44 44) u82 82) u108 108),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4108 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,(R Z5310 u120 120),Z1005,Z1005⟩,⟨(R u38 Z1934 38),(R (R Z6774 u44 44) u108 108),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3005,Z7650,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z309 15),(R Z4550 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1196 24),Z5683,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2204,(R Z6978 u110 110),Z2204,Z2204⟩,⟨Z3200,(R (R Z7847 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z557 79),(R Z4854 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1398 26),Z6118,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2529 113),Z7143,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3395⟩,⟨⟨(R u79 Z750 79),Z5072,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6539,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2732 113),(R Z7292 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3710⟩⟩,⟨⟨⟨Z141,Z4206,Z141,Z141⟩,⟨Z1059,Z5362,Z1059,Z1059⟩,⟨Z2029,(R (R Z6851 u44 44) u108 108),Z2029,Z2029⟩,⟨(R u127 Z3050 127),Z7689,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4712 u120 120),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1285 u90 90),(R Z5749 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2342 u110 110),(R (R Z7029 u44 44) u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R Z3229 u110 110)⟩,⟨⟨(R u79 Z646 79),(R Z4917 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z6213 u44 44) u82 82) u108 108),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2546 49),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3489⟩,⟨⟨(R u79 Z786 79),(R Z5135 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6607,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2797,(R (R Z7391 u44 44) u108 108),Z2797,Z2797⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z953,(R Z5191 u120 120),Z953,Z953⟩,⟨(R u100 Z1800 100),(R (R Z6686 u44 44) u108 108),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2880 u40 40),Z7577,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4322 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1094,(R (R Z5443 u87 87) u96 96),Z1094,Z1094⟩,⟨Z2133,Z6898,Z2133,Z2133⟩,⟨Z3108,Z7746,Z3108,Z3108⟩⟩,⟨⟨Z455,(R Z4773 u96 96),Z455,Z455⟩,⟨(R u26 Z1306 26),Z5958,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2367,Z7071,Z2367,Z2367⟩,(R u127 Z3263 127)⟩,⟨⟨Z702,(R Z4989 u76 76),Z702,Z702⟩,⟨Z1497,Z6402,Z1497,Z1497⟩,⟨(R u113 Z2624 113),(R Z7237 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4002,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R Z5263 u96 96),Z980,Z980⟩,⟨Z1911,Z6745,Z1911,Z1911⟩,⟨Z2961,(R (R Z7626 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z284,(R Z4524 u96 96),Z284,Z284⟩,⟨(R u24 Z1184 24),(R (R Z5503 u87 87) u120 120),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2170,Z6935,Z2170,Z2170⟩,⟨(R u127 Z3153 127),(R (R (R Z7808 u44 44) u108 108) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4809 u87 87),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1381,(R Z6034 u82 82),Z1381,Z1381⟩,⟨(R (R Z2479 u40 40) u44 44),Z7118,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3317⟩,⟨⟨(R u15 Z731 15),(R Z5052 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1514,(R (R Z6474 u44 44) u108 108),Z1514,Z1514⟩,⟨(R u100 Z2687 100),(R Z7269 u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4123,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5315 u87 87),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z1944 38),Z6812,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z3014 u90 90),(R Z7663 u110 110),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z328 79),Z4652,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1200 24),(R (R Z5729 u96 96) u120 120),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2235,Z6993,Z2235,Z2235⟩,⟨Z3208,(R Z7851 u110 110),Z3208,Z3208⟩⟩,⟨⟨Z586,(R Z4858 u96 96),Z586,Z586⟩,⟨(R u26 Z1405 26),(R (R Z6150 u44 44) u108 108),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2533 113),(R (R Z7158 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3437⟩,⟨⟨(R u79 Z757 79),Z5081,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6552 u44 44) u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2743 113),(R (R Z7348 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3733⟩⟩,⟨⟨⟨Z173,(R Z4242 u120 120),Z173,Z173⟩,⟨Z1074,(R Z5368 u96 96),Z1074,Z1074⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6862,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z3061 127),Z7695,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4724 u120 120),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u26 Z1290 26),(R Z5820 u120 120),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2347,Z7035,Z2347,Z2347⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z657 79),(R (R Z4926 u76 76) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1469,(R (R Z6218 u82 82) u110 110),Z1469,Z1469⟩,⟨(R u49 Z2550 49),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5143 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1712,Z6622,Z1712,Z1712⟩,⟨(R (R Z2803 u102 102) u120 120),Z7413,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u87 87),(R Z5209 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u100 Z1848 100),(R Z6714 u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2926 49),Z7585,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4354 u87 87),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1112,(R (R Z5458 u87 87) u96 96),Z1112,Z1112⟩,⟨Z2141,(R Z6902 u82 82),Z2141,Z2141⟩,⟨(R Z3118 u108 108),(R (R Z7761 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4781 u120 120),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1312 26),Z5978,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7097,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3267 63)⟩,⟨⟨Z709,(R (R Z5007 u76 76) u96 96),Z709,Z709⟩,⟨Z1502,Z6426,Z1502,Z1502⟩,⟨(R u113 Z2635 113),(R Z7245 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4032,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z984,(R Z5267 u96 96),Z984,Z984⟩,⟨(R Z1920 u102 102),(R Z6752 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u26 Z2981 26),Z7632,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z294,(R Z4536 u96 96),Z294,Z294⟩,⟨(R u24 Z1188 24),(R (R Z5507 u87 87) u120 120),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6963,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u127 Z3164 127),(R Z7813 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4827 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1389,Z6062,Z1389,Z1389⟩,⟨(R u49 Z2511 49),Z7128,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3322⟩,⟨⟨(R u15 Z741 15),(R Z5058 u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u26 Z1518 26),Z6482,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R Z2695 u120 120),(R (R (R Z7284 u44 44) u82 82) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4146 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5323 u87 87),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2001 u40 40),(R (R Z6824 u44 44) u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3018,(R (R Z7679 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z344 79),Z4672,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1236 26),(R (R Z5735 u96 96) u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2240 u108 108),Z7000,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3216⟩,⟨⟨(R Z590 u44 44),(R Z4898 u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u26 Z1409 26),(R Z6174 u82 82),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2537 113),(R (R Z7166 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3455⟩,⟨⟨(R u15 Z761 15),(R (R Z5091 u87 87) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6562,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2753,(R (R Z7357 u44 44) u108 108),Z2753,Z2753⟩,Z3758⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4266,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u24 Z1078 24),(R Z5372 u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2104,(R (R Z6876 u44 44) u108 108),Z2104,Z2104⟩,⟨Z3071,Z7710,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4736 u76 76) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1294 26),Z5833,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u38 Z2353 38),(R Z7042 u82 82),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3248 127)⟩,⟨⟨Z669,(R (R Z4937 u76 76) u87 87),Z669,Z669⟩,⟨Z1479,(R Z6230 u82 82),Z1479,Z1479⟩,⟨(R u113 Z2570 113),(R Z7217 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3519⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5147 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1753 100),Z6666,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u63 Z2808 63),Z7443,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,Z5177,Z917,Z917⟩,⟨(R Z1788 u36 36),(R (R Z6678 u44 44) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2846 127),(R (R Z7482 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4282,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1083,Z5408,Z1083,Z1083⟩,⟨Z2112,(R Z6884 u82 82),Z2112,Z2112⟩,⟨(R Z3094 u44 44),(R (R Z7726 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),Z4751,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1299 26),(R Z5863 u120 120),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2360,(R (R Z7049 u82 82) u110 110),Z2360,Z2360⟩,(R u127 Z3254 127)⟩,⟨⟨Z691,(R (R (R Z4955 u76 76) u87 87) u96 96),Z691,Z691⟩,⟨Z1490,Z6298,Z1490,Z1490⟩,⟨Z2594,(R Z7225 u82 82),Z2594,Z2594⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,(R (R Z5219 u87 87) u120 120),Z972,Z972⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6730,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2946 113),Z7595,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4426 u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1126 u88 88),(R (R Z5463 u87 87) u96 96),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2146,(R (R Z6913 u82 82) u110 110),Z2146,Z2146⟩,⟨(R Z3123 u108 108),Z7768,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4796 u120 120),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1366,Z6007,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7105,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z720 u110 110),(R Z5032 u76 76),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u26 Z1507 26),Z6442,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2670 u36 36),(R Z7254 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4062 u76 76) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z989 24),(R Z5307 u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u38 Z1931 38),(R Z6761 u82 82),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2997,Z7644,Z2997,Z2997⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4543 u96 96) u120 120),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1193 24),(R Z5656 u96 96),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6972,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3194,(R (R (R Z7844 u44 44) u108 108) u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),(R Z4851 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1395 26),Z6094,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2526 113),Z7136,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3357⟩,⟨⟨(R u79 Z747 79),Z5068,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1535,Z6534,Z1535,Z1535⟩,⟨(R u49 Z2719 49),(R (R Z7289 u82 82) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4194 u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1048,(R Z5349 u120 120),Z1048,Z1048⟩,⟨(R u104 Z2009 104),Z6840,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3037 63),(R Z7684 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u24 Z365 24),Z4704,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1280,(R (R Z5744 u96 96) u120 120),Z1280,Z1280⟩,⟨Z2318,(R (R Z7022 u44 44) u108 108),Z2318,Z2318⟩,(R Z3226 u110 110)⟩,⟨⟨(R u15 Z633 15),(R (R Z4906 u76 76) u87 87),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6198 u82 82),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2543 49),(R Z7177 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3463⟩,⟨⟨(R u15 Z766 15),(R Z5100 u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6584 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2773 38),Z7374,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R Z5187 u120 120),Z941,Z941⟩,⟨(R u100 Z1797 100),(R (R Z6682 u44 44) u108 108),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u24 Z2866 24),(R (R Z7573 u44 44) u108 108),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4302 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1090 24),(R (R Z5432 u87 87) u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2128,Z6892,Z2128,Z2128⟩,⟨Z3099,(R (R Z7736 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z449 65),Z4767,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1303 26),(R Z5870 u120 120),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2364,Z7057,Z2364,Z2364⟩,(R u127 Z3260 127)⟩,⟨⟨Z695,(R (R Z4964 u76 76) u87 87),Z695,Z695⟩,⟨Z1494,(R (R Z6330 u44 44) u108 108),Z1494,Z1494⟩,⟨(R u113 Z2621 113),(R (R Z7234 u82 82) u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3990 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z976 24),Z5245,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 Z1880 38),Z6738,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2955 113),(R (R (R Z7623 u44 44) u108 108) u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z275,(R Z4472 u96 96),Z275,Z275⟩,⟨(R u24 Z1135 24),(R Z5493 u87 87),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2156,Z6922,Z2156,Z2156⟩,⟨(R u63 Z3140 63),(R (R Z7789 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4806 u87 87),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1375,(R Z6014 u110 110),Z1375,Z1375⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z7113 u44 44) u108 108),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z726 15),(R (R Z5048 u76 76) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u26 Z1511 26),Z6455,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u100 Z2681 100),(R Z7264 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3647⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4112 u76 76) u120 120),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1006,(R Z5311 u120 120),Z1006,Z1006⟩,⟨(R u38 Z1941 38),(R Z6775 u110 110),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z3008,Z7651,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z315 15),(R Z4552 u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1197 24),Z5688,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2212 u44 44),Z6980,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3201,(R (R Z7848 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R Z562 u76 76),(R Z4855 u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1400,Z6123,Z1400,Z1400⟩,⟨(R u113 Z2530 113),Z7144,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3432⟩,⟨⟨(R u79 Z751 79),(R Z5073 u87 87),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6546,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2733 113),Z7321,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3716⟩⟩,⟨⟨⟨Z152,(R Z4210 u96 96),Z152,Z152⟩,⟨(R Z1070 u87 87),(R Z5365 u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6855,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u127 Z3051 127),Z7691,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4716,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1286 u90 90),(R (R Z5750 u96 96) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2343 u110 110),(R (R Z7030 u44 44) u108 108),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z647 79),(R (R Z4918 u76 76) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1447,(R (R (R Z6214 u44 44) u82 82) u108 108),Z1447,Z1447⟩,⟨(R u49 Z2547 49),(R (R Z7184 u82 82) u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3491⟩,⟨⟨(R u79 Z788 79),Z5137,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6610 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7392 u110 110),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z963,(R Z5193 u87 87),Z963,Z963⟩,⟨Z1817,(R (R Z6687 u44 44) u108 108),Z1817,Z1817⟩,⟨Z2912,Z7578,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4326 u87 87) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,(R (R Z5451 u87 87) u120 120),Z1095,Z1095⟩,⟨Z2134,Z6899,Z2134,Z2134⟩,⟨Z3110,(R (R Z7754 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨Z459,Z4777,Z459,Z459⟩,⟨(R u26 Z1307 26),Z5959,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u38 Z2368 38),(R (R Z7077 u44 44) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3264⟩,⟨⟨Z703,(R (R Z4991 u76 76) u96 96),Z703,Z703⟩,⟨Z1499,Z6406,Z1499,Z1499⟩,⟨(R u113 Z2632 113),(R Z7238 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4006 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z981 24),(R Z5264 u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1917,Z6747,Z1917,Z1917⟩,⟨Z2965,(R Z7627 u110 110),Z2965,Z2965⟩⟩,⟨⟨Z285,(R Z4528 u96 96),Z285,Z285⟩,⟨(R u24 Z1185 24),(R Z5504 u87 87),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2171,(R (R Z6941 u44 44) u108 108),Z2171,Z2171⟩,⟨(R u127 Z3154 127),(R (R Z7809 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4810 u87 87) u120 120),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1382,Z6042,Z1382,Z1382⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z7123 u44 44) u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3318⟩,⟨⟨(R u15 Z732 15),(R Z5053 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1515,(R (R Z6475 u44 44) u108 108),Z1515,Z1515⟩,⟨Z2688,(R Z7270 u82 82),Z2688,Z2688⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4126,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5316 u87 87) u96 96),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z6813 u44 44) u108 108),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R Z3015 u90 90),Z7665,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z331 79),Z4656,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1201 24),(R Z5731 u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2236 u108 108),(R (R Z6996 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3210,Z7852,Z3210,Z3210⟩⟩,⟨⟨(R Z587 u44 44),(R Z4886 u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u26 Z1406 26),(R (R Z6151 u44 44) u108 108),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2534 113),(R (R (R Z7163 u44 44) u108 108) u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3451⟩,⟨⟨Z758,Z5084,Z758,Z758⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6555 u110 110),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2744 113),Z7351,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4244 u120 120),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1075 u87 87),(R Z5369 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z6873,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u127 Z3062 127),Z7696,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4732,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u26 Z1291 26),Z5824,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u38 Z2350 38),Z7036,(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z658 79),(R (R Z4934 u76 76) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1470,(R (R Z6219 u82 82) u110 110),Z1470,Z1470⟩,⟨(R u49 Z2551 49),(R Z7200 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5144 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1730 38),(R (R Z6654 u44 44) u108 108),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R Z2804 u102 102),(R (R Z7429 u44 44) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,(R Z5210 u87 87),Z967,Z967⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6718,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2929 49),Z7587,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4358 u87 87) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1122,(R (R Z5459 u87 87) u96 96),Z1122,Z1122⟩,⟨Z2142,(R Z6904 u82 82),Z2142,Z2142⟩,⟨Z3119,(R (R Z7762 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨Z472,Z4783,Z472,Z472⟩,⟨(R u26 Z1314 26),Z5990,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7098,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3268 63)⟩,⟨⟨Z711,(R (R Z5008 u76 76) u96 96),Z711,Z711⟩,⟨Z1503,(R (R Z6430 u44 44) u108 108),Z1503,Z1503⟩,⟨(R u113 Z2636 113),(R Z7247 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4036,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z985,Z5288,Z985,Z985⟩,⟨(R Z1922 u102 102),(R Z6754 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u26 Z2984 26),Z7633,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4538 u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1189 24),(R (R Z5605 u96 96) u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R (R Z2184 u108 108) u110 110),(R (R Z6966 u44 44) u108 108),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨(R u127 Z3165 127),Z7815,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4832,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1390,Z6070,Z1390,Z1390⟩,⟨(R u49 Z2514 49),Z7129,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3324⟩,⟨⟨(R u79 Z742 79),(R Z5062 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u26 Z1519 26),Z6494,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2700,(R (R (R Z7285 u44 44) u82 82) u108 108),Z2700,Z2700⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4148 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,(R (R Z5324 u87 87) u120 120),Z1023,Z1023⟩,⟨(R Z2002 u40 40),(R Z6825 u110 110),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3019 63),(R (R Z7680 u44 44) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z349 u87 87),Z4680,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1261,(R Z5736 u96 96),Z1261,Z1261⟩,⟨Z2241,(R (R Z7004 u44 44) u108 108),Z2241,Z2241⟩,Z3218⟩,⟨⟨(R Z591 u44 44),(R Z4901 u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u26 Z1410 26),(R Z6182 u82 82),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2538 113),(R Z7168 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3456⟩,⟨⟨(R u15 Z762 15),(R Z5095 u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6563,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u38 Z2756 38),(R Z7358 u110 110),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3759⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4269 u96 96),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u24 Z1079 24),(R Z5394 u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2105,(R (R Z6877 u44 44) u108 108),Z2105,Z2105⟩,⟨Z3073,Z7722,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4740 u76 76) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1295 26),Z5843,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u38 Z2356 38),(R Z7043 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3249 127)⟩,⟨⟨Z671,(R (R Z4941 u76 76) u96 96),Z671,Z671⟩,⟨Z1480,Z6255,Z1480,Z1480⟩,⟨(R u113 Z2572 113),(R Z7218 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3536⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5168,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1763 u102 102),Z6667,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 Z2811 63),(R (R Z7448 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,Z5183,Z922,Z922⟩,⟨(R Z1789 u36 36),(R (R Z6679 u44 44) u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2849 127),(R Z7485 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4288,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1087 24),(R Z5412 u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2113,Z6888,Z2113,Z2113⟩,⟨(R Z3095 u44 44),(R Z7727 u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4753 u87 87),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1300 26),Z5864,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2361,(R Z7050 u82 82),Z2361,Z2361⟩,(R u127 Z3256 127)⟩,⟨⟨Z692,(R (R Z4959 u76 76) u87 87),Z692,Z692⟩,⟨Z1491,Z6306,Z1491,Z1491⟩,⟨(R u49 Z2597 49),(R Z7226 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3978,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R Z5220 u87 87),Z973,Z973⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z6731 u82 82),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2947 113),Z7596,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u38 Z263 38),Z4456,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5489 u87 87),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2153,(R Z6914 u82 82),Z2153,Z2153⟩,⟨Z3124,(R (R Z7771 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z492,(R Z4800 u87 87),Z492,Z492⟩,⟨Z1369,(R (R Z6010 u44 44) u108 108),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7106,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z721 u110 110),(R (R Z5039 u76 76) u120 120),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1508,Z6446,Z1508,Z1508⟩,⟨(R Z2671 u36 36),(R Z7255 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4078 u76 76) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z990,Z5308,Z990,Z990⟩,⟨(R u38 Z1932 38),(R Z6762 u82 82),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z3002,(R (R Z7647 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨Z300,(R (R Z4544 u96 96) u120 120),Z300,Z300⟩,⟨(R u24 Z1194 24),(R (R Z5660 u96 96) u120 120),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2189,Z6974,Z2189,Z2189⟩,⟨Z3198,(R (R (R Z7845 u44 44) u108 108) u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z555 79),(R Z4852 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1396 26),(R Z6102 u82 82),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2527 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3359⟩,⟨⟨(R u79 Z748 79),Z5069,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1536,Z6535,Z1536,Z1536⟩,⟨(R u113 Z2727 113),(R Z7290 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4196 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1057,Z5350,Z1057,Z1057⟩,⟨(R u104 Z2010 104),(R (R Z6843 u44 44) u108 108),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3045 127),Z7685,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u24 Z370 24),Z4708,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R Z1282 u90 90),(R (R Z5747 u96 96) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2319,(R (R (R Z7027 u44 44) u108 108) u110 110),Z2319,Z2319⟩,(R Z3227 u110 110)⟩,⟨⟨(R u15 Z634 15),(R (R Z4910 u76 76) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6202 u82 82),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2544 49),(R Z7178 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3467⟩,⟨⟨(R u15 Z767 15),(R Z5101 u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6591,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2775,(R (R Z7389 u44 44) u108 108),Z2775,Z2775⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z951,Z5189,Z951,Z951⟩,⟨(R u100 Z1798 100),(R (R Z6683 u44 44) u108 108),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u24 Z2872 24),(R Z7574 u110 110),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4303 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1091 24),(R Z5439 u87 87),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2130,Z6893,Z2130,Z2130⟩,⟨Z3101,(R (R Z7743 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z450 65),Z4768,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1304 26),(R (R Z5934 u44 44) u108 108),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u38 Z2365 38),(R (R Z7063 u44 44) u108 108),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u127 Z3261 127)⟩,⟨⟨Z696,(R (R Z4980 u76 76) u96 96),Z696,Z696⟩,⟨Z1495,(R (R Z6331 u44 44) u108 108),Z1495,Z1495⟩,⟨(R u113 Z2622 113),(R Z7235 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3992 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z977 24),(R Z5247 u96 96),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1885,(R (R Z6743 u44 44) u108 108),Z1885,Z1885⟩,⟨(R u113 Z2956 113),(R (R Z7624 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z276,(R Z4502 u120 120),Z276,Z276⟩,⟨Z1155,(R (R Z5496 u87 87) u120 120),Z1155,Z1155⟩,⟨(R Z2159 u44 44),(R (R Z6927 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3151 127),(R (R Z7790 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4807 u87 87),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1376,Z6019,Z1376,Z1376⟩,⟨(R Z2477 u44 44),(R Z7114 u110 110),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z727 15),(R Z5050 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u26 Z1512 26),Z6458,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2682,(R (R (R Z7267 u44 44) u82 82) u108 108),Z2682,Z2682⟩,Z3649⟩⟩,⟨⟨⟨Z88,Z4121,Z88,Z88⟩,⟨Z1016,Z5312,Z1016,Z1016⟩,⟨(R u38 Z1942 38),Z6776,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3012,(R (R Z7655 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z318 15),Z4634,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1198 24),(R Z5725 u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2214 u44 44),(R (R Z6987 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3202,(R Z7849 u110 110),Z3202,Z3202⟩⟩,⟨⟨Z573,(R (R Z4856 u96 96) u120 120),Z573,Z573⟩,⟨Z1401,Z6130,Z1401,Z1401⟩,⟨(R u113 Z2531 113),(R (R Z7147 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3433⟩,⟨⟨(R u79 Z752 79),Z5076,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6550 u44 44) u108 108),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2738 113),(R (R Z7338 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3719⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4212 u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1071 u87 87),(R Z5366 u96 96),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z6858 u44 44) u108 108),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z3056 127),(R (R Z7692 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z390,Z4720,Z390,Z390⟩,⟨Z1287,(R (R Z5751 u96 96) u120 120),Z1287,Z1287⟩,⟨(R Z2344 u110 110),(R Z7032 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z648 79),(R Z4920 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1452,(R (R (R Z6215 u44 44) u82 82) u108 108),Z1452,Z1452⟩,⟨(R u49 Z2548 49),(R Z7185 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3495⟩,⟨⟨(R u79 Z793 79),(R Z5140 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6611 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2801 u120 120),Z7395,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u87 87),(R Z5197 u96 96),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6706,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2920 49),(R (R Z7583 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4328 u87 87) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1110,(R (R Z5456 u87 87) u96 96),Z1110,Z1110⟩,⟨Z2135,Z6900,Z2135,Z2135⟩,⟨Z3112,(R (R (R Z7759 u44 44) u108 108) u110 110),Z3112,Z3112⟩⟩,⟨⟨(R u26 Z462 26),Z4779,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z1308 26),(R Z5962 u82 82),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2401,Z7095,Z2401,Z2401⟩,(R u63 Z3265 63)⟩,⟨⟨Z705,(R (R Z5004 u76 76) u96 96),Z705,Z705⟩,⟨Z1500,Z6410,Z1500,Z1500⟩,⟨(R u113 Z2633 113),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4008 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z982 24),(R (R Z5265 u96 96) u120 120),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z1918 u102 102),(R Z6748 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2977,(R Z7629 u110 110),Z2977,Z2977⟩⟩,⟨⟨Z287,(R Z4530 u96 96),Z287,Z287⟩,⟨(R u24 Z1186 24),(R Z5505 u87 87),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2172,Z6944,Z2172,Z2172⟩,⟨(R u127 Z3162 127),(R (R Z7810 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z512,(R Z4811 u87 87),Z512,Z512⟩,⟨Z1387,Z6050,Z1387,Z1387⟩,⟨(R u49 Z2509 49),Z7125,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3319⟩,⟨⟨(R u15 Z735 15),(R (R Z5054 u76 76) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1516,(R (R Z6476 u44 44) u108 108),Z1516,Z1516⟩,⟨(R u100 Z2689 100),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4130 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1020 u82 82),(R Z5320 u87 87),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z1977,Z6816,Z1977,Z1977⟩,⟨(R Z3016 u90 90),(R (R Z7673 u44 44) u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4664 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1202 24),(R Z5733 u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2237 u108 108),(R Z6997 u110 110),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3212⟩,⟨⟨(R Z588 u44 44),(R Z4891 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u26 Z1407 26),(R (R Z6152 u44 44) u108 108),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2535 113),(R (R Z7164 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3452⟩,⟨⟨(R u15 Z759 15),(R Z5085 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6558,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2745 113),Z7352,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4250,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1076,(R (R Z5370 u96 96) u120 120),Z1076,Z1076⟩,⟨Z2083,(R (R (R Z6874 u44 44) u108 108) u110 110),Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R Z7701 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4733 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1292 26),Z5828,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2351,(R Z7040 u82 82),Z2351,Z2351⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z659 79),(R Z4935 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1471,(R Z6222 u82 82),Z1471,Z1471⟩,⟨(R u113 Z2568 113),(R Z7215 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5145 u96 96) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1736 u36 36),(R (R Z6655 u44 44) u108 108),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7439 u44 44) u108 108),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u87 87),(R (R Z5211 u87 87) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6721,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2932 49),Z7589,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z244,(R (R Z4360 u87 87) u120 120),Z244,Z244⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5460 u87 87) u96 96),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2143,(R Z6907 u82 82),Z2143,Z2143⟩,⟨(R Z3120 u108 108),(R Z7764 u110 110),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4784 u87 87),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1341,Z5991,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7102 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨Z714,(R (R (R Z5009 u76 76) u96 96) u120 120),Z714,Z714⟩,⟨Z1504,(R (R Z6431 u44 44) u108 108),Z1504,Z1504⟩,⟨Z2645,(R Z7249 u82 82),Z2645,Z2645⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4038 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,(R Z5295 u120 120),Z986,Z986⟩,⟨Z1923,(R Z6755 u82 82),Z1923,Z1923⟩,⟨Z2986,(R (R Z7638 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R Z296 u102 102),(R Z4540 u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u24 Z1190 24),(R Z5606 u96 96),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6968,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u127 Z3166 127),(R (R (R Z7833 u44 44) u108 108) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4835 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1392,(R (R Z6082 u44 44) u108 108),Z1392,Z1392⟩,⟨(R u49 Z2522 49),(R (R Z7132 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3325⟩,⟨⟨(R u79 Z743 79),Z5065,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1520,(R (R Z6514 u44 44) u108 108),Z1520,Z1520⟩,⟨(R u49 Z2706 49),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4178 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,(R Z5325 u87 87),Z1025,Z1025⟩,⟨(R u104 Z2004 104),Z6826,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3023 63),(R (R Z7681 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z353,(R Z4684 u120 120),Z353,Z353⟩,⟨Z1273,(R Z5737 u96 96),Z1273,Z1273⟩,⟨Z2295,(R (R Z7011 u44 44) u108 108),Z2295,Z2295⟩,Z3221⟩,⟨⟨Z618,(R Z4902 u120 120),Z618,Z618⟩,⟨Z1413,(R Z6190 u82 82),Z1413,Z1413⟩,⟨(R u113 Z2540 113),(R Z7169 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3458⟩,⟨⟨(R u15 Z763 15),(R Z5096 u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u24 Z1617 24),Z6566,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u38 Z2765 38),Z7359,(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3760⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4270 u96 96),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u24 Z1080 24),Z5398,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2107,(R Z6878 u110 110),Z2107,Z2107⟩,⟨Z3086,(R (R (R Z7723 u44 44) u108 108) u110 110),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z426 1),(R Z4747 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1296 26),(R Z5847 u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u38 Z2357 38),(R Z7044 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3250 127)⟩,⟨⟨Z688,(R Z4945 u76 76),Z688,Z688⟩,⟨Z1481,(R (R Z6274 u44 44) u108 108),Z1481,Z1481⟩,⟨(R u113 Z2573 113),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3553⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5173,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1765,(R (R (R Z6674 u44 44) u108 108) u110 110),Z1765,Z1765⟩,⟨(R u63 Z2814 63),Z7452,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z938,(R Z5184 u120 120),Z938,Z938⟩,⟨Z1791,(R (R Z6680 u44 44) u108 108),Z1791,Z1791⟩,⟨(R (R Z2855 u87 87) u120 120),Z7486,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z212 1),Z4294,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z1088 24),(R Z5415 u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2115,Z6889,Z2115,Z2115⟩,⟨(R Z3096 u44 44),(R Z7728 u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4757 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1301 26),Z5865,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u38 Z2362 38),(R Z7051 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u127 Z3257 127)⟩,⟨⟨Z693,(R (R Z4962 u76 76) u87 87),Z693,Z693⟩,⟨Z1492,Z6310,Z1492,Z1492⟩,⟨(R u49 Z2598 49),(R Z7227 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3982,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z974,(R Z5221 u87 87),Z974,Z974⟩,⟨Z1871,Z6735,Z1871,Z1871⟩,⟨(R u113 Z2952 113),Z7604,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4458 u120 120),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u24 Z1130 24),(R Z5490 u87 87),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2154,(R Z6915 u82 82),Z2154,Z2154⟩,⟨(R u63 Z3127 63),(R (R (R Z7787 u44 44) u108 108) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z503,(R Z4801 u87 87),Z503,Z503⟩,⟨Z1370,(R (R Z6011 u44 44) u108 108),Z1370,Z1370⟩,⟨Z2454,Z7107,Z2454,Z2454⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z722 u110 110),(R Z5040 u76 76),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1509,Z6451,Z1509,Z1509⟩,⟨(R Z2672 u36 36),(R Z7256 u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4104 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,Z5309,Z1004,Z1004⟩,⟨(R u38 Z1933 38),(R Z6763 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z3003,(R Z7648 u110 110),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z308 15),(R Z4546 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1195 24),(R Z5662 u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2203,(R (R Z6977 u44 44) u108 108),Z2203,Z2203⟩,⟨Z3199,(R (R Z7846 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z556 79),(R Z4853 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1397 26),Z6110,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2528 113),(R Z7141 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3378⟩,⟨⟨(R u79 Z749 79),(R Z5070 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1546,Z6538,Z1546,Z1546⟩,⟨(R u113 Z2731 113),(R Z7291 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3708⟩⟩,⟨⟨⟨Z139,Z4202,Z139,Z139⟩,⟨Z1058,(R Z5352 u96 96),Z1058,Z1058⟩,⟨(R u104 Z2013 104),Z6846,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3049 127),Z7688,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4710 u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1283 u90 90),(R Z5748 u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2339,(R (R Z7028 u44 44) u108 108),Z2339,Z2339⟩,(R Z3228 u110 110)⟩,⟨⟨(R u79 Z645 79),(R Z4916 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6210 u82 82),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2545 49),(R Z7180 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3488⟩,⟨⟨(R u15 Z768 15),(R Z5127 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6598,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2788,(R (R Z7390 u44 44) u108 108),Z2788,Z2788⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,(R Z5190 u120 120),Z952,Z952⟩,⟨(R u100 Z1799 100),(R (R Z6684 u44 44) u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u24 Z2874 24),Z7576,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4318 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1092 24),(R (R Z5440 u87 87) u120 120),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2131,(R (R Z6896 u44 44) u108 108),Z2131,Z2131⟩,⟨Z3106,(R Z7744 u110 110),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z452 65),(R Z4769 u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1305 26),Z5954,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u38 Z2366 38),Z7070,(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u127 Z3262 127)⟩,⟨⟨Z697,(R (R Z4988 u76 76) u120 120),Z697,Z697⟩,⟨Z1496,(R (R Z6332 u44 44) u108 108),Z1496,Z1496⟩,⟨(R u113 Z2623 113),(R Z7236 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3998,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z978,(R Z5261 u96 96),Z978,Z978⟩,⟨Z1897,(R Z6744 u110 110),Z1897,Z1897⟩,⟨(R u113 Z2958 113),(R (R Z7625 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z281,(R Z4504 u120 120),Z281,Z281⟩,⟨(R u24 Z1183 24),(R (R Z5500 u87 87) u120 120),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R Z2162 u44 44),Z6929,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3152 127),(R (R Z7803 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4808 u87 87),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1377,Z6030,Z1377,Z1377⟩,⟨(R Z2478 u40 40),Z7116,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u15 Z730 15),(R (R Z5051 u76 76) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u26 Z1513 26),(R (R Z6473 u44 44) u108 108),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u100 Z2683 100),(R (R Z7268 u82 82) u110 110),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4122,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5314 u87 87),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z1943 38),Z6809,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z3013 u90 90),(R (R Z7662 u44 44) u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4640 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1199 24),(R Z5728 u96 96),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2229,(R Z6988 u110 110),Z2229,Z2229⟩,⟨Z3203,(R Z7850 u110 110),Z3203,Z3203⟩⟩,⟨⟨Z579,(R Z4857 u96 96),Z579,Z579⟩,⟨Z1404,Z6146,Z1404,Z1404⟩,⟨(R u113 Z2532 113),Z7150,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3434⟩,⟨⟨(R u79 Z754 79),(R Z5077 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z6551 u44 44) u108 108),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2739 113),Z7340,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3722⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4234,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1072 u87 87),(R Z5367 u96 96),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u104 Z2065 104),Z6861,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3057 127),(R Z7693 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4722 u120 120),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u26 Z1289 26),Z5819,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2345 u110 110),(R Z7033 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z656 79),(R (R Z4922 u76 76) u87 87),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1464,(R (R (R Z6216 u44 44) u82 82) u108 108),Z1464,Z1464⟩,⟨(R u49 Z2549 49),(R Z7191 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3496⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5141 u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6612 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7412,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z965 u87 87),(R Z5205 u120 120),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R u100 Z1847 100),Z6713,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2921 49),(R Z7584 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4350 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1111,(R (R Z5457 u87 87) u96 96),Z1111,Z1111⟩,⟨Z2136,(R Z6901 u82 82),Z2136,Z2136⟩,⟨Z3115,(R (R Z7760 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z463,Z4780,Z463,Z463⟩,⟨(R u26 Z1311 26),(R Z5963 u82 82),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7096,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨Z708,(R (R Z5005 u76 76) u96 96),Z708,Z708⟩,⟨(R u26 Z1501 26),Z6414,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2634 113),(R (R Z7244 u82 82) u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4024,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z983 24),(R Z5266 u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z1919 u102 102),(R Z6751 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u26 Z2978 26),Z7630,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z290,(R Z4534 u96 96),Z290,Z290⟩,⟨(R u24 Z1187 24),(R (R Z5506 u87 87) u120 120),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2182,Z6961,Z2182,Z2182⟩,⟨(R u127 Z3163 127),(R (R Z7811 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4812 u87 87),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1388,Z6054,Z1388,Z1388⟩,⟨(R u49 Z2510 49),Z7127,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3320⟩,⟨⟨(R u15 Z737 15),(R (R Z5055 u76 76) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u26 Z1517 26),(R Z6478 u110 110),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u100 Z2693 100),(R (R (R (R Z7283 u44 44) u82 82) u108 108) u110 110),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4142,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1021 u88 88),(R Z5321 u87 87),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1990,Z6817,Z1990,Z1990⟩,⟨(R Z3017 u90 90),(R (R (R Z7678 u44 44) u108 108) u110 110),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z341 79),Z4668,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1235,(R Z5734 u96 96),Z1235,Z1235⟩,⟨(R Z2238 u108 108),Z6999,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3214⟩,⟨⟨(R Z589 u44 44),(R Z4895 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u26 Z1408 26),Z6158,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2536 113),(R (R Z7165 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3454⟩,⟨⟨(R u15 Z760 15),Z5087,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6559,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2750,Z7354,Z2750,Z2750⟩,Z3756⟩⟩,⟨⟨⟨Z179,(R Z4254 u87 87),Z179,Z179⟩,⟨(R u24 Z1077 24),(R Z5371 u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2084,(R (R Z6875 u44 44) u108 108),Z2084,Z2084⟩,⟨Z3068,(R Z7708 u110 110),Z3068,Z3068⟩⟩,⟨⟨Z406,(R Z4734 u76 76),Z406,Z406⟩,⟨(R u26 Z1293 26),(R Z5832 u120 120),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2352,(R Z7041 u82 82),Z2352,Z2352⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z660 79),(R Z4936 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1478,(R Z6226 u82 82),Z1478,Z1478⟩,⟨(R u113 Z2569 113),(R Z7216 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5146 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1752 100),(R (R Z6656 u44 44) u108 108),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2806,Z7442,Z2806,Z2806⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R Z5215 u87 87),Z970,Z970⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z6726 u44 44) u108 108),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2940 113),(R (R Z7592 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z247,(R Z4362 u87 87),Z247,Z247⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z5461 u87 87) u96 96) u120 120),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2144,(R Z6909 u82 82),Z2144,Z2144⟩,⟨(R Z3121 u108 108),Z7766,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z474,(R Z4788 u96 96),Z474,Z474⟩,⟨Z1362,Z5994,Z1362,Z1362⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7103 u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3270 63)⟩,⟨⟨Z718,(R (R Z5010 u76 76) u96 96),Z718,Z718⟩,⟨(R u26 Z1505 26),(R Z6434 u110 110),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2647,(R (R (R Z7252 u44 44) u82 82) u108 108),Z2647,Z2647⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4040 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z987 24),Z5303,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u38 Z1929 38),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2992,(R Z7639 u110 110),Z2992,Z2992⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4541 u96 96) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u24 Z1191 24),Z5628,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2186 u108 108),Z6969,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3175,(R (R Z7836 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z531 15),(R Z4838 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1393,(R (R Z6083 u44 44) u108 108),Z1393,Z1393⟩,⟨(R u49 Z2524 49),Z7134,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3351⟩,⟨⟨(R u79 Z744 79),Z5066,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1524,(R (R Z6515 u44 44) u108 108),Z1524,Z1524⟩,⟨(R u49 Z2707 49),(R (R Z7287 u82 82) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4180 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1045,(R Z5326 u87 87),Z1045,Z1045⟩,⟨(R u104 Z2006 104),(R (R Z6834 u44 44) u108 108),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3024 63),(R Z7682 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u24 Z356 24),Z4696,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1274,(R (R Z5740 u96 96) u120 120),Z1274,Z1274⟩,⟨Z2300,(R Z7012 u110 110),Z2300,Z2300⟩,(R Z3224 u110 110)⟩,⟨⟨(R u15 Z621 15),(R Z4904 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1429,(R Z6194 u82 82),Z1429,Z1429⟩,⟨Z2541,Z7170,Z2541,Z2541⟩,Z3460⟩,⟨⟨(R u15 Z764 15),(R Z5098 u87 87),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1629,(R (R Z6582 u44 44) u108 108),Z1629,Z1629⟩,⟨(R u38 Z2767 38),Z7360,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3761⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4271 u96 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1081,Z5399,Z1081,Z1081⟩,⟨Z2108,(R Z6880 u110 110),Z2108,Z2108⟩,⟨(R Z3092 u44 44),(R (R Z7724 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4748 u76 76) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1297 26),Z5849,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2358,(R Z7045 u82 82),Z2358,Z2358⟩,(R u127 Z3252 127)⟩,⟨⟨Z689,(R (R Z4949 u76 76) u120 120),Z689,Z689⟩,⟨Z1482,(R (R Z6275 u44 44) u108 108),Z1482,Z1482⟩,⟨(R u113 Z2575 113),(R (R Z7223 u82 82) u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3566⟩,⟨⟨(R u26 Z875 26),Z5174,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1786 u36 36),(R (R (R Z6675 u44 44) u108 108) u110 110),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2815 63),Z7467,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28735 ok28735)
