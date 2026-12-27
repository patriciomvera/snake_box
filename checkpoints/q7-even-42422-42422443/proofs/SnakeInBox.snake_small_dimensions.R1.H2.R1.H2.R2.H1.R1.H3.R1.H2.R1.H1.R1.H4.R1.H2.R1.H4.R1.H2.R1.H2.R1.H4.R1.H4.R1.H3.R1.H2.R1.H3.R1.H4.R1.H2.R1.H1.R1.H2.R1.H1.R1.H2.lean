import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s32174 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 8560280135584721895466) (lf 57349)) (node (lf 1515687) (lf 783709901536215064) (lf 1515687) (lf 1515687)) (node (lf 13893165199) (lf 138551887888448) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132323242088) (lf 1004418178912763974) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10268844169) (lf 89620398735384) (lf 9003074085033454960744) (lf 10268844169)) (node (lf 1089973376620322978) (lf 8855401009271242670104) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 991319) (lf 8855446079352376918102) (lf 991319) (lf 991319)) (node (lf 9150697582724241866934) (lf 801722106928054292) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161207443) (lf 13086851136) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 1080977167783411740) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 120955675074652) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056879) (lf 1098981672567603260) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280084) (lf 981863889643995152) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 136347495432244) (lf 1728707) (lf 1728707)) (node (lf 136905372803303) (lf 860290894061338662) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473695) (lf 7748542319452104507412) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597579) (lf 3285391) (lf 8707709980683172020280) (lf 1597579)) (node (lf 3959808043) (lf 927825091356950552) (lf 3959808043) (lf 3959808043)) (node (lf 131955221397648) (lf 1008926169741606976) (lf 131955221397648) (lf 131955221397648)) (node (lf 1974509) (lf 1044957723190165586) (lf 1974509) (lf 1974509))) (node (node (lf 7453250302387237781643) (lf 102265520603164) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524332597) (lf 1008901980485435420) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139091) (lf 860278797419986952) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410180968632) (lf 882795696313892900) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1237015) (lf 13422395459) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 1008901980485484590) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925315) (lf 860280997248581652) (lf 1925315) (lf 1925315)) (node (lf 2023615) (lf 1098993767195508818) (lf 2023615) (lf 2023615))) (node (node (lf 1269903) (lf 963849490866274320) (lf 1269903) (lf 1269903)) (node (lf 127008023060679) (lf 138546787221556) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 891817740988891178) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 7231889378995314442276) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 9003002001051137835064) (lf 11074117765)) (node (lf 164933992267812) (lf 9297978751853001097240) (lf 164933992267812) (lf 164933992267812)) (node (lf 680005) (lf 1117005970708299854) (lf 680005) (lf 680005)) (node (lf 16846315731) (lf 828739306377379848) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 131948912074780) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730988573316399126) (lf 109963645501468) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369947) (lf 1062954524547579912) (lf 8389369947) (lf 8389369947)) (node (lf 2072701) (lf 1098969577939697702) (lf 2072701) (lf 2072701))) (node (node (lf 1677893641) (lf 981902379597906006) (lf 1677893641) (lf 1677893641)) (node (lf 68723839311925) (lf 1008916279371497518) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906709733) (lf 990896931314827284) (lf 15906709733) (lf 15906709733)) (node (lf 17249050865) (lf 8707601874500905631764) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830161) (lf 1134986279256588304) (lf 6509830161) (lf 6509830161)) (node (lf 15638012041) (lf 1008906378532094006) (lf 15638012041) (lf 15638012041)) (node (lf 7584194637) (lf 990896933730746424) (lf 7584194637) (lf 7584194637)) (node (lf 3506497) (lf 7748479277853414228004) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 107212047908880) (lf 7453376426261984362564) (lf 13355835527)) (node (lf 1974447) (lf 1008916277895102488) (lf 1974447) (lf 1974447)) (node (lf 6241689621) (lf 981902372551442508) (lf 6241689621) (lf 6241689621)) (node (lf 138554908754148) (lf 9002677715489687502856) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731940489) (lf 123151745310772) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558581) (lf 13422395420) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553499295962) (lf 101164465774648) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224719069) (lf 846777894411141176) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269787) (lf 684626310076760080) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 100060658843700) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 882810541331480612) (lf 16040927463) (lf 16040927463)) (node (lf 3260681) (lf 8560117993903508357140) (lf 3260681) (lf 3260681))) (node (node (lf 6778429477) (lf 8265123208911926280208) (lf 6778429477) (lf 6778429477)) (node (lf 8634058124478159274122) (lf 102259682181178) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1099000917242314812) (lf 7584210991) (lf 7584210991)) (node (lf 3342667) (lf 6936741474914936373286) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 9002839868166017318962) (lf 77978150488493595035746308)) (node (lf 15637880999) (lf 900815593186639896) (lf 15637880999) (lf 15637880999)) (node (lf 8781650092016033906830) (lf 123151745384512) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200706664) (lf 1062958376529264710) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5033287691) (lf 107212584878104) (lf 5033287691) (lf 5033287691)) (node (lf 33538930286643) (lf 9150566928849641881624) (lf 33538930286643) (lf 33538930286643)) (node (lf 8120885273) (lf 9298167939321234718810) (lf 8120885273) (lf 8120885273)) (node (lf 8121131065) (lf 891794099475628052) (lf 8121131065) (lf 8121131065))) (node (node (lf 7748434236364146507923) (lf 119857706909760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 1080981565829988380) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 127558315245672) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 1044942875085570116) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270363) (lf 1134986279256293392) (lf 270363) (lf 270363)) (node (lf 109964384813188) (lf 117661166649396) (lf 109964384813188) (lf 109964384813188)) (node (lf 136905372803301) (lf 1004411579695415334) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195173) (lf 8707809040083765051412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3457393) (lf 8117450199120411656248) (lf 1089541)) (node (lf 129205167055019) (lf 1080947480969248792) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107619411) (lf 1117015860944044096) (lf 6107619411) (lf 6107619411)) (node (lf 2105585) (lf 1062972122370768988) (lf 2105585) (lf 2105585))) (node (node (lf 9664831626) (lf 13423370268) (lf 9664831626) (lf 9664831626)) (node (lf 33538661720085) (lf 4295393308) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003407855771) (lf 860290892048072712) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615675) (lf 990882087370981412) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893319) (lf 113260637044812) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026805) (lf 9150404811357684154414) (lf 35738222026805) (lf 35738222026805)) (node (lf 8929278100447367282850) (lf 860288693830090772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 1062977064804384872) (lf 2105473) (lf 2105473))) (node (node (lf 1564823) (lf 1134986279256490000) (lf 1564823) (lf 1564823)) (node (lf 7896134315035445444742) (lf 1008923970718318644) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726059) (lf 1098983323848310826) (lf 15906726059) (lf 15906726059)) (node (lf 3375413) (lf 7305712384087305895972) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 7748515319844572790844) (lf 13221798021)) (node (lf 11142112669538808283150) (lf 109961363849240) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7852499027) (lf 1008926176720978010) (lf 7852499027) (lf 7852499027)) (node (lf 7852679221) (lf 909804099670196232) (lf 7852679221) (lf 7852679221))) (node (node (lf 13892968591) (lf 95668450787374) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 1080966172666970140) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 81373256474644) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 891806194103533610) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84122774184073) (lf 1135024766928781398) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074909) (lf 927837185985052718) (lf 4094074909) (lf 4094074909)) (node (lf 16443613413) (lf 1044916484390510612) (lf 16443613413) (lf 16443613413)) (node (lf 17248952545) (lf 8117315071340380995604) (lf 17248952545) (lf 17248952545))) (node (node (lf 15100813457) (lf 981894679593959440) (lf 15100813457) (lf 15100813457)) (node (lf 58829174317131) (lf 109963377213494) (lf 58829174317131) (lf 58829174317131)) (node (lf 139104396091627) (lf 1062954527768805432) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195205) (lf 9002857874867945439268) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7305658333200028598407) (lf 927848735286345744) (lf 8707809066472044118084) (lf 7305658333200028598407)) (node (lf 32439284441139) (lf 963853888912982040) (lf 32439284441139) (lf 32439284441139)) (node (lf 5839151175) (lf 1008926169741606988) (lf 5839151175) (lf 5839151175)) (node (lf 8121147447) (lf 9002749773083725561864) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187977) (lf 1008906383028650038) (lf 1187977) (lf 1187977)) (node (lf 66524816023607) (lf 123158724870172) (lf 66524816023607) (lf 66524816023607)) (node (lf 16913244378) (lf 107764958462020) (lf 16913244378) (lf 16913244378)) (node (lf 141304224522429) (lf 945857086213472312) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6107144219) (lf 684626313297985552) (lf 6107144219) (lf 6107144219)) (node (lf 11806208975238779568160) (lf 1116992771199516724) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 909832139095752740) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 7748479269057321205780) (lf 3408145) (lf 3408145))) (node (node (lf 1368103) (lf 83566373601304) (lf 1368103) (lf 1368103)) (node (lf 59929625468997) (lf 1116994970222854202) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194319) (lf 1004418178778546244) (lf 16175194319) (lf 16175194319)) (node (lf 3408207) (lf 9002857875967457067046) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 9002857882564526833714) (lf 1335429)) (node (lf 1908901) (lf 8264925054926368129048) (lf 1908901) (lf 1908901)) (node (lf 16175079631) (lf 963883575726948416) (lf 16175079631) (lf 16175079631)) (node (lf 16175194345) (lf 1004418179181199434) (lf 16175194345) (lf 16175194345))) (node (node (lf 10403029131) (lf 981891931351760920) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834789) (lf 9298167903037351002136) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120967193) (lf 9298276029010826690656) (lf 8120967193) (lf 8120967193)) (node (lf 136905775554745) (lf 1044916486806503444) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3556974613) (lf 131952334995520) (lf 3556974613) (lf 3556974613)) (node (lf 138001394393259) (lf 1080987063388209180) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 134153237528692) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 1044943974597197894) (lf 2105567) (lf 2105567))) (node (node (lf 188431) (lf 783705505100316688) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 136352864600116) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 1044940128051331110) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260711) (lf 9003001981259928535060) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3424627) (lf 9002902921859335503928) (lf 2483200005)) (node (lf 1053937981793255562) (lf 819738699360550936) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605361377491) (lf 1135043453861691456) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 1099005865245966440) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973579) (lf 13086851100) (lf 1140973579) (lf 1140973579)) (node (lf 93091568025198314593337364) (lf 123151745187868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029609626) (lf 1004411577682149384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 765703205513674790) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 963883583041880142) (lf 14429642899) (lf 14429642899)) (node (lf 4094124085) (lf 927837185984954414) (lf 4094124085) (lf 4094124085)) (node (lf 7047258181) (lf 882810540257738772) (lf 7047258181) (lf 7047258181)) (node (lf 8658067521) (lf 6272631656766815633428) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214830105) (lf 837748699823554576) (lf 2214830105) (lf 2214830105)) (node (lf 13490512069) (lf 1117015860944044084) (lf 13490512069) (lf 13490512069)) (node (lf 16846250155) (lf 1004423675128807474) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 6936804524210208047140) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 8117459208518689669180) (lf 2617319431)) (node (lf 11745452175) (lf 981868287690801176) (lf 11745452175) (lf 11745452175)) (node (lf 7852417045) (lf 1135030264822464608) (lf 7852417045) (lf 7852417045)) (node (lf 8389566517) (lf 1062926487001071624) (lf 8389566517) (lf 8389566517))) (node (node (lf 1224996691971784712) (lf 95668450983982) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968418967) (lf 5100797980) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057741) (lf 105014501670950) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792886373586534460) (lf 1062942979943923754) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 101715631349909) (lf 1080983770423492698) (lf 101715631349909) (lf 101715631349909)) (node (lf 1548474) (lf 9298086850338686091310) (lf 1548474) (lf 1548474)) (node (lf 16443547813) (lf 1098983322371915796) (lf 16443547813) (lf 16443547813)) (node (lf 3195139) (lf 7231925398996240449556) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 927820693310636048) (lf 352291) (lf 352291)) (node (lf 99740291233316286277107722) (lf 1116992771199696950) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 131957302051044) (lf 891817742196850748) (lf 131957302051044) (lf 131957302051044)) (node (lf 3162439) (lf 9002893903664964468772) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188963496369373188) (lf 1008895936393117712) (lf 8707908145663846449220) (lf 1188963496369373188)) (node (lf 63225878437907) (lf 1116976278525280280) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116164759) (lf 1117015860944044108) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130791) (lf 9002839845076273135624) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 107214866481210) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119897) (lf 113254932774940) (lf 66524279119897) (lf 66524279119897)) (node (lf 778331) (lf 122608835199046) (lf 778331) (lf 778331)) (node (lf 139104127525053) (lf 1098979473544347704) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698111123) (lf 9150269686876188377104) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705568800) (lf 1135009369000722484) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076870068535266164902) (lf 1004423674189283364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522835) (lf 7453367392674450538516) (lf 3522835) (lf 3522835))) (node (node (lf 12282355879) (lf 83567984214040) (lf 12282355879) (lf 12282355879)) (node (lf 1695823) (lf 9298276008120105762874) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1044957722250641476) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 9003074048749571244070) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 9003056040948131495986) (lf 1335431)) (node (lf 1908921) (lf 837753097467363352) (lf 1908921) (lf 1908921)) (node (lf 15101141137) (lf 1008923970718318656) (lf 15101141137) (lf 15101141137)) (node (lf 16175177961) (lf 1062972121162809418) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624270987) (lf 1116982327987077144) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 95661001654300) (lf 64324987412517) (lf 64324987412517)) (node (lf 104575551798932480008470554) (lf 76974941528072) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445854497302812360888) (lf 765702106002047012) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10201768082) (lf 138549404860480) (lf 10201768082) (lf 10201768082)) (node (lf 138001260109979) (lf 1135043453861691420) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 738671709124853780) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 1044946173620453450) (lf 2056415) (lf 2056415))) (node (node (lf 1319055) (lf 79169132593168) (lf 1319055) (lf 1319055)) (node (lf 12027736550504384708614) (lf 119852807847988) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150666052579048063176) (lf 860285396771553322) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391789) (lf 6936723459416915230756) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 8707809059874974351416) (lf 10000343173)) (node (lf 7315218469) (lf 7896026202248525037592) (lf 7315218469) (lf 7315218469)) (node (lf 1089988771729391762) (lf 123158724870220) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 666609719791747080) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 119859854393372) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 100059853537308) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555817037) (lf 1004423672310235144) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846315707) (lf 882796795825520678) (lf 16846315707) (lf 16846315707))) (node (node (lf 7896026202252887867526) (lf 1080977173353726030) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107771) (lf 109962840342574) (lf 8389107771) (lf 8389107771)) (node (lf 7315693605) (lf 909808494965243924) (lf 7315693605) (lf 7315693605)) (node (lf 8657969249) (lf 7231862348601457147924) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214797329) (lf 927820693310537744) (lf 2214797329) (lf 2214797329)) (node (lf 13490512009) (lf 1135043453861691444) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930667) (lf 1098983324385181746) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375425) (lf 8707691955289546227748) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 89619861569552) (lf 9003002003250161090620) (lf 10134560903)) (node (lf 96218744414351) (lf 1134990677303099416) (lf 96218744414351) (lf 96218744414351)) (node (lf 958533) (lf 963883575726948428) (lf 958533) (lf 958533)) (node (lf 1135043461982863588) (lf 6936642379230459625480) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 149535729000456) (lf 102265520603188) (lf 149535729000456) (lf 149535729000456)) (node (lf 9076653869361651925142) (lf 123151745286172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241755165) (lf 93467884380202) (lf 6241755165) (lf 6241755165)) (node (lf 139105067180253) (lf 882803392895287346) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 828750302635278484) (lf 1117015865977405536) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2064573) (lf 9298167915131978907694) (lf 2064573) (lf 2064573)) (node (lf 7047274567) (lf 860280998322323492) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 9002812830075578630164) (lf 3318163) (lf 3318163))) (node (node (lf 1400995) (lf 1134986279256686608) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 9150593966940080570422) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 1044940129527726140) (lf 1957999) (lf 1957999)) (node (lf 3342663) (lf 9003001990056021557284) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10268778631) (lf 1135014318145765392) (lf 9002956972751445442630) (lf 10268778631)) (node (lf 92487031319405306755432466) (lf 8855364980474223640600) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951382) (lf 1135043453861691468) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880247) (lf 9002893888271801679880) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 13423370304) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297241) (lf 131948912148508) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827035) (lf 115461539856466) (lf 1827035) (lf 1827035)) (node (lf 9445872513899808129212) (lf 945859285236727868) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 981886983751221386) (lf 79169132396560) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 680003) (lf 117653516058676) (lf 680003) (lf 680003)) (node (lf 1621357445551800420) (lf 1062972118612672548) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3473693) (lf 8707745989688981749780) (lf 3473693) (lf 3473693))) (node (node (lf 15503646887) (lf 1008889885857382424) (lf 15503646887) (lf 15503646887)) (node (lf 13893198023) (lf 119860189937728) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 1099000917779185732) (lf 1974385) (lf 1974385)) (node (lf 3359067) (lf 8707691958588081111082) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 6936804531906789441586) (lf 286725)) (node (lf 1368201) (lf 6715398552731947221016) (lf 1368201) (lf 1368201)) (node (lf 16040714383) (lf 113254932774976) (lf 16040714383) (lf 16040714383)) (node (lf 1657386792662171752) (lf 1004423676470984774) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13490069641) (lf 109962102767640) (lf 13490069641) (lf 13490069641)) (node (lf 1089971177395601554) (lf 9150548914451132366872) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 712729) (lf 9150593984532266614870) (lf 712729) (lf 712729)) (node (lf 2039929) (lf 828743704692326420) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 113260637044800) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665770) (lf 1117005965339246620) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248821469) (lf 122610311594076) (lf 17248821469) (lf 17248821469)) (node (lf 1007735) (lf 909834886264209476) (lf 1007735) (lf 1007735))) (node (node (lf 10478164998020239958042) (lf 1008885487810871312) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1613893) (lf 138546787123252) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 882810541465698342) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490079) (lf 8117477200926966628372) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3375473) (lf 9002857885863061717048) (lf 1335443)) (node (lf 3154468875) (lf 963853888912785432) (lf 3154468875) (lf 3154468875)) (node (lf 131956429406352) (lf 1117012562409111616) (lf 131956429406352) (lf 131956429406352)) (node (lf 17248952553) (lf 1062972121699680338) (lf 17248952553) (lf 17248952553))) (node (node (lf 79174300680324) (lf 107214866432028) (lf 79174300680324) (lf 79174300680324)) (node (lf 31339638464533) (lf 1080959575597105180) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439131) (lf 1004393985495842824) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 891802895568650276) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 117661167542358) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150619963546) (lf 1116988373152989230) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925283) (lf 765693306889125908) (lf 1925283) (lf 1925283)) (node (lf 1958111) (lf 1044956069225103452) (lf 1958111) (lf 1958111))) (node (node (lf 1564827) (lf 981863889644191760) (lf 1564827) (lf 1564827)) (node (lf 118210990497927) (lf 981897974504865844) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 1004423674591936554) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 6789203550022498926628) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 8707908139066776682552) (lf 13221601413)) (node (lf 164933992415274) (lf 837753098675372056) (lf 164933992415274) (lf 164933992415274)) (node (lf 958547) (lf 1008923977697722454) (lf 958547) (lf 958547)) (node (lf 16846315699) (lf 846753704886894600) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 136352529055772) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 102259682131996) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 1062972116733624328) (lf 6241869853) (lf 6241869853)) (node (lf 68727329366109) (lf 828755799320231978) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3825410069) (lf 1008923977362178134) (lf 3825410069) (lf 3825410069)) (node (lf 4362575901) (lf 1080973873409556526) (lf 4362575901) (lf 4362575901)) (node (lf 16443580645) (lf 990873288258060308) (lf 16443580645) (lf 16443580645)) (node (lf 17249050849) (lf 9002749779680795328532) (lf 17249050849) (lf 17249050849))) (node (node (lf 6510092321) (lf 109960827076624) (lf 6510092321) (lf 6510092321)) (node (lf 1044945627757707400) (lf 1080963973643763766) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8389501029) (lf 1004423675531460664) (lf 8389501029) (lf 8389501029)) (node (lf 3522881) (lf 8117414159328276348964) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 109962102702096) (lf 7748542345840383574084) (lf 11208417415)) (node (lf 1974417) (lf 1080973871933161496) (lf 1974417) (lf 1974417)) (node (lf 7852498965) (lf 1008923970718318668) (lf 7852498965) (lf 7852498965)) (node (lf 138555110105316) (lf 6567779555349635563528) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10805715085) (lf 131952334995508) (lf 10805715085) (lf 10805715085)) (node (lf 31339772813337) (lf 113263120072732) (lf 31339772813337) (lf 31339772813337)) (node (lf 15034196186) (lf 122607895674936) (lf 15034196186) (lf 15034196186)) (node (lf 141304224719037) (lf 882806691430170680) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1946378259) (lf 684626311687372816) (lf 1946378259) (lf 1946378259)) (node (lf 1564859) (lf 963870381587218484) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 1004410480049553444) (lf 16577798375) (lf 16577798375)) (node (lf 3293449) (lf 8707691946493453205524) (lf 3293449) (lf 3293449))) (node (node (lf 10773348927598900822020) (lf 9150593946049359642640) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 51132458688581) (lf 981886979388473402) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449731119) (lf 891820491177246788) (lf 7449731119) (lf 7449731119)) (node (lf 3391821) (lf 6936777503711955402790) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 7231970451485188653106) (lf 1106053)) (node (lf 15637733513) (lf 783709903146827800) (lf 15637733513) (lf 15637733513)) (node (lf 15101190345) (lf 131948912148544) (lf 15101190345) (lf 15101190345)) (node (lf 132507192107241) (lf 1062972120894373958) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5033385995) (lf 927848735823216664) (lf 5033385995) (lf 5033385995)) (node (lf 31339638579237) (lf 9298140881439586730008) (lf 31339638579237) (lf 31339638579237)) (node (lf 991329) (lf 9298276025712291807322) (lf 991329) (lf 991329)) (node (lf 8121032761) (lf 909808497985142804) (lf 8121032761) (lf 8121032761))) (node (node (lf 1220629) (lf 119859854393408) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 1008926169741606940) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 129755191017580) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 1062957273595084868) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 783705503489703952) (lf 270351) (lf 270351)) (node (lf 1026930679425286276) (lf 119860189937716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 945860936248999974) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309861) (lf 9002956945263654748180) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 8707746009480191049784) (lf 1409359877)) (node (lf 129205167022219) (lf 1116976278525083672) (lf 129205167022219) (lf 129205167022219)) (node (lf 7718264915) (lf 1135030259721961536) (lf 7718264915) (lf 7718264915)) (node (lf 1990771) (lf 1098999268176199772) (lf 1990771) (lf 1990771))) (node (node (lf 9463480452) (lf 5100560412) (lf 9463480452) (lf 9463480452)) (node (lf 64325524299813) (lf 13422198812) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956933029675210) (lf 882810539452432392) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332411) (lf 1044925282899525668) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282175639) (lf 117660831105100) (lf 12282175639) (lf 12282175639)) (node (lf 4362575931) (lf 837765192497971246) (lf 4362575931) (lf 4362575931)) (node (lf 1876069) (lf 1004403881905946644) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 1099005861823414376) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826967) (lf 819734301314039824) (lf 1826967) (lf 1826967)) (node (lf 8486430125394151096454) (lf 1008926169741606964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 860288695843356722) (lf 16040943819) (lf 16040943819)) (node (lf 3424565) (lf 8560090981101837107236) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 8117450201319434911804) (lf 7231862348606289805445)) (node (lf 11142328850567594852366) (lf 83567984508952) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241804309) (lf 1080983770759037018) (lf 6241804309) (lf 6241804309)) (node (lf 8389599349) (lf 945832896689225736) (lf 8389599349) (lf 8389599349))) (node (node (lf 7600842263877932630150) (lf 95668450885678) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669463) (lf 1116994970222805020) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321741) (lf 122605479755796) (lf 6510321741) (lf 6510321741)) (node (lf 114852675792889672658419772) (lf 909820592613048362) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 101715094462613) (lf 1008926174237950042) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107765) (lf 1008901980485681198) (lf 8389107765) (lf 8389107765)) (node (lf 15906676933) (lf 1044957719029415956) (lf 15906676933) (lf 15906676933)) (node (lf 1157563659344281824) (lf 8707628896098669903892) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 123156108083344) (lf 1008916277358231568) (lf 123156108083344) (lf 123156108083344)) (node (lf 43435877294091) (lf 1117002670965456950) (lf 43435877294091) (lf 43435877294091)) (node (lf 139104396091621) (lf 1098983324787834936) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227973) (lf 7748515306650433257508) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 963877532305375248) (lf 9002956971651933814852) (lf 1122313)) (node (lf 30240126951443) (lf 981868287690899480) (lf 30240126951443) (lf 30240126951443)) (node (lf 103367511432038389123694614) (lf 1117012562409111628) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986896951) (lf 9002812823478508863496) (lf 7986896951) (lf 7986896951))) (node (node (lf 1319057) (lf 1116992774085738550) (lf 1319057) (lf 1319057)) (node (lf 66524279136281) (lf 131954818023452) (lf 66524279136281) (lf 66524279136281)) (node (lf 16913268957) (lf 107761535541316) (lf 16913268957) (lf 16913268957)) (node (lf 139104664527069) (lf 990893082487259192) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959644179) (lf 7895891089861657165840) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705601592) (lf 102258876825652) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 945860936114782244) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 8560136008302017871892) (lf 3457297) (lf 3457297))) (node (node (lf 10847144912193109418018) (lf 819738698689249304) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1495245658989871172) (lf 1135009369000771642) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 16175194287) (lf 990899682979577924) (lf 16175194287) (lf 16175194287)) (node (lf 3457359) (lf 8560172046994641551398) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 9002893911361545863218) (lf 1597573)) (node (lf 15637880997) (lf 9150368770466037219352) (lf 15637880997) (lf 15637880997)) (node (lf 15101190289) (lf 1008919572671742016) (lf 15101190289) (lf 15101190289)) (node (lf 16175194345) (lf 1004423676739420234) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476770955) (lf 1008895936929988632) (lf 11476770955) (lf 11476770955)) (node (lf 33538661834773) (lf 9150666008041444212760) (lf 33538661834773) (lf 33538661834773)) (node (lf 1549304248956272664) (lf 9298276037806919712880) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 141303956283625) (lf 1062930885316018196) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3557007381) (lf 131954482479168) (lf 3557007381) (lf 3557007381)) (node (lf 138001394393243) (lf 1117015860944044060) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990885) (lf 134149814779999) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 1062958373106712646) (lf 2105535) (lf 2105535))) (node (node (lf 86441664369572614215221262) (lf 8264925050528321617936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504854511682) (lf 138551887888436) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712081641) (lf 1062954526560845862) (lf 16712081641) (lf 16712081641)) (node (lf 3309863) (lf 9003056024455457079316) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3277173) (lf 8117477220718175928376) (lf 4630683653)) (node (lf 1053944578863022218) (lf 900819991233216536) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410953375891) (lf 113263120072780) (lf 120410953375891) (lf 120410953375891)) (node (lf 111830139851395719213236274) (lf 1099005867393450088) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1140973575) (lf 113262784528412) (lf 1140973575) (lf 1140973575)) (node (lf 93091568025198314593222676) (lf 131948911951900) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9224371956382669815962) (lf 909832137216704520) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 801732002532704294) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159239) (lf 981897979403911246) (lf 12282159239) (lf 12282159239)) (node (lf 33539064504349) (lf 1008901980485582894) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258149) (lf 1004410478975811604) (lf 7047258149) (lf 7047258149)) (node (lf 8658034801) (lf 6567779561946705330196) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830097) (lf 8264979093723850162192) (lf 2214830097) (lf 2214830097)) (node (lf 128106595147973) (lf 1135030259721961524) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 1044940128856637490) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 7231952429390097743908) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3408255) (lf 8707755018878469062716) (lf 4764803079)) (node (lf 16040452267) (lf 1008889885857677336) (lf 16040452267) (lf 16040452267)) (node (lf 761925) (lf 1117024662405972080) (lf 761925) (lf 761925)) (node (lf 112434676557187077582389300) (lf 1098955284020101128) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 149534722342920) (lf 927848737299611694) (lf 149534722342920) (lf 149534722342920)) (node (lf 135801968320663) (lf 113254932676636) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555702301) (lf 91268861124646) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067245805) (lf 1098971776962953258) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 101715094446217) (lf 1117012567442522202) (lf 101715094446217) (lf 101715094446217)) (node (lf 16912982202) (lf 8265105211006091182126) (lf 16912982202) (lf 16912982202)) (node (lf 15369543845) (lf 1099000914557960212) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 7305712375291212873748) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 963849490866470928) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 9150512902146787754038) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554573168874) (lf 945860937725395004) (lf 138554573168874) (lf 138554573168874)) (node (lf 3211591) (lf 9002902910864219226148) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188963496839159814) (lf 1080953530431176720) (lf 9003056050843736145988) (lf 1188963496839159814)) (node (lf 92484965266054652776169490) (lf 1134990677303197720) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804116066455) (lf 1135030259721961548) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 8117414143935113560072) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422773267) (lf 1008908582051905594) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023577) (lf 117653516156956) (lf 66524816023577) (lf 66524816023577)) (node (lf 778327) (lf 111063493345354) (lf 778327) (lf 778327)) (node (lf 9445872513900345131228) (lf 882808890453426236) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627467) (lf 9297843639466133225488) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 13422297140) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 1044940127917113380) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 7748515297854340235284) (lf 3424537) (lf 3424537))) (node (node (lf 11745419399) (lf 927825091356753944) (lf 11745419399) (lf 11745419399)) (node (lf 12322848423038629232654) (lf 13422395456) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040911023) (lf 1062957277017636932) (lf 16040911023) (lf 16040911023)) (node (lf 3178841) (lf 6936777505910978658346) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 7231970454783723536440) (lf 1597575)) (node (lf 1908873) (lf 83567179104280) (lf 1908873) (lf 1908873)) (node (lf 16174882961) (lf 1080981565829988416) (lf 16174882961) (lf 16174882961)) (node (lf 16175177961) (lf 1099000918181838922) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476885643) (lf 1116999920173121560) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412501) (lf 95661806960668) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608357357961242) (lf 122604942852104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284664) (lf 801730903021076516) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 83572884127876) (lf 138551552344128) (lf 83572884127876) (lf 83572884127876)) (node (lf 138001260044443) (lf 837765192095268910) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 1004392886789505044) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 1062960572129968202) (lf 2056383) (lf 2056383))) (node (node (lf 1564833) (lf 109960826880016) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 123151745384500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 860288695306485802) (lf 1925227) (lf 1925227)) (node (lf 3457325) (lf 9002758795676143108132) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074084997) (lf 3539321) (lf 9002956965054864048184) (lf 11074084997)) (node (lf 7315365931) (lf 8264961083723387158552) (lf 7315365931) (lf 7315365931)) (node (lf 1089990970752647314) (lf 131954818023500) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 738667313829806088) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 123156241842204) (lf 9731956875) (lf 9731956875)) (node (lf 93694038668630720082395158) (lf 100060658843676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057755) (lf 1044940126038065160) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 909818393589792806) (lf 16846250203) (lf 16846250203))) (node (node (lf 1253401) (lf 1117005970372755534) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 927851486078681134) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 1004413777510744084) (lf 7852564549) (lf 7852564549)) (node (lf 8657969217) (lf 7305649324896429572116) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346521) (lf 981863889644290064) (lf 4362346521) (lf 4362346521)) (node (lf 15638012101) (lf 109963377115190) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930661) (lf 882810542673657912) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408193) (lf 9002839860469435924516) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 89619861766160) (lf 8707908141265799938108) (lf 11208302727)) (node (lf 131403384971407) (lf 109961363947544) (lf 131403384971407) (lf 131403384971407)) (node (lf 565269) (lf 1008919572671742028) (lf 565269) (lf 565269)) (node (lf 1135043461982863588) (lf 7231790284410349322248) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956877) (lf 10939269172) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651826838) (lf 131948912050204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 105015306977330) (lf 8389369885) (lf 8389369885)) (node (lf 139105067180221) (lf 990889783952375858) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 828746454143238280) (lf 1135030264486920288) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 532543) (lf 837769590141796404) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 860285396368900132) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 6936804515414115024916) (lf 3326211) (lf 3326211))) (node (node (lf 1466531) (lf 8265069165716397735952) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 9150666024534118629430) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211051) (lf 1062954528037240892) (lf 7584211051) (lf 7584211051)) (node (lf 3162443) (lf 8707908128071660404772) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13490004103) (lf 83565232750616) (lf 8707809069770579001418) (lf 13490004103)) (node (lf 102816619585683) (lf 9150512885654113337368) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553853078) (lf 9150593980134220103758) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781975) (lf 738671712144752660) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 5100797987) (lf 12013707411) (lf 12013707411)) (node (lf 16711622809) (lf 136347495530524) (lf 16711622809) (lf 16711622809)) (node (lf 1827031) (lf 115458116935762) (lf 1827031) (lf 1827031)) (node (lf 9335178535360133824700) (lf 990895281510514748) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51131384569877) (lf 109960826683408) (lf 51131384569877) (lf 51131384569877)) (node (lf 1614019) (lf 119852807749684) (lf 1614019) (lf 1614019)) (node (lf 1621361843598311524) (lf 1098983323445657636) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490077) (lf 9002893894868871446548) (lf 3490077) (lf 3490077))) (node (node (lf 8486322024707295297670) (lf 1080947480969052184) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 123158724870208) (lf 16040714443) (lf 16040714443)) (node (lf 62129856946281) (lf 909835989198389318) (lf 62129856946281) (lf 62129856946281)) (node (lf 3391835) (lf 7231970447087142141994) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 8560118010396182773810) (lf 548869)) (node (lf 1908903) (lf 6862972505321892069400) (lf 1908903) (lf 1908903)) (node (lf 131405532717255) (lf 117653516156992) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200723052) (lf 1044943978019749958) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13490135177) (lf 109964250251288) (lf 13490135177) (lf 13490135177)) (node (lf 1089973376418857106) (lf 8265123213309972791320) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120967255) (lf 9150666042126304673878) (lf 8120967255) (lf 8120967255)) (node (lf 8121131113) (lf 846758103201841172) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161240211) (lf 113262784528448) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 981902372551442460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304993) (lf 127556167762024) (lf 15101304993) (lf 15101304993)) (node (lf 1007727) (lf 945863683283238980) (lf 1007727) (lf 1007727))) (node (node (lf 10478164998020038606868) (lf 1080943082922541072) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11953940561512599404548) (lf 13422395444) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712016103) (lf 1004410480183771174) (lf 16712016103) (lf 16712016103)) (node (lf 3522847) (lf 8707773011286746021908) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3408241) (lf 7453367412465659838520) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 981868287690702872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131956429357200) (lf 1135026961187029056) (lf 131956429357200) (lf 131956429357200)) (node (lf 17248952553) (lf 1099000918718709842) (lf 17248952553) (lf 17248952553))) (node (node (lf 79174300680324) (lf 10939269148) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325255864357) (lf 100059182432284) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003542139083) (lf 860280996443275272) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615731) (lf 909817294078165028) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838921751) (lf 131954818441328) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 6863008546213539004462) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 1004396185324437524) (lf 1990851) (lf 1990851)) (node (lf 1958079) (lf 1062970467734618204) (lf 1958079) (lf 1958079))) (node (node (lf 1826971) (lf 1008885487811067920) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 1008919572671742004) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 1044940128319766570) (lf 16846266603) (lf 16846266603)) (node (lf 3277107) (lf 6936777502612443775012) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 9003056044246666379320) (lf 11074183301)) (node (lf 1433647) (lf 8264979098121896673304) (lf 1433647) (lf 1433647)) (node (lf 679957) (lf 1080981571735781462) (lf 679957) (lf 679957)) (node (lf 16309182643) (lf 882782501905924104) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 138549404860444) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957911) (lf 927843783054671900) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605901) (lf 1098983321566609416) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366077) (lf 846770197829746730) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3825410057) (lf 1080981571400237142) (lf 3825410057) (lf 3825410057)) (node (lf 8389140541) (lf 1117002670428586030) (lf 8389140541) (lf 8389140541)) (node (lf 15638241477) (lf 1004423673115541524) (lf 15638241477) (lf 15638241477)) (node (lf 17249018097) (lf 6567788569145960087572) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805780625) (lf 927851484065415184) (lf 10805780625) (lf 10805780625)) (node (lf 1663051) (lf 1116992771199598646) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 1044940129259290680) (lf 8389501005) (lf 8389501005)) (node (lf 3547567) (lf 8560136017098110894116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 89619861962768) (lf 8117513256112264724548) (lf 13355901063)) (node (lf 16107552912) (lf 1117002668952191000) (lf 16107552912) (lf 16107552912)) (node (lf 7852302357) (lf 1080981565829988428) (lf 7852302357) (lf 7852302357)) (node (lf 2023543) (lf 6936714436824497684488) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 138549404860468) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136309) (lf 117661166649372) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553499295962) (lf 105015978065980) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224653533) (lf 891813890684928056) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1946378251) (lf 6715299469142098378768) (lf 1946378251) (lf 1946378251)) (node (lf 1564855) (lf 1008906378532012084) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 891817740586237988) (lf 15638257863) (lf 15638257863)) (node (lf 3326217) (lf 9002839851673342902292) (lf 3326217) (lf 3326217))) (node (node (lf 15369281669) (lf 9298167898639304491024) (lf 15369281669) (lf 15369281669)) (node (lf 59928551710789) (lf 1008908577555349562) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194347) (lf 1004411581708681284) (lf 16175194347) (lf 16175194347)) (node (lf 3457357) (lf 6936804525309719674918) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 8117414167024857743410) (lf 1138821)) (node (lf 1515685) (lf 7600842268271616311320) (lf 1515685) (lf 1515685)) (node (lf 16174932169) (lf 136347495530560) (lf 16174932169) (lf 16174932169)) (node (lf 16175194349) (lf 1098987173548294214) (lf 16175194349) (lf 16175194349))) (node (node (lf 5033517067) (lf 963859940656201752) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579221) (lf 8855446045267516456984) (lf 31339638579221) (lf 31339638579221)) (node (lf 794649) (lf 9150666047623862812768) (lf 794649) (lf 794649)) (node (lf 113643749955258445950943288) (lf 945837295004172308) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 29139004497941) (lf 123156241842240) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001394393267) (lf 1080983764853276700) (lf 138001394393267) (lf 138001394393267)) (node (lf 106994141370981130044981282) (lf 129751768203359) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 1098986070614114372) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 783705504295010320) (lf 221207) (lf 221207)) (node (lf 1026930679425286276) (lf 123158724870196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712016101) (lf 1004418176765280294) (lf 16712016101) (lf 16712016101)) (node (lf 3326245) (lf 8560280123490093989908) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 9002893914660080746552) (lf 2483101701)) (node (lf 837765199679471754) (lf 1134990677303001112) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6107586579) (lf 1117024657037197376) (lf 6107586579) (lf 6107586579)) (node (lf 7852679251) (lf 1099000919389798492) (lf 7852679251) (lf 7852679251))) (node (node (lf 9664831620) (lf 10939367452) (lf 9664831620) (lf 9664831620)) (node (lf 64325524299797) (lf 5100699676) (lf 64325524299797) (lf 64325524299797)) (node (lf 8191345281055680184474) (lf 1004410478170505224) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 1062939681409040420) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429659287) (lf 131952334995532) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026781) (lf 109962840244270) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 860290892853379092) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 1099008060846669932) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564815) (lf 8264961079325340647440) (lf 1564815) (lf 1564815)) (node (lf 8486466154191170060422) (lf 1117012562409111604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 860290894866645042) (lf 16040943787) (lf 16040943787)) (node (lf 3359031) (lf 8707664933691781955620) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3539325) (lf 8707746011679214305340) (lf 1105927)) (node (lf 11142328850567594819598) (lf 927825091357048856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852417093) (lf 1080987069293920352) (lf 7852417093) (lf 7852417093)) (node (lf 68727597867061) (lf 990868892963012616) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187857) (lf 107214061174830) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 1135009369000722460) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402717) (lf 105014367453220) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658288700) (lf 990885385905864746) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101715094462601) (lf 1008926176385433690) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723570810909) (lf 8265069182209072152622) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906676901) (lf 1062930883168428052) (lf 15906676901) (lf 15906676901)) (node (lf 3162371) (lf 6789203541226405904404) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 1080973871396290576) (lf 303139) (lf 303139)) (node (lf 58829979623499) (lf 1135017069474971702) (lf 58829979623499) (lf 58829979623499)) (node (lf 1135039063399416036) (lf 1099000916973879352) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293509) (lf 8560172045895129923620) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13745036271621) (lf 981874338628845584) (lf 8560280149878373056580) (lf 13745036271621)) (node (lf 63225610018867) (lf 1008889885857775640) (lf 63225610018867) (lf 63225610018867)) (node (lf 135804116164807) (lf 1135026961187029068) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 6936804508817045258248) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 1135007172595253302) (lf 1204243) (lf 1204243)) (node (lf 35737953542169) (lf 136352864600092) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826911) (lf 122608700981316) (lf 1826911) (lf 1826911)) (node (lf 139104664527037) (lf 1044936278015803448) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6107389979) (lf 8264825971336519286800) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 109963645501492) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 1004418176631062564) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 8707709960891962720276) (lf 3490065) (lf 3490065))) (node (node (lf 10847144907794593103878) (lf 83567178907672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495254456089550922) (lf 109963645648954) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 16040943823) (lf 1004423676336767044) (lf 16040943823) (lf 16040943823)) (node (lf 3490127) (lf 9002893904764476096550) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 9002902918560800620594) (lf 1138823)) (node (lf 15637717129) (lf 9297942723055982067736) (lf 15637717129) (lf 15637717129)) (node (lf 16174932113) (lf 1117005965339246656) (lf 16174932113) (lf 16174932113)) (node (lf 1974511) (lf 1044946177043005514) (lf 1974511) (lf 1974511))) (node (node (lf 13624254603) (lf 1008913529116033048) (lf 13624254603) (lf 13624254603)) (node (lf 64325524299827) (lf 9298239960631389061144) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 122610311200831) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 1098959682335047700) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 83572884127876) (lf 136350381572160) (lf 83572884127876) (lf 83572884127876)) (node (lf 102816351084699) (lf 1135030259721961500) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 134155385012340) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 945866981818122314) (lf 2056439) (lf 2056439))) (node (node (lf 1319067) (lf 819734300642934800) (lf 1319067) (lf 1319067)) (node (lf 12027664488512300269574) (lf 113254932774964) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145161) (lf 1098983323579875366) (lf 16175145161) (lf 16175145161)) (node (lf 3162411) (lf 9003074038853966594068) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 8707773031077955321912) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 819738700165857304) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970954113218) (lf 117661166649420) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 1099008064269221996) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 117660831105052) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 136347495333916) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1004413776705437704) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 828753600296976422) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 1008919577168183374) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860085) (lf 1116988373153087534) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852630117) (lf 891794096455729172) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 6789140490831622602772) (lf 8658034785) (lf 8658034785))) (node (node (lf 4362346525) (lf 109960826978320) (lf 4362346525) (lf 4362346525)) (node (lf 110514274869385) (lf 1117024657037197364) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 1044957721042681906) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506491) (lf 7453313358275015016484) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4765048839) (lf 3473791) (lf 9002956967253887303740) (lf 4765048839)) (node (lf 11745419407) (lf 1080947480969347096) (lf 11745419407) (lf 11745419407)) (node (lf 958557) (lf 1135039060915486832) (lf 958557) (lf 958557)) (node (lf 139104933028083) (lf 6051198663690790535176) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 149535729000462) (lf 981891932828155950) (lf 149535729000462) (lf 149535729000462)) (node (lf 7010591510958326464662) (lf 117653516058652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 122606687715366) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245789) (lf 828760197366743090) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6789122479188201341064) (lf 1135026963804553306) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16912982202) (lf 9150548926545760272430) (lf 16912982202) (lf 16912982202)) (node (lf 9003074085041038983332) (lf 860278799299035172) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3285391) (lf 8560090972305744085012) (lf 3285391) (lf 3285391))) (node (node (lf 1351843) (lf 1008885487811264528) (lf 1351843) (lf 1351843)) (node (lf 129207314800843) (lf 9150548930943806783542) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554371817700) (lf 990896933999181884) (lf 138554371817700) (lf 138554371817700)) (node (lf 3227975) (lf 9002956954059747770404) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188963496839159812) (lf 1080971122617221136) (lf 9003074065242245660740) (lf 1188963496839159812)) (node (lf 92487031319406406334308386) (lf 7896134288639582126104) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1108007568553951430) (lf 1117024657037197388) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130743) (lf 8707709954294892953608) (lf 16712130743) (lf 16712130743))) (node (node (lf 82814444134824463330082835) (lf 1135009371618508858) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12416639129) (lf 119852807847964) (lf 12416639129) (lf 12416639129)) (node (lf 778319) (lf 111060070424650) (lf 778319) (lf 778319)) (node (lf 9445872513900345131196) (lf 891816089708183612) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698111115) (lf 783705503086903312) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 5100798004) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 1044957720103157796) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375389) (lf 8117450179329202356244) (lf 3375389) (lf 3375389))) (node (node (lf 15503581351) (lf 963853888912588824) (lf 15503581351) (lf 15503581351)) (node (lf 12322920488879339945998) (lf 113263120072768) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040714415) (lf 1062972120760156228) (lf 16040714415) (lf 16040714415)) (node (lf 3277145) (lf 6936804527508742930474) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 8117414170323392626744) (lf 1204363)) (node (lf 1044936279761125512) (lf 109961363750936) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 131956429406408) (lf 1117010363385823296) (lf 131956429406408) (lf 131956429406408)) (node (lf 17248952557) (lf 1004423677276291154) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624369291) (lf 1134996726496591896) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286629) (lf 109962840096796) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825608357357895706) (lf 666607518017028104) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1121531563521933496) (lf 828752500785348644) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10000416900) (lf 13422395427) (lf 10000416900) (lf 10000416900)) (node (lf 7010609527555859234970) (lf 95661807009838) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 860278798225293332) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 1098989369148997706) (lf 2023663) (lf 2023663))) (node (node (lf 1826977) (lf 79169937899536) (lf 1826977) (lf 1826977)) (node (lf 118211393167559) (lf 131948912148532) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 860290894329774122) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 6789167521225479897124) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 8560280143281303289912) (lf 13221568645)) (node (lf 7315365925) (lf 8855256894083166552088) (lf 7315365925) (lf 7315365925)) (node (lf 8929206034056095482002) (lf 136352864600140) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 765688911594078216) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 123158389325852) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 1116992771199516700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 1044909887320743944) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 1044926382411153446) (lf 16846250171) (lf 16846250171))) (node (node (lf 13745439023113) (lf 1135020366734786638) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575925) (lf 963880283097710638) (lf 4362575925) (lf 4362575925)) (node (lf 7852564517) (lf 945837291984273428) (lf 7852564517) (lf 7852564517)) (node (lf 8657838145) (lf 7748371182666264117268) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830169) (lf 1008885487811166224) (lf 6509830169) (lf 6509830169)) (node (lf 13490495625) (lf 100060658925622) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930637) (lf 945860937456959544) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440961) (lf 7231970443788607258660) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355786375) (lf 837759150552727568) (lf 9003056046445689634876) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 927851484602286104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 958485) (lf 1117005965339246668) (lf 958485) (lf 958485)) (node (lf 138555110105330) (lf 7748299118475156291592) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 9731956873) (lf 123151745187875) (lf 9731956873) (lf 9731956873)) (node (lf 9076653868811560468630) (lf 136347495432220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718491165) (lf 122607493021746) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067049149) (lf 1044932979480920114) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 828750302635278472) (lf 1135039058432458864) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516155) (lf 100059853537332) (lf 516155) (lf 516155)) (node (lf 7986798631) (lf 860288694903832612) (lf 7986798631) (lf 7986798631)) (node (lf 3178761) (lf 7231952420594004721684) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 8265105194513416765456) (lf 1351717) (lf 1351717)) (node (lf 1053955576127045770) (lf 9298276005921082507318) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211047) (lf 1062972120223285308) (lf 7584211047) (lf 7584211047)) (node (lf 3244363) (lf 9003056033251550101540) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10268778629) (lf 107212584484888) (lf 9003002015344788996178) (lf 10268778629)) (node (lf 133603213631667) (lf 8043744270026546003992) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 9150666037728258162766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 747678911399510036) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 10939367488) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475160) (lf 138546787221532) (lf 136351858475160) (lf 136351858475160)) (node (lf 1827023) (lf 122609640505426) (lf 1827023) (lf 1827023)) (node (lf 9445872510601273245884) (lf 1044938477039059004) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10478020867438799962132) (lf 79169937702928) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1630403) (lf 123151745286196) (lf 1630403) (lf 1630403)) (node (lf 1621361844068098150) (lf 860285396503117862) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3522845) (lf 7748524305053594992660) (lf 3522845) (lf 3522845))) (node (node (lf 1368229) (lf 1116976278524887064) (lf 1368229) (lf 1368229)) (node (lf 13893197967) (lf 131954818023488) (lf 13893197967) (lf 13893197967)) (node (lf 70926084186217) (lf 1004413780866187334) (lf 70926084186217) (lf 70926084186217)) (node (lf 3490139) (lf 9002857878166480322602) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155655) (lf 3473761) (lf 8707691962986127622194) (lf 155655)) (node (lf 12416508041) (lf 783709902341521432) (lf 12416508041) (lf 12416508041)) (node (lf 131405532717199) (lf 119852807848000) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657395039200723048) (lf 1044957722384859206) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7379382255801213173892) (lf 89620398833688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8929061901273685835922) (lf 8855419023669752184856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510272537) (lf 9150593986731289870426) (lf 6510272537) (lf 6510272537)) (node (lf 66528306077753) (lf 882786900220870676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 117660831105088) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 1008923970718318620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564941984) (lf 127552744915039) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 974959) (lf 990899679557025860) (lf 974959) (lf 974959))) (node (node (lf 10478164998020239958036) (lf 1116971880478375952) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 125357748953282) (lf 113263120072756) (lf 125357748953282) (lf 125357748953282)) (node (lf 15638257865) (lf 891817740720455718) (lf 15638257865) (lf 15638257865)) (node (lf 3178789) (lf 8117513229723985657876) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7748515317645549535288) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 1008889885857579032) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 1080987063388209216) (lf 1728595) (lf 1728595)) (node (lf 1974505) (lf 1044957723861254236) (lf 1974505) (lf 1974505))) (node (node (lf 79174300680324) (lf 13086752796) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325255864341) (lf 102258474123292) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733373595) (lf 860288693024784392) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 945846091097194532) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893331) (lf 136352865214584) (lf 10268893331) (lf 10268893331)) (node (lf 1548349) (lf 819750793988456494) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 1004400583371014164) (lf 1990819) (lf 1990819)) (node (lf 9445859000902036996286) (lf 1098999264753647708) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237135) (lf 1116971880478572560) (lf 1237135) (lf 1237135)) (node (lf 8486466157489772093634) (lf 1117005965339246644) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726091) (lf 1044928579018416170) (lf 15906726091) (lf 15906726091)) (node (lf 3326259) (lf 7231925407792333471780) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 9003074058645175894072) (lf 13221666949)) (node (lf 25841409253391) (lf 8855274908481676066840) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241804357) (lf 1117010368754810966) (lf 6241804357) (lf 6241804357)) (node (lf 2007157) (lf 891789701160681480) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 138551552344092) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 1008908577555300380) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398229021) (lf 105013293711380) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727329235005) (lf 882798994848776234) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84626873552489231146975240) (lf 1117010368419266646) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311901) (lf 1135017068938100782) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241445) (lf 1044940126843371540) (lf 15638241445) (lf 15638241445)) (node (lf 17249018081) (lf 6936723450620822208532) (lf 17249018081) (lf 17249018081))) (node (node (lf 15100813465) (lf 963880281084444688) (lf 15100813465) (lf 15100813465)) (node (lf 50033081294923) (lf 1135007169977516086) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623630630988) (lf 1044957721445335096) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3178821) (lf 8707709969688055742500) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 927831143100301328) (lf 8560235113882099269700) (lf 13356032135)) (node (lf 1466419) (lf 927825091357147160) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1117010363385823308) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 7748371176069194350600) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187981) (lf 100066497396790) (lf 1187981) (lf 1187981)) (node (lf 35737953558553) (lf 119860189937692) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553499295962) (lf 103363489030204) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224653501) (lf 909828289194442808) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3959660571) (lf 684626312492679184) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 1080963973643681844) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 1004411579561197604) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 7231970434992514236436) (lf 3375377) (lf 3375377))) (node (node (lf 125355399856260) (lf 783709901133414424) (lf 125355399856260) (lf 125355399856260)) (node (lf 59929625469003) (lf 1080966172667019322) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194343) (lf 1004413780731969604) (lf 16175194343) (lf 16175194343)) (node (lf 3359055) (lf 8117414160427787976742) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 8560136024794692288562) (lf 1204357)) (node (lf 1351817) (lf 7895990173451506008088) (lf 1351817) (lf 1351817)) (node (lf 13893181585) (lf 138546787221568) (lf 13893181585) (lf 13893181585)) (node (lf 16175194349) (lf 1099000917913403462) (lf 16175194349) (lf 16175194349))) (node (node (lf 9597722763) (lf 963877532842246168) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864371) (lf 9150593950447406153752) (lf 64325255864371) (lf 64325255864371)) (node (lf 991257) (lf 9298240000213807661152) (lf 991257) (lf 991257)) (node (lf 136905775554793) (lf 990873291277959188) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1946361877) (lf 123158389325888) (lf 1946361877) (lf 1946361877)) (node (lf 103916399583387) (lf 1117012562409111580) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 129757338501228) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 909835985775837254) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 900815592649768976) (lf 221199) (lf 221199)) (node (lf 125357547602052) (lf 131954818023476) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638241481) (lf 1004423674323501094) (lf 15638241481) (lf 15638241481)) (node (lf 3162407) (lf 8707854076080038838292) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 8707755016679445807160) (lf 4630585349)) (node (lf 1053944579064422562) (lf 6863008534118911098904) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7718199315) (lf 1135039055815114816) (lf 7718199315) (lf 7718199315)) (node (lf 7852679219) (lf 1062977068226936936) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 5100822556) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 113254932578332) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675162) (lf 891817738707189768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 1098968478428069924) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 136352529055820) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 95662612414510) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 1004406080929234964) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 6125057704176870785044) (lf 8658067553) (lf 8658067553))) (node (node (lf 8191210140627507527822) (lf 9150404794865009737744) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 1080987063388209204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 882810542271004722) (lf 16846250187) (lf 16846250187)) (node (lf 3424567) (lf 9002812838871671652388) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 3359103) (lf 9002893916859104002108) (lf 1543577607)) (node (lf 11745452199) (lf 963853888912883736) (lf 11745452199) (lf 11745452199)) (node (lf 5570600981) (lf 1117015866312949856) (lf 5570600981) (lf 5570600981)) (node (lf 8121131061) (lf 1044912088491556872) (lf 8121131061) (lf 8121131061))) (node (node (lf 1224996691971784712) (lf 109962841055278) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968418983) (lf 13422297116) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321693) (lf 90169349496868) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672121417788) (lf 1044928581434409002) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88520954912905) (lf 1080983768276009050) (lf 88520954912905) (lf 88520954912905)) (node (lf 8389107741) (lf 9150512897748741242926) (lf 8389107741) (lf 8389107741)) (node (lf 16443547845) (lf 1062972117538930708) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 6936777493816350752788) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 1117002668415320080) (lf 319523) (lf 319523)) (node (lf 99740291233317385855918146) (lf 1008906378532192310) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1135039063399416036) (lf 882810542942093372) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342661) (lf 8707745998485074772004) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188959098322862084) (lf 981891930814890000) (lf 9003002007648207601732) (lf 1188959098322862084)) (node (lf 32439150206995) (lf 1080947480969445400) (lf 32439150206995) (lf 32439150206995)) (node (lf 118211661586583) (lf 1080987063388209228) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130803) (lf 8707691939896383438856) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 102265520652346) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 138551887888412) (lf 66524816023605) (lf 66524816023605)) (node (lf 794719) (lf 108861047169094) (lf 794719) (lf 794719)) (node (lf 139104664395965) (lf 1062950676525318200) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627475) (lf 8855121781696298680336) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601568) (lf 1080966172666970164) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 990896932388569124) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 9002857866071852417044) (lf 3522833) (lf 3522833))) (node (node (lf 10847144912192639614982) (lf 109961363554328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495254456089550916) (lf 9150593969139103825978) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 16040943791) (lf 1044942878508122180) (lf 16040943791) (lf 16040943791)) (node (lf 3539279) (lf 8117459196424061763622) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 9003001997752602951730) (lf 1204359)) (node (lf 1515657) (lf 819738698689445912) (lf 1515657) (lf 1515657)) (node (lf 16175079625) (lf 1135020364117164096) (lf 16175079625) (lf 16175079625)) (node (lf 141303419347177) (lf 1062960575552520266) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11476787339) (lf 1080971123154092056) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 9298275989428408090648) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398278219) (lf 105012756807688) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284712) (lf 747687707492532260) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 83572884127876) (lf 136352529055808) (lf 83572884127876) (lf 83572884127876)) (node (lf 138001260109995) (lf 1117024657037197340) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 860277698713649172) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 990902978091909194) (lf 2056431) (lf 2056431))) (node (node (lf 1319063) (lf 837748699420852240) (lf 1319063) (lf 1319063)) (node (lf 12027736546106338197510) (lf 117653516156980) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016073) (lf 1099000915765919782) (lf 16712016073) (lf 16712016073)) (node (lf 3326251) (lf 6789149506826970382372) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 8117513249515194957880) (lf 9463472261)) (node (lf 4093992997) (lf 7600878297068635340824) (lf 4093992997) (lf 4093992997)) (node (lf 981902380672499858) (lf 119860189937740) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846332147) (lf 1099008066416705644) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 119857706909724) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 138546787024924) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321755) (lf 1004418174752014344) (lf 6510321755) (lf 6510321755)) (node (lf 16846315739) (lf 846767998806491174) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 1080977171206242382) (lf 14429905047) (lf 14429905047)) (node (lf 4094124061) (lf 1135002771931004974) (lf 4094124061) (lf 4094124061)) (node (lf 7315693637) (lf 1004411578487455764) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 6936714443421567451156) (lf 8658034753) (lf 8658034753))) (node (node (lf 6509830173) (lf 79169937997840) (lf 6509830173) (lf 6509830173)) (node (lf 15638012103) (lf 1135039055815114804) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 1062954527366152242) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 8560118002699601379364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 878285499884830736) (lf 8560280145480326545468) (lf 9597689991)) (node (lf 16040452263) (lf 1116976278525181976) (lf 16040452263) (lf 16040452263)) (node (lf 761877) (lf 1135043458961997944) (lf 761877) (lf 761877)) (node (lf 139104933028069) (lf 6567707497755597504520) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224996691971784712) (lf 1008901984982138926) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651925158) (lf 119852807749660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369933) (lf 105014770106410) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245757) (lf 846774595876257842) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 720660063086346376) (lf 1135026965952036954) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16912982202) (lf 9150593962542034059310) (lf 16912982202) (lf 16912982202)) (node (lf 1892455) (lf 1004393987374891044) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 8707664924895688933396) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 1116971880478769168) (lf 1368227) (lf 1368227)) (node (lf 129206509461643) (lf 9298140897932261146678) (lf 129206509461643) (lf 129206509461643)) (node (lf 138554573168868) (lf 1004423675799896124) (lf 138554573168868) (lf 138554573168868)) (node (lf 3293511) (lf 8560280132286187012132) (lf 3293511) (lf 3293511)))) (node (node (node (lf 84122371432583) (lf 1134996725959720976) (lf 8707773038774536716358) (lf 84122371432583)) (node (lf 92487031301390908245950482) (lf 8265069170114444247064) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999917328870719638) (lf 1135039055815114828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880279) (lf 7748515291257270468616) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 13423108160) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 123151745384476) (lf 16711622839) (lf 16711622839)) (node (lf 1843423) (lf 122609103634506) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345000124) (lf 909830488217698364) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698373275) (lf 79168327090192) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 113254932676660) (lf 614467) (lf 614467)) (node (lf 13282196226605860044900) (lf 1062954526426628132) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391773) (lf 8560172037099036901396) (lf 3391773) (lf 3391773))) (node (node (lf 12282290311) (lf 981868287690506264) (lf 12282290311) (lf 12282290311)) (node (lf 12322920488879339913230) (lf 117661166649408) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8855513644349823500462) (lf 1098986074036666436) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342681) (lf 7231952432688632627242) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335435) (lf 3244397) (lf 8560136028093227171896) (lf 1335435)) (node (lf 1400875) (lf 83567984410648) (lf 1400875) (lf 1400875)) (node (lf 123159128375440) (lf 1135024762163740736) (lf 123159128375440) (lf 123159128375440)) (node (lf 17248952557) (lf 1044950575089516626) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624500363) (lf 10939170844) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286613) (lf 927837185984806940) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733439179) (lf 860277697908342792) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315186360) (lf 846766899294863396) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10201768068) (lf 13423108172) (lf 10201768068) (lf 10201768068)) (node (lf 9224227824150620029098) (lf 109962840145966) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 1004393986301149204) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 1062964970176479314) (lf 2023647) (lf 2023647))) (node (node (lf 1269911) (lf 927820693310439440) (lf 1269911) (lf 1269911)) (node (lf 113812943986823) (lf 136347495530548) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742763) (lf 882810541734133802) (lf 7315742763) (lf 7315742763)) (node (lf 3408175) (lf 6936741473815424745508) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 8707854095871248138296) (lf 10000375941)) (node (lf 164930771042340) (lf 9150404799263056248856) (lf 164930771042340) (lf 164930771042340)) (node (lf 761939) (lf 138551887888460) (lf 761939) (lf 761939)) (node (lf 16577880243) (lf 801717708613107720) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 131948911812636) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 102258876825628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869901) (lf 1044957718224109576) (lf 6241869901) (lf 6241869901)) (node (lf 16846119099) (lf 1062940780920668198) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759285257) (lf 1135020368882270286) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738221977629) (lf 981894681607225390) (lf 35738221977629) (lf 35738221977629)) (node (lf 6778560549) (lf 1004418175557320724) (lf 6778560549) (lf 6778560549)) (node (lf 17249050873) (lf 8560027921910960783380) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346513) (lf 1116971880478670864) (lf 4362346513) (lf 4362346513)) (node (lf 128106595131529) (lf 927841584031465526) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389533805) (lf 1004418177973239864) (lf 8389533805) (lf 8389533805)) (node (lf 3473729) (lf 7305757420083579682852) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208351879) (lf 89619861864464) (lf 9003074060844199149628) (lf 11208351879)) (node (lf 1433745) (lf 963880281621315608) (lf 1433745) (lf 1433745)) (node (lf 7852499013) (lf 1135020364117164108) (lf 7852499013) (lf 7852499013)) (node (lf 136355885498596) (lf 8707529810309797806088) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1187983) (lf 123156241842228) (lf 1187983) (lf 1187983)) (node (lf 1515577) (lf 138546787123228) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 105015709630520) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719085) (lf 1098976175009464370) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 828750302635262088) (lf 1135043456478969976) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 516151) (lf 109963377033268) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 860290893927120932) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 7748461254658811691028) (lf 3211529) (lf 3211529))) (node (node (lf 3557072901) (lf 9150548910053085855760) (lf 3557072901) (lf 3557072901)) (node (lf 1053962173196812426) (lf 109963645550650) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 1098983325056270396) (lf 7584211023) (lf 7584211023)) (node (lf 3293515) (lf 9003074047650059616292) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13490004101) (lf 878301993096364056) (lf 8707908158857985982556) (lf 13490004101)) (node (lf 837769598262853778) (lf 8265105198911463276568) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 794711) (lf 8265123247394833252438) (lf 794711) (lf 794711)) (node (lf 16577650871) (lf 765693309909024788) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 5100822592) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 963883575726948380) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 120959097995356) (lf 1843297) (lf 1843297)) (node (lf 1056891) (lf 1062952875548573756) (lf 1056891) (lf 1056891))) (node (node (lf 10478164982626875818004) (lf 927820693310242832) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1663171) (lf 131948912050228) (lf 1663171) (lf 1663171)) (node (lf 1621361844068098148) (lf 860288695038050342) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359007) (lf 9002902902068126203924) (lf 3359007) (lf 3359007))) (node (node (lf 15637733541) (lf 1134990677302804504) (lf 15637733541) (lf 15637733541)) (node (lf 16040714439) (lf 136352864600128) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132323242088) (lf 945864786217418822) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3318163) (lf 8707746001783609655338) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p32174 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df28c2c16d0d5a10a424d51838d6a0c7a8c0d10502fd0e3601e838c94ff123c245848114fd17962f385e50a5145fe1b2812b05a920de41c88369e3b0f9478e517d9ef61114835517b9f2241bc227907ca2f31c3438a86f28873191421c4be997d22b741958acaa2ef13ec33d83a108f545d60e381588873041c21c517387860fe41d751719df23a142278ef2893305a42148498a2df00fc868516d89ee071c3a1850686430d8c190516b832a067c0aa5169838e141a3cbc7b70f2d459e07e843aa2cb13e427d84348ad315b42b4872684ef074c13b4be9866e0d0c5f45163870203f421c51618d6a0c8287ac74121e9457e1c08438a2bb1564029857b22b701c43edc81b0ec71ffc3b1479d8fb61e72191c363064545661b186b50645455e2d9809f04654556395864d0d99079e0ea855103cd454e298857aa2a317cc2f785289e2f0f0c1ff83ae9e0712242438c4e96d305140a08e82945728ac5b48f0707ca3c925b4ca2b16d20f8c7854b6987ce28ae78d8f1707d23c0a50bca31142e28ac5ae82f316d128ae17382eb1701285e5188a2b142e0ba450d514f808a04528a6c7150e161a7a8a5c12d08f145260ca819f02ad451e1b186370c760c7a8a0c1d522811f363ff87cca28b06540cf815ca287154432d46258c4a184c39351418082079a89fc5490dda196a89ec6ef0cb944ee1f48e50a273044c0c051378bc20d8405a824aa26b210c4228824a26717842df8604a2631cc41b6512f89de1ce4280512da2161cfc393512b828a05047ae512984ba026406483dc8f4720f43d151278b7e1704639415f82be14f429c907482bf3f3c29a8fd082b7056c0cb815ea24b041c21e42bd86be0af2891c75f0f9143e61ad90f8a24300bc1c2511f86fa018406483aea23b02541ed511b8f724466428879ca22f13bc280817f222b200c3bbc8450eed444e096815ca2231ce427785df07ee443e303910d8fb61f9a885c6b10d5e14a2056c5ab0bed02a6054800d0159442604a83dca20f16bc1ee83d9003e1adc2945105831e0352881c1690939440604a83dea1ff15042d385d0a1fb13bc0e190f90a0243ee3e088099016202287cc1c306e143de356816d060943d62f28726a1e713e41b186bf0e4d0e2e023838aa1e319140838282a1df18d429486710cbd43b629981e2a1d7157c02a8398a1d307140ae50e780de20fe3c4875f907e1d7a872c0fb2115438e07380a68d431ad4393469d8d421c3434e50e18e821bca86fc03701c2029a86ec30f035d207e41a881ea1b719fc09b82d8a1b3053c0a481ae871f1494289838e8c2f185c3058726a1af19fc09b8478a1ab1a3c3498726a1a7010c1c5411f8d6612ba08cc11f001e0462868c0930145432e1bf90caa19f43340a88114a19b03dc0d7814b0229432e2d9809f07b9432635e831ea18f024c127823081ef03e407b81aea16f11cc34040038ab6000c3c7c57b0eb342dc3c740058ab21d6400246fd89fa17d4204438986f60e2237dc6fb0e161bf2851c1db21453e867de823b1f4143163c987d78ffe1f5a3edc85110451f4641e87da8e9f1d3c3e84003800600042ad81eca1831f4485bc83d102d1f9641587e48f2b20f43ca47a5819a42dc3d24819803a04723d2c819005e00b40148ea106f61e9475690ab8a960e3a3acc7d70af61d6440d47a5805a20640178ea106f600a41c78819005a00bc750854f1d5e1e9429680b7005242ac3a78685218142ae016802f1d420dec01487d1000a42aa860c81706f615ec2ac90ab87120ec47514819819a42dc40c50a9825a06ba002c00500023af62ac8396903342ac75e802921851d4e3a988189d7b00bc0fe8eb88f4b42ac06687a5216e42a23d2d0b71d791d563aa87a49d7b07f41088ebc8fa71d4c3e950ab816a02dc0668029000a000c00090ab0ab607b43c787930e9e1d6440b87d7072e4304056802f005a00a47508ea306f60ec41c6852b0a9e15ec3428eaea18342ac85b80292182430e2a990b0a1830004001855b03da1e3c3a78817005e00a41068ee3216214ac2a8857b0d0e3c32855c029215602b485450ab805202b485550bf86f60e32855c02f005242aa85dc37b071d42a6017802d005242a475090bb1d5542f62a290bb86f60eec1c550b986f6153c1c750ab83aa42aa85bc029015942d607d811c8fbf1d643ef479b8f3620ac3bc50a9a1523a842a28eaaa16720f43c750b183aa079a857c55b0af542b607e811ca157079c854c5470aa63c22853c0d9100e1dae415876a8baf04c409a80268ba7175c28885d2826704cc0978026978b04a40938026947f02d406b436f86b60dba331c0fb0505197633185130cb928c651f8bc505e20b945184bc5947e2f141718a56947f0bbc17082ed147d2a0e246848b08fe2a0a5f1c33d06622f9425b8be2a14b10fc2299026a14703ec31d8282a14329c4638848718cd427e22f84472075427677f83e91df5425e16182fca12b075c28d827d03f5424e84a90972125426e76b8e9f05323c0284bd0971f920a2c80850998d1605145385095a12a0a84144829d1f5d425e14782a51f49424e8499095a12a0a541558fa2a12b3eec1489008a1273ec480182992045424602f8063035d423e17a812b02b54236021838ea11700fc08e50898882114c7c35087a10a421c0168e7aa10f38e4842c02b006238ea841c1c306d9) (ReplayFast.packedGroup 6 0x482e05a85e121e948260d09158a37f0d1c8df5207a2e60352902c9a7156a2e7c0d98bb12407134c5c08343235d480605a80d4a3ff13543978500a3fb16a411750a989f642a28fdc73123f30dbc36788150f7547de0df91d69647098459151f584420c1a5c8c419172147c60e191aea36f47d45da8263134e098459180b5156a2e040da835906a246dc5d8832723b6035438087670fce2e7c8f88411174d47c635a91f0a3eb2ad419391f5134e097c5918b81173e17042f091d2a3eb2ad40d98327170246e43e0876d0ef62e7c26c9104a36f2ad48db8b9ea3e7010c1c451d38e76474a8f8c3f5078a0f1c5d684df239d47be0c791d6a3db02d411080d5226e47ae88c8766a3d31ab41e3849ca3cf02e41fb51c5a3721f043bd81b5238a2e7a8f2c5bf21e9478e26a879aa3c31afc259479b836e44bc3cd8807031e477e3b580d485b304ac16c51ad8bbe46b28eec5130505476e05a91d6a3b300fc05251d786de47568d880d4a3a746e48e8d1a50c09473e0bb84b08efb1df442651cd830644a406a51cb84f60b528e4c199034e055a8e3c12b05b5445e88b8500a20b44140c151c589b2060a8e1c54b070d47068d8836ea37f1cc41b751858bbe0fd2422c56f07591e6e0db879a90471aa442285e10442208c88c87b1230a092a8ded119049546ee0bb86bf0961182638e847a8c0718243808602a37306d48da51b7864e06dc26991af170146d639d836ea3671b3c3828604a3631db43e051158e7a0dba3cdd12f222a060a11fc79b047d46be39e836f21f743ec28051ad816e0fd28d5c8210c0d46a60c191150a01469e35984b0a34b1f0c4175185831e0c1a8c0c50122fb202441651738fce1d9a899c5e3049944c606c91298ed61de2890c1a702b9445e36788151005441e0e090a7a14e1402881c05700b206ba3abc7570f0143f6853912ea1eb0354302876f105d43b61ce847aa18f02dc06b5083820e19141424ebd8016005c08e4a3f8366460242ac37f22e5214e0db911690a30dfc894484fa31645f224cc4f109312116396913290870d6c87e40bb89f202ea41ec4f1230920e635890f4906b0d6c898483386e64482418c4f1220520ae1ba8ebc90530734876480b86fe441a3ffc1d9218d09ce0e9827286e30d6c1b8424b86c2092a112c1d104490f4e1bb83d28ffb06fc51f450189de14021c9c37507250e661ba8398857f0d7c15f41ef839e07ba0f5c1cf03d507b60e781ec849b0d84126424986c20922160c35f05810aee1af82ba86070d7418141e3839a078a13cc1d304f109d60e982748f8b0d6c841436d86b60db21b5c35b06d50da61ad8368870b0dcc1c2439586ea0e521cbc375072d0e6e1ba839a893b13c424e43f589ea0fd23b8c7c50ee103d63e280f48f871f143e1476f8f8a1dba0c9c80b03251dee405877a8fdb202c3f647b790161ff23b6c80b0ed900263db80088f1b1edc3c647658f6e1d923d3c7b70f4d1d5e3ff8756904320ac41447eb90561faa319c8390c651eae41c87aa8fe320e43f84815908a210a3fdc8450ff51f8e42287e28f6721143d94799908a1e62407c851101d1d6e428875a8ff321443fc47e790a21f9a3d8c8510f611eb642887ac9027208441947f590421fd23eec8350fb91e1641e87848e9b20f43a6470990aa1c22408c8530e11203e42787088c6720c4319450d902214323c2c80f0a191e0e40a850c8f03204c28641938f06064a3bfc78103251dc63c281928eb71dfc0c940f58ee203d2004c75b00111d5e3ab80088ea31d44004474d8e9a00228d1c3f907c1468602390ba860b0d74182430786ba0c1a24dc4f1093511ae279846a87e713d41f943f789ea0fda1e8c37707a10f3e1bb83cea113116c844519983b24662855c37b2155464e27c9192a3070d8c8c1438d86f60e3208fc4f9023d45a627b9168a11b0dec846514b89f6452a8b0c36322c1459e1c09166a25f070489750f98e7a43e288ec37f223944963229124a2030dfc88050f786ba43da884c37f221143ae1ba90ea871f010c1c7438b86f60e2a869c37b21a543261b190c884bb0d9c12e440989fa1022116c1d9045908c60ec8230845f076411744ab89f212aa1c3c37b070d0f861bf83e087b70dfc1ed43d986fe0f62331c1db0cc50b5e1b282d685b70d9416d42dd86ca0b7221ac38108690c961b18324863f0d8c18f431d86c60c720fdc1d703f508ce0ec823284ff076c13f428383b60a0a21ec381087910de1c08436875b0df41d6447d89f611f223dc4fb08f511e627d847885ab0d9416a42d986ca0b62143c1db050d0a060ed8280850b076c142423583b208d21d7c37d075d0eae1be83aa874f0df41d343a986fa0ea21eec37f07b90f7e1bf83de88770e0421d447589f611d223bc4fb08ed141e27b8506896713e425944af89f212ba256c4f9095912c627c84b0a31f0df48c7518d85f246328b2c38122c9455e0ec9156a1af13ec86b50f183b643c286dc36521b542f602190bca33f011c85c477390721dca8cec1b3019e063c0be519b8a36196a3d7c8390f5d466612880970461465e0e3815ca32b17242e58528a32705d408f519180b6019c1e1518f80ce15bc1d740c5818a0304013518d86ca19d409582d8a317110c22e84591ee510e61c08438a2ef04b48bb5189836a0cb40b38180a30f114483240bb82ea02ec0d7477d8f8a)) (q (ReplayFast.packedGroup 6 0x7ec0268015002e016c11a92fb1bfe35ec71a82391b5137fe1b18365050e0d9c11a8dff1ab6366411c8db69bff0d8c1b2828703521c4c39081d30c5e11ec34b915f25fa385c2218dfe9c2f1a141b18367046a1564979857b1ab2385c40b52fd8886387a70bc55906ea1d3c3c2882b0b42167c1f883dd1c2d4bee6608c9f25f308e46524ba7974e15ea5d6cbad0af14bce2ac857b103a1e341b2802d22ba20a409d814505324bca939d0a118c649cc53452f794e24bbe9778bd0a5eb003c85d52f385fa36aa978c78703c5428623390a1090a122453652ef85ce0bac60652ed83f6002c85d52e1a5c228625dac533176a20a2975c52f0d0a4572974c7d30ea14b9e4b282e912cd4b961168d98a5c708bc6cc52e1a5be06a41b2872106ce42ec005800f008e010c0fd851b08f6457c663844519f14b7e1b2836725bb15bc03381fa9b97372c34586891c61372e6e286851b9544062d39100a5b70d9c31080e704c94b665cf8180a5af051403852d58a8a4682969c3f921950e4e2ac8392a5a3127c88052cf80ba0eb2966c61b0ba54b2e2a792c9877a0e32963c363257b1bbc1ab52bb8a9e423294fcb2705d6281a6cac3bb070d364631c86589b0315141c34d7f86c60d946bec1070c8a0a1a6aacc2d05d62f0a68ec62704c933461b18367258132861b1836723f928666c88d1d1b0e36046be8cd11aaa06a41b1819b041e083465081551afe04fc50d832b143135f61b18365055a0a4c6ca8d7d253b18ec1404aa786860cac5534d938a9a45026c8ccd11aaa01146c8922d1b2536466c88d9506ca0d8c92a8d7d0e361c4c2db8d871b021bd414a86c516e32e0c55b832d16e136466688d551b1701140f34cd1a53a35f466882911b02361e1b1835099a34a7c10c8cd09b0718e49144cd19b0e360c22d84411a3a362c07e908b19a1361e94f92bd25763644299929f06ca00b4414878b0f121d8c3a98d870d060bf409d92c69b0f15ec2ac8d86a58f01c40298d878762361a962caa9154e0cbc55b52c386c60d4a960c09304594afe34182fca57b085c65052bba53e0d9495d82fd070e1c4c390854f0d2d4aee94f92bb1b2a153c85f804319a14aee6c882fb256b1a144d352ad8ab24aa60298398a53f07746bf92a9255a360c95a89a7253e364410e8687010a365495cc54f07194a7e0d4819b253e4ade042815ca56b4aac2cb929f8a8a06a40cd929ea56715648a952b186ce0992956d2a91afe1c4c39092ad1b2a1a6c34489a6a55b35fc95689a70d1636442a1865f0c7211046c552ad8352066c0ae87130e42086c34f52a99afe0d9450b92ad0b2e4aa2957c0fd02354ab61b28d7f142e4aae38987210d3d4aa61b292a796be28741738b72a54b03a404352a38e261c8434d529d86c60d9414090f124aa18ec6c58d1d08a236521dfc3bf25394a863768352a53f42fc94e804702a94a762a2838ca53718e48b34835868220d294cc73b23ed4a5e0e181c1137118fe321863e8d9f1aa436752958366060a921c57324860f0a949c5a90b99481605c9204a52304b40ab528f805a14f4152883f80e220fc0f1528d82ee1afc257528b8e8e1a6a8d8d1b106e14a260b386a906094a1e33e82dca50b07045c852838cda049415f52818bbe181293fc2eb024619a415f5127a24e323c2e28c6ea4fb49f48218689210149f6342868b208d3c0e5308f03188549ee2458a64a4f316fc3685277826e11f293ad275188e124452f5275890a121c532527389224282080c105020206ba911c5c1152947e61de9236898b1cc435384c523f1425684a9222a4e307c412e524d824a4932937c30706de49b63d987baa47b48f41c2511583864452935c2e1135d49a631d865ea26f06fc89b873b22321ee41b8526782d2130c89c5265834246641914b8183661cb45c0510583661db43bd9104a3ff06cc8ef91fe8eff1dfc06a5263806e028a898d13102f949862a4865aa4bf01440f7525d8b6208ca92dc1b723fd49663da8180a4af00e404347eb8fd6201a92ac0fb04fd494e09b847aa4a304b423d4b4f816e02d45a751178e5e445a927c38106fe12b2926c66d0579492e0ba84b0a493005c08a52478e5a06cc8f247718ee21fba922c171035d490e03580d6a48345cc06b47b58ef61ed291fc0510ab61d5a5d3c7530a190f461fb83f50ab22e9c1e8416b82d60c1291ec57b24771d4c3e450ab808642aa8ebc36323ad48e601c9103004d48de01e8388a46b15ac1d652338eee060a918c5110a3e197a8e7c231045a16cc8e7522f84c6174a916c54d216148ae90383f4a453150c32f5203821e05fa5d8c36f03062e7e3bd87c0972302dc06a4b818b7a482a55ac8090a01269e4d38b9117622ad40e18b80956b2e7c5d892031569489e2e08604a44b18e48b15223859a0a0a3bfc76b0efd48863fd87e8a43f153c32f521d87220fda90dc0b523bf477c40352198e1a1c5437c52178e620d148fb52158ece177c1e392138fce0fd2908c6770e4d483e1e392058bc60fd28ebc6b9064218fe31f8726a36f178c1254bb9808a42c25dac57b175b1d4c3c44ba78fbe1e02591c6bd0645269e4d38ab5173e48145da86290c4210445d38b23036602dc06a876b0f7e1d9c3f391b70bc60fd41e38bad170246fc5dc91c58d66137c37c4bb5976a269c55a81b317021cec1a191d7031e4712906c34f1dfd) (ReplayFast.packedGroup 6 0x541ee4e31805a39126fdc03f1bf6047266bccd719ca4b1c2298cfe9bd7127c8b34d418a7e00d40f14cd199a23504698836308ba115c6fb92bd1bd535066a08cd09aa31d6c3dc4d4188a6116c6a092c708b235426e7c1b51761372607380a89a5b0adc6e44cd199a2373c22d8d2c9c571bac68bc5490cc133463d38cd119af08dc11e8cd71942342a668c7a71a2e08dc6688d9e9aff05040384d6b8a92169c2ea4d17846e116c68b4b5b856e2d6a690c5110cbd345e6688d2090771f0c41d47a79ac21e9c22d8d168f4f3584666803f088235aa3c1c2790f4e1e0a5aec73706e12d6e5ad832b16b935be2888d6e9ad742b46b54cf9876e1662663ce31015238ac70f8e310152331c6bf845119f1492600e80a4a457007400780a69c63387c6bf80e719f2331c2288e2b9c5634426dcc5411b7138ae1b183652539387e1b1836524a9280e17482f3140532ce2898cb29c2b16f487a4e0d8c4e1662702c00f002e4a926ffc00f1bf700748714de3819a4ac26eac06f0fb615e26e9c68b0af537462ac85789b9718e48af4d69828a4a3a50ccd6903c5016e50c820500b537065dd82eb17fd36f628f82349ab7356c6bf8d6a9b7318642cc405b943207f402d4d2981de34a26d4c7d70f01368601787cf0f921d943a9807105d6454a6cec7631ab1016e6d4805b1b3a14cc2988d609b3b37bc29f8d7280b736a402d8a189b3314642e64d7b8bf217426bbc5491b7133ce28f85cc998b143c28c85d099774b6c64b4cb38a3e17522fdc5490dd61962103c49f0869016e2fd8cf30e261c8402d8cb31976331434f8d610352066c1038dd502ad33162fd805b19e6358465992df198a081c6ea8c9f1a2e0f0c0a08a1c998b17ec02d8cf319664aac65dccf3134e15246b08d731976345c6ea868b1ab932ee227865f0c7235aa659cd731af6331495a405b8bf633cc96f87130e42016c6598e051c1a1a5c95a4cb3996632ec22c8e30998b1c4c39082010d3132ee65d8207198a1a0c01a8d9d03c5331601a836505fa269c09d81e30f161d8c6ac868519893566029807099771c4c39086991b96269a659c7130e4237bc6fb8dfb1956081c6dd86990d0e269a02dc5fb19e64b7c6bb845b00b532be018813f107d016e2fd8cf325be378c02d806b195e32cc6a381a90e4211ec1e18b8908d2489470f4cb380a600d42a483651ba6078c375878b0f121d8c3a98071256604ec34182fd0cbe285c31c8dc1088e36f2657c06b0c8e366467992df1942368496f8caf1bfe3742657c36306020f0c5b6405ba5be32bc02d8d58995f080c65d405b9bc632bc01a83730a92073438d81a306ca0d9c0f187870f161e243a787cd0ea60e1495986830cba197c375851b0c56147c31c81fb0f0a12bc026801500b60e5c1ef83c91965378e96f8d779bc637bc6bb8dfb8ab20d94016805303c61e2c3c487630ea601c42bd813b0d06285c17e8dba9ba715642a481e30f121d4c2bc857b0bf21a0c6dcc5cd1adf147c32d4cf399e635bc6b08daf1bf60a4414b828b1bee373c6988dbb0a921bb470a4d6f99e636e46ad8dd31af60a546af92c30de2117c6b74e1782764afa6e9cdb919e6356c6e98d5d1baa345c1498d5f1bff1bb49614dd58a92385437584531add374e1b1828f051235ec9508d5e9b7337fc6cc82911b7215246ea92c31ba538561b283670cc2197428d81fb05f6382600592489ba7110433086391ba5375637686eb08a637526dcc3631bbe0d5437884531c5536666798db906c632846cc8237254236b26ffccf305320a941008daa9bf7358414c8dae9b3b1e243a992b28bf717ec6ce4ddb80a604fc0384d9d86c60d9c6798d5b1b6e367428c823925c536761b1836506ce07ec00a823925c933ce1b1836506ce0a0413f851b0c63005c0fd45fb8bf637bc6b98e2f040632ec01a86311c2a0f9441987cf0f1a08040f1828b1b8918c697082391b4917ee2fd8cf30c6135de1018caa99e733cc1018cc099e733cc6bb8203196535de970820325f133ce1e28cf2995f4b7c1b283670aae15640fd805b195d33ce38d83630e4a0d941b38cf30a3216d40fd8015045935a63c587cd070935661018cae99e70d8c1b38239045e080c65246318bf6080c64f45fba5be0d8c2fd8de31aca382401a86311bf60f941c287cf0f1a20a414883511ba118c696f92e1047236822fdc5fb1ac235dc67986311ad133ce017855900a60f941c287c70f9e1f243a787651bfd18c6017855900a60dd40e992e11ab2167c679881b0f0215ec31586311ad636741c287c70f9e1d3c3b28399091201c26cec36506ce0fa46b78ccd093e025421d83df002e14640fd4cf3805e156402987d70ec60e6424180708bf71564029802d0bf6385c1b18829052220ae1a88dce8bf720ac2fd8832905700b42ac805306ce1f3c3e487650ea601bc2bc80cd0bf209922fdc02d06c633cc6ed83e50bf620a4148823906a236722fdc55900a61e1c3c587890e9e1d8c3a9882b00e201bc2bc81b9016e17ec9154ddb805a15640298ddb0f161e243b1875300e2123c2bd4ddb86c620a414883511bb533ce6798cd11a154b861b183671c6b16cc04f823499e70f9471a8093013e33ca71ac36306ce08b270bc7870f161e243a787631bff1d4c1cc8071091215ea6d4ca1925be0d8c1b2836725c2143c29585110a26154c2a2854f0a96))) (q (q (ReplayFast.packedGroup 6 0x4c646718ccb088238ca684c5590ab615cc221845d19ba332a671c5590ab64aec6484cdda63603b2665c4fb09fa36348c78e009963080c6c44ca389f613f4658918f1945324627d84fd2621322e859875c83db01442bd875903d93096049823083d707ac1bcc3e106f12e8e27d84fd23dd20fe3b287d88f0700b4028883e8d8b1b1466e8a268d8b12142488a2286f34c7467641eba33e03b624b84c11996346c0f58d4f06f203b21e6c5490cbd0de629990ab1a6600d41e687c90ea6152469b8c8b0c560de469291530d0608dc89f8d2e87c313dc27e86210d8d0f3627c91011a760e141f1933d1a8903b66a98ccb03d6353c260849707c234cc0768513089a459469f40ed9a3600d46a986c509f2440469d83770a66073469b84fb19160e141f1844d1a8a34fc9848381224a10dc6978d2701da0aac1e6850d0f061d4c1808c24879b13e427e83cd07922e8a645c4f9220234ec1bb8533039a34dc3e387c90f0a1d4c2d08c2586f234921f0cccb03d642ac6a743798a6634dc6bd41eb9996309424b8d1b039a322c0f58d530d8a130469b853306ee14343a98ccb01ce130424b8d1b0a6634dc27b84fd08461a142fc857483d7322c26084971a3614cc0e68d3719960de4288854f1a660dcc01a83e11a760f941c287c70f9e42cc3c2878d0472349411e8d2f0ffe347c0f18093046608c412283091a4e09b40f543e189f213f404a83e0991716742cf8d3b268634921bcd353092e346c66584c106f24234699437986f2309665f8d3a86f307342998d3706f200d41f283850f8e1e1431587c90ea6454c341865e8d8f039c21146c589f613e4316862f1a7e4c546934497a65a125a361c1c121f9125e38c87111b2634ac6848d2b1b26125c02281e706b21b0c71b8e2d0d923782361c6c50d861b1c1ac8ddc8d8b38a436283591bad125e695804509821c4438f81e7041a1a6424b8e2d1b861a1c0fe8dc303561c7c16d8d8f17ba0adc6d88bd781f647745dc4a8b85060c9224bc7110e3e01140f3820d0d32130427b8ce315164c6c24b8dbf26ae324224bc497089232fc70d4a8b841a01140f384f91916309498d8dbf151611246e64a8b83561c7c27c82f305d22a2c5eb81fd2605338e27b84f91a2a338c3438c9119164d5e25e8b189a5735146c98d4f26ae354c36187190e221bcc9ac84b7041a354c26087110e3e13e469586990d0e322a9acc20d1aa6130438884f70e3e34ac34c868719214d5e8a08cca9b274c3c6c98ccaa6ab18842e95353a63234fa91dd23b22a54d4600e8114a69f0994100825ca69b054c08c534b854a269a9a4c55b0af136fe71286871b7d359e2d482329aaf355c8c78d669a6f13ec27e855b0ab2347c8c78d36a68f2bec25e8c708ee31dc41fa4e3389f613f42ad85591b0a463c6f24e0f89f613f46cb918f1c1d38863768dd69be313dc27c84c3099e31a26a5c0fb050932fe27c84fd223913067198e211be213048cf8d4a898338cc7108df10a9e32fc2604e219c664c642208e20a67701542af8396997f4b240a08cbea663039c20f532b883e098c20e4e339c664cac22e8d4aa65738cc98d84431c41389e09d8118898313046f8932d1c4e4cac2238e20a6574cb471384c11be24c6c2308d4a9c0f144411944c189ee13e427184c11c42381c71984491c4d130698d84c1035613ec0ce84f9086e45940078513217e0ef40ab4e07a656153c2609331035606742348e07268e055c023933aa68f13ec27e805d076a0ea299ec6eb26794d162a591a0a68713e427e9341813e16cc1f0533f8c760a1299ec4f709f2138299dc3b1217d130699684c0a67313e427e83db07b2003428890baa6470fdc3808500a28315448a04db586120d4a260c4c1264604646a58e2726720a5c6da93370896388299bc4fb09f24c52999c30906a1371e16e82fc9a13362c3794a8581f6046a260cd09098238cc6e38e2709ee4cdc15393331a95130671384f70982389c27b84f9150934266849338950b2a142668a8a898312dc2608a90a673389c27b933789f2289c25b8a249aeb18ec3304d099b8e34246ba82a30232352a684c5512282342299ac0b9236d4cce38c87110c8e1bcc152930f1ae94cc627b84fb09f24cb4713933118fe12fc63153319c4e13ec27c932f899612dc630532d89f213dc2715325a64a1402995d3191c414ca639d85df037e4c9e8d58370a64b45f43035323841a35d2990c73b06d546ae8d587bea63f1f043b69200a63b4c74220931b19f94c7622d8cca99bb12245d4443d89f613e407680f101de33f466e864508794c6e27d84f9262d4c6631c9164a62f03f421b531587024492989c2af03c54c46678918f19a94c3e2a68bb8a61b13e427e930b8b4e0f62984c4f709f21bc427051ef80ba0ea25d8c4dd03661cb41a391ef17614c1e35f8177064521160338844a60b1d1434f46a18e821a82981c2f505b54c0691d85789ba714c46e952ff85fe08ca97ec05503d9395697e82990536395297ece57055e398a97dc56507554be628f8232a5e70c248ab4d7b8b5235ea972c6b309554b8e2d485d09af735ec2bc52df8c42174296dc5a707b94b0e2d983dea57b010c023854f088a4af295fc24f04614af62218e94a56b156c02881eca56715640298396a557156c92f52a58ab215ea950c2391da549de33f9276a51f144428783f90756) (ReplayFast.packedGroup 6 0xca456453b78b560f728a1c63b22854ed6048808f035d4376392872327424dbc86e53b38016003406553b18b5a08c29d7c09b035d4eb600590b0a75727e40898a26a753002c00a80aaa74f123462753a5807e4d4405553a383b2076c484925311dd1df635384c902d21df29d0c5ad045d4e7e2df85c11741010602090d0a73b0d64190539b83b60b729ccc33f24cd4e5e3f687c0a72b020409582f521d14e4e98384e2a2ab146c28f85f68efb06043be9154a7230bb44d34f53863e3d4c190538f82e608c29c6c7170e3a09f49c5d38b05b94db626d936ca717067c19253898b46173a92cc1d703b60b5a408c7fb102137866f0833b02ce49629c3c5610b314e162d185d09a5f17c46975383826e4e0c93b4f899f1211047bc53838c8a0b729c0c2fb0e1e1c749bc537f88f211d409a83aaa6fb0e041be8474a6f7076c1c086450a514de62cb869ea6ef07a494153758c72197a9b9c2fb26094dc60db8978a6af11ec9ab8474a6df025c118522198ae193c5c9416d82da4884712536d8d9a1df40c0536b8ca2269a368c4d70ca21b429b4c4d303094d9e184822ea6cb171426e81850efa1b429b1c01d002e032a9b0c13705b94d7e087811115653cee387871d0d2d353e6a78f3b26be3f7291ec053255a20fc0374187830e48f29afc29b055e3eaa3ebc7d723dd4d762478c52a6b70bcc1738bdaa6b31ddc0c25357826210ea9a9c19f05b91d463af8750a1f712c4255817122bd1f1639e90fb0f893cee6a78f3e9aa7354c79d533d89be12c298ec34915b54c4e2ac8bb4a623014c8df8dd0a6131c94391871d05ba0c540d75303873a17da980ceef1dc60f94773439b8abe0e6a97fc17702de10ea97ec13705b54bd600b8086a3df157c97e4e61820647ba72ac1010875061e0ee8e551cc20a5c7354185830a06240c34c85991a2a4c2438c849fa726ac17289989f5329541788c2c9e773f4c79d829b1f514a262df8c0ea4f716fc2e08c3ea41f483c549848d191949e652b848d1851494e0bb8324a247448c03a52498ab64ad4922c7590af148f672a8e68a41f123c2458a8ca3df0c2c14251e9891a49ea8f1c3e5106546be01f91ae8faf1e4c3eb90eaa187003486151dd861e08ca8edc0f7022946fe3ed806ea35f492408a516f83e20b6a8a9c1f11bd144fe017806f224b448c41945ff904217fa880cef707ca3bca87ecea107ca3a92861c015010d425607f8282a03300bc02892b5202b322c0374f9380ba0eaa7bfd30107093d4e04d82309c6f14c491e4caf854632ba719c063212938c6396927890470ce44114d7b837e476a428c36710a12a0e2b08d7a94ff29fc5414c7f897a31fa68ac0311a2934262a48d088d430d8c3504dd38ab6374a712c0b9241d05b60b691e89c3706fc9004e0f869e478a700c1c1235d37e61a191b89be313646f84de982564c0a6f2c0351c61378619d92889bbb06d48df4ddb838e444a3e2c73d0f89373629888329b87127c1ef4dbf808a04726cbc0f70239364e33f92529b1b15842b187268fd719a415e43f78a021fac1fb4d89803a003c07280a49b0b01941d44d7b8b4615042944d6d8ace0eaa6b1c7250e3a13ec09a847b1aaf01840d743f3816e0fca6a9cd5305320a5c7bf4d539ea60abc80a4d4f9a9e40641578f549a9f0a6414b8f9299af335c6744d3f8c7e0a12447c4fd017e06ba446c88d111e14a269dc1b5037e06ec4b04d37822227f2641cc830226043c50d4c8393da04445544a8395062a3c5418483190534ce13482b09a5f17b42944d2b816a477c89748438e7a210a693c5bf0e5a1812692c0b70bbe0fda68fc09d094e0f7a67ec70f0e2e1bca65bc73f0d2d32b627c924498ff05a40db818298c30ba41738a8e960f10dc28992f487931d3c3c283c925652c1631782768f971f2c656932d1a051f2e3e584f709f613e465b8469160a2c1c63184c718fd2c1e27d84f909a612f46304b0589ee13ec27c8af3160a12e45834cb7995a4c6467e4cada57615cc65b80ed263632b427b84f909c611042298e1c9997311c23f8c4e995b32dc3e58573092e03b46b1931b1bd211a429987cb19960e4427b84fb0ae6080c65683c3005a310c246848b22b9346e31d865a9a2b0a8c0f14cd5849e08b2665cccb1b0a4cb42298d8e9997335402190bb0a26153c8b28d970886363265bccb71996116c22e8df89997111465b931908b637a265bccb70a2645942a7932d199532de96487cb09f613e45d1908d196e4bd421b4cb79a2a111465b4d158216421c68a84451ad934560298ce30a6605046ac915d0eba1d3c24083989997332c71684511c39332e231844b1c4932460158dda9747012486147cb8ae62e8c64887cb092d324627d84fd1aad2e8e5d18c909963039c8b74ca381ce4342648c57301da13dc27d84f909fa4c6c6658c91231e328c6f2844709c6380a651c57301da4c6c66584fd09f632448c7919f1c1e11249968e02992315cc076931b199632442218e0e992315cc076931b1996324427b84f92576361422384e31b1d1f2e22e84450f952e8e2998ce3174615e42fc84f709fa1b1c6484ba39746328c0a0802d10361d8c03a80cd015232425d1cba319612eb65d681e29a131bb42e74ba387722e8a40fc0312625074e3d181d30f0a09e42cd92fe8f97383c98c8cca8b8f1f2c40f85c699c715642ad8d091c1e)) (q (ReplayFast.packedGroup 6 0xc4492e536b8c7e0a02910d36b24413e3e7c78f7907c63e129b5c64b26d55296320863d0e4d11f633b87270c8211f2a51c1b1036625a2a50c6370c6a1c9aa4fc1b3069e060aa4ec5510cc1526e35a8324a93306fca4bc34506dd49b60d990f4860749b41815495837e0cac1b75133817244caa49c5410b3152463bb87bb06d1523e338866f0a51523638286caa32b1d148ca866f0caa1a622c5c1bf0b150be617c91c6a3631644982458ba362035a2c1c5830b150e8635986af0e2a32dc32b93570742442aa45c21b0d39162e2c5910aa9131cfc37954879cf60a6c74d40758caa32da039c67308f5000603a800100e55216287851326fe4d5c21d80170755520e1d393cf290315ac393460581721812a3fcd8d0b314f86288851f27c151f62a590bea8f7154c85f54798e8e141a9f0c6b127c151de0eb825ca8eb455c12e479d837e0dba302c5e10c0a1e7412654738bc64814a2f824ca38346c406a40cf837e470406754718c7210d2a37c51b0b3151b612e8264a8d751ac5b98345172551ae19e834b180151a610b8158a8cf470406c54658bbe4742a31c0b7253136662878d98a4df011c1c445898b5e0f622c0c5a50b9d0c1e2c485812215062619582210e7617840c4824b0316063c93741898f3e44643d987b9060e06248da5461a66a4814a2fc7ed0f411f2e3e584c0a3a31cec8e8836aa8bb0fec865545586fa5152a2dc7390e5e30baa2cc4cf096e2b5a719c0ff1c6550de30694369fb714fc7ed54258b6e50929f5c1b927d54f7e39993dea67b1acc99e53c18c164f029c1c67f2705479e2f191e6a5fb00b44144f178cfe4bf23b8c4f50ee1332ea018f169887310c665545787fe35b2a2ac5670a51514e63a8c6f092229ba9a3d34718d55146a268efe9887122c6214ec79d8e08e4750544d9d325132a27c5ab07b13a6611d823d1d31513674f82391d89512e02e8d6ca31715842fb484f909e462c22d84411f1551262a5838c943314fc01a8a1888a3114478254479d4208dc7634c1b890e306aa22c47f1501505e8c094171851460639c91810c0950f6a1e9418a88714cc02990e6a803159c1ff85f6958f2b1ca005441a87a46d2a1fd3bd270950f68d29406a877111422b907c9f0f117422a84431f0d50e68c992daa86f152c9c2543588823f52a19c53b1fb950c67ae8f65089a3d7a840c53321013f6e29b85311fb541c629985390a7e41c2a14d42908ca113c81d5429a05a11448134c438902310aa11cc4309062982a02c32d28454c9639c9324a607501461e4d63874e35b498194290946358a71ece3d047238ea51bc2e9146d50be028853921cf00b487381e2a85b10140564fff9f9e3ffc11b904ca8572f140ae5123906600bc89154299ada4c0c00b843aa5cf191497354278a72078aa12c53702bd5006a128ad89fef3fdc11c8fb297bf296c2478c3c95832b04567833717bd4f26a0093c8a3730bcc53651ab8e7646ac8dc5425866e2f92560c34306562b02a11c1671b9d4f6e9ed8c0ca7fb0bac5df53e3a7c64ff2a0ad42318e149e693c93db891e50529e4d3db2791508e2478a6ca84312344f8541f866e2f82a0ec7250e46506e0808436a7c70bcc9f140ab8022007c05553d784424cd2623d3d7091e120c62353038e3a159c9bf93ce98c3318498182f314754e9e7c3844d1ee947a68f493a714c1506639d8370a82f30642448a52a82b122c529541385d20bcc51a541186860da28bed17d0c05503e9d391e914a5480e0d89202958f0d0c1958ac6a81b05047ad540b8ab62ed2a04d1a523694e3e8c1938f22c1501e39d8604a80b124452d540386fa0dec1e15401a7b606ec0da89f8a7ff1a9c0b484c909354ff655e82e713f94c0e6308bd897bb2a5c1738bdca1ef159c98147b5866643dc3da9266a7f7134428053f9833e069c0508bc48fd716ac1fd83d8860b1fac0c68304a35307048d453f789ba27528d4c4d323514fd602a81eea7e7065c28353f186660cd456f53ef816e02d45a6477d869a1df29f6c1871a9e48f46a953eb837606c44bc53e99eb6400c14b8fb081a344a406853e5a7ca2922973c107087549ae26f86f29fa73f4c93589bf05e2259a935c2ed05de25c27e9c9a713320bcc4b149af935e3f4c4df49af935e0bbc1748994935f49ac4d3439b80aa0e6a4d5c9af25ce0bcc17589aa935f26fc4b882e7135d4e9e24793a696ab121c5aa4b53892212245a953e78022007c05253e585e22dca9f1c9ed05d227aa6f0c2691bc14f8632f86f2990b32149f193e115194f8e248848919014f862428a8097cf159c1d74adb8c760a0a564cac916fe2f9c1998adaa7bf1cd439b8c269a6f044c69b40bd817a01a29adca3d05d229526aad35b1aa94f762de8c0ca7b7070c0db81bd13d94f661a68c30a7af297c2408a64a7ab130c61053d39b263c0a9c3c543270d4f4600e82849f533ea45bf53cf8ace0e9a9e6c1c90a0d4ef628793bc8033006400a800b03ee04cc0345009852640229e5d0231eb60a6c8015275943627b41a68a589e0749d47814acd86520cfc1a08acca793294c0d88ad8a78f0bcc1778a1ca78b0bbc5e553c38e6e1cec6294f179e2e159c1e14b3d890a2cf29e0c541270d4efe39287170e461c3c6c69387277b14442fb53bb89ba132463453b98a6e44fa5b7c33f06822c62564cac915660cb45b74ac9867e) (q (ReplayFast.packedGroup 6 0x4fc6098917ca773025c04c85b4a0e31c74387869e9fb741c47ed8fcf0a5a3f329d7c6550cae14a29b0ca2905c229529a1d3431ece11647b7534388b611748275337a04e110c816532396ce28f41768bc2a6373dec22a8f749f2b116c22c8f94a63308c411685b106414bc62b58673075d4b5e6c5869c9eef3ddc22e90729fdb1a147f652c59e7e0a4c7d552bd8916302295bcc09090a3012920c5310ab63dfa91dcfb70d0a3eea908c137075d47b61c492bd070d46be096917d8ce611e2834c1b7097a14027c4c5c109a646027acc0b72645001e317828f000d3b1e33f93609cab48ec6e64e2d80a24b5a2b7c56f0402436c0fd4e298fb615ea710d2b3218a4ad2252c5af094a0f7a70ec09f0b6608c270ad4a50875384e04c83fd07b520fe41f8d589c0714447064df78a36144c2cc4df3894a16226f7c54f0cc136766ce878a9bdb1bbc3304dbb893e10ea6d8c29905560abc7a74daf9b5e0a5c15490109b5f3dbc1488f589b4706d46cacd952831367e0e3812b05ea4ada17cc67505f136563e0876d037e2e426c7c4cf108535c60df834328cd35ae173943c9ac3059c19d81829a8b144428f86609a6715146ca4acda58a2b349f88abe9a63156c5d34d0389f64842674c63f050d335e3968e148b9b144c2e64cd5826e19fc0f882dc997f11cc1d7418b9aaa2a4a06cc039295d034e069818b01b132e60cd81a902ad32c605b92411a4932ae287851b0cc132568be912e860b0cd41824b2ba21a389255ac73915692c9e06494a51ca92c961168097275d2c16006822c94fb19d434f4a75836647b2502c4a108692226a1494309083240447e80269057222444380269047080c78b481390264e44538481385de0bcc50f47ad94962ef41718b748f4716142c685288f23335c666477f8a46145c2ea47559d5a08dc76846538a6250ca316c44108b23c822bbc57718ce120c53845778902123c53444ed8a4214542e644978a3214442cc43b383b251da13ac2ef0682193415842738b261d1417b869e84df02140ad41ef9d8e3c2a0aac363105605546b0823d046e37cc6508d9e82ab016c6638daf0422083c1068def195636ec2ad8051056e07bc3c8875502aa09bc139827501de18bc6988d8b1bed09be674820d1b76331c6d7828f228237da0aacce900b608446f7855b198e36bc1068dbb056e083c655805103de1e443aa8155228237dc1478b0482ab016c1088def0ab6331c6d7820d1b760adc1078cab00a207bc85988170f22204c0aa826f04e203bc6988d8b1bee1a1c2978653104615da0aac20d00b60d8c1b283671b7605546638daf056e2c9c195882a82ab36ec02d81a906c6066c1b28367164a2cac15b82e71b5e281470f820f02a909de01c8d9683a73e2422d844520d104f60dd81bf12d9001e2ad82b70af6205c85987a303de001c13b4089811235c41d9849703a637b409e844f1c5a4c6470e43b3811208446b84279809251ea0e9c089174635c209ec465089a38846a240f188d24ab2044cd030c5a384c13c8cb9076637b429f803506e6074c0e68c9509da0f8471491e307ca1f1c3e787650f5a039c03893b9027606e48d78d4501e204f43a6808b01121dfa3d6c0510f9608146c7462d83a64d0c6d182390f5a35ac714427984f2340c2cdc09321bd0ece68181d3263238742a781ab09f6067427c8cbf0086384c85f92c9233e0ec465c8d4502ae380c0a083b308d229f41e38a68876732e498c8e1d021606ac27d819d09fa0504234815714e9074e0e982799b4608e442041d39a0638b465882af01e234cc9a18e1306ee18b429e80932636166c6d892f10f46074c13c855707660bfc66a8d8ea5e30abc018853d25e1166e04982af00624d0c70983770c5a14f40e68309046608b42cd8519049e363c1d9878525e10ece27d84fd19c6157c2608e0307660e9a98dce2d196211946f64e21a6363872658cd451962340a6ebc0e723b134ce6eb823d1083340c1f08e288f5b08e411b8e211c5103c607880ef0f5918b6317862d0f5b36c499b8e1c8f531bac3768efa8d9b1cc42df948d23a10c1632686a90e5609a4172830510821b343d484571a650c163d687b10609180636587050c01539e05a877ea9cb19cc23a54e386ce17cc39354e19c7e394c14c8e3aa9bf18e48a554dd89be047aa66c175299952ce01b94b2a9b702641ee484d909a1b2aa5dd4c3297612c2a6cd2e721ad535e2a485cca9a705dc8f0843929a553560bb94d38d7e0c82426c84d0f860dba876c67321d953462a78386a9770dfc2a494baa99f528431c8635035211e26a4c45d1a9153360b880269a8711546a154cb84320572a64cb9f06d9531e0d084b2a98b1acc25951e182ee4782a61c6b70d7614a29a8c00d26a153062b186770a5152fe13180a8a97b16942d384aa993b117464e4d4388ba350aa5dc5a70a5116863078726811b13d4278808d0b420f4aa5cc745296f19cc34b43b5876a0e22a5ac09523b152ce04a8026a963003485d43cf89ea13c42ce83ce872713d42798392a95f03f4013525f80a60e52874c68b0afd3686251843b086e19dc928407780ee43a22a3c55b00a21f1c6d090b324bd084e10a85471772084c0ad5473817251ca3e2c1c30f8952b632a86571a5d52ae1b286750e4d4b0e04f92c2a953019ca545091a12207eaa54c56f0755529e33d847aa4bb) (ReplayFast.packedGroup 6 0x2ab2445c5f5276d171e0e185df10ad142e28585c68993314457484c9189121fe2ad85330af521f622c844320c910fe22a8453087e41aa43ac1b7036a06cc4de486f83b6076435f832490d706d40d9885e895b12cc25686b309d5036600981a70186031c0ae80d902b121a669d836890af1cec993483d8382482a415c4cb108520462f08b2b280d14862f085208ea338f472846678e2e1bda292c74726f114860f4824c8a3b19d416d451584620c8a276c02f11990e0638a86f686ff05a4263837d8686373a1bdcf2d1e3a3c3219dcef307c63bda197c75100e1060633388111079029e0dd9418804b43049524021816e21fa00dc33b02ce042c0c040138036004ca83950110d5006e1be8381002611dc0cb80a726fa1c3428388948027004c0128515014e006c0109503065e0dec4ad432f8a2a029c00d80212a0622f4012801328062534261832e86f74db4197c11d06f50086197801b014e0084009837f070221d428e81c70a0e45b420c841708161c2c05284ed095621a4240892e8a3b145443e832e8a2b11fc197437b814e0dec1c08117a1123dd422290648037006c45a85210a3a1454292888d014e00941bd80130702045c08790891eea048621f8f728037029c01280131152215c43781170e8e102c2838195249e120c012801b0042004c448888b024220aa458cab51059226e05b91f690eb1204493412186fe0e0421483c710ea116c7c040a7814e048244bd33708b2110481d486b891a21aa05fc0bf08112256a80950712b2123c44a488585f609ba43ec48112b121e639d860690eb0dec1be837f070221f2437c483110921a643788b3127221a449f486f913621bc43a8879078e16f444b489b91360f1c1be837f07023c3c2348f14913722e44ab889b12a122a6240891a91372e045d8891711a921a64348b811762245c469486b8916226a197c8b5065e250c4918417128a1064435892b1152102c49848a98366177c05b8cd701aa25243b391390fce250443fc3c723090cbe29285150a421474246848b111a251c49180852a110486090887f065e22d2451d0550882413a42bc47f09062252197c90b10fe0cbc23f88bc865f0dfc1c0832f227222c445c84291152102c4598415878e3c52197c8c710ae0dfc1c084e923c2105419788a2912f0df41bf838120f611a483b487f9216225c012837b002621fc461811d1ecd24ee3168f0508863c3248dc4831135230e0128013070221fc220811d1ed1225e1a1841490ff0dec1c0844508b6412243ed06308d2418242bc37d07023bd42348ef88ee34b643ce412186fa0e0423b81a706fe4df438e8409033e1c5425981212a0e540493b80250036008400988c3112221fc44d888b06be122c44a8885082e106444b887d1056215c2ef8169078e06cc05b877091870df41c08477034e0dfc9be871d0812067c38a84b32a0e54040128013091e254c49d8117118624bc08783c71d15243e33a869a921700941bd80130702242c08e884e9217149428a8dec834b069439349078cea0b5a068c18503660342482c0090fc20f4a47cc76d1c35151e2a38dcc84e719d413948f18a6e478a466d12500e1229e38a870b0d35157e2af93f490c31a64420c7150de91fee25c816c882b2184012801b0042004c47c840f10821fec4858415123623c40cf91df121e0df41c0847f120d1fee8ef8905121e245c46684b9078e38943f487e70ff6200445388310dfe41a28efd4ff10c3245c132801b00260094010884110c2477a478c37f07025312430d227121e21840e08917119a0dfc1c0920129ee1d9c11087e711e23894a7e550b8382035220ac415114d477e482840d11f135860e08913a3be1402480c5e12301105636084150c4213b220ad50b2a1e2404a8684151225240648781b70e5e240426e8917119a0dfc1c089050a02200440187e70eee389448591e11ac1543ea85890f036e1cbc48084dd0d8200841bd801306fe0e040528a2b0a02139c40191e10eee35866b088f0aa1b240448b88cd1702218420788f8aa172404a8592271225542e48b88cd17022184a7fc41911f144e626f94029b630d2489c491784be245a6d7cdb11b5d53ee2ef9180a25307048c05017a25231fa7eccfd9052e405aa01c37f07024b929b6c4db099a22f2913c41711f1245e1308916a42b044c328936c920f11dc4834917a9f6108448094fb120a244c2ef8861122e4854a01882d244d500e05b876d01a948560d988a6922f02dc399872d122e246c2cb9403114e01ac0d994ff01ae485448555098b2e500aa83c37d070254160968476aa07071ca3c55018ce64df2a7fc37f07021acc25584b509be1b0c48754fb8bea53eaa7ed1e1121553ee1be837f01921022a7cc22129ef4a148f59334814f039c0108013014d1bf606486fca9eb098411854f38c8210d2a5cc591297143f687e8eaca9e3136c57b43038d520c0aa77c5490ba153b6359843aa9d700340bc54e99eda3f1c157905e9f5f3ebc1558dae9f5f3ebc7a182951e653ebe14982ad1f5d52be37286d90e4d52365c68491143951ee2738a2aa8ef15ac33f92ce8d9f0cbc367511789aa06dc88b54678ad619cc96745e98bd2512aa19c5a30b4a1c9aa18c6390cc14d7e9af89fb022628a2a14c73f0d3d306e52a8c1b184d4d8608390d6a6474c8c9b082e705c62dfa640c48d1901))))) (q (q (q (ReplayFast.packedGroup 6 0x7c01183270306217449188a490bb0704011832707662174900876b100e1efc92d9115123223bc35a93a283070ecc011832711e622ec43781b32402252c3b481690eee22dc0c148678eee527a42ec1c100460c9c1d9901724011ece3cf801f10b221c442e886f10da12f4011832723e2217a3cfc903003e008c19383b310b2219c43881b702ce088499a87a10f3e20243d991f50dfe133c2804903803e0ecc4818935117608840d9933523d64802481c3b3016a008c193891f1206248e39e91f6923f53e41d9401f901e248c12380110a2e105c85f801f0146247c0ea81d903de148c00f83dd004628ac377845906f5358e2a186609aaf01946ab4d51816e06fc8fb83c71a5f035438092130ecd1dfe2ef877e997f3f2414d8fa4818f031c01348d9868647c2354c6a911b12f16377863925fe458233bc4751b2619dc14143979b520e5a5c0c0bd004d2cae35986f48aff06dc7c4457d8e3a1c3c34c45098afe14242be4ab5805635fa541c5672901281686291ee92bf081412e401380264eba3d1c0130f45257600994ba92b7004ca5949598026530a4abc0132981255600994cc8b07004c2c143a180260e82183c013060d254e009919492a3004ca47494f802652b24a6c0132855252600993f88033004c00c4947802634ba4a2c0131505250e00991509283004c91c45e58026179249fc013225924f600990ee9273004c8854133802604ca49bc0131789175e00985d6804f004c0134529802614a2362c6c5134d239ea438eae913f076c0eb889f11cd24ce11c8eb092631644497c673260906960d181a4925b0d3c9b2492b837e0dc243ec45510f91b3e39886ce90f3178443c456f864e3eba033c0670add249e27d94ce9143094c450492386b2008a48bc56b197d24463208a048ca714fc32948f58a66345203bc12900ed04f60e1813c80eb19bc03a48ed8e7a516a062c013048a0ecc06248d58ace358a450c5ad21b921de22e943a90e706d49cc483d8b264dca3bfc5c12881091e28b852325bd04562e090f481571ce441e4023804621dc0ea85170a46076405588ec804721dc12381db03b2008c8c188a10766007c00880a304420452123c77f03b6076401191830766007c008824711aa217405182211d89091e01180ab03b607648c181d50a2e148c12388ef10e623b646394508eff21dc06681d903aa007c008877f01461884a2848e58e8647123bfc3b3019a1dfa462c9151236239a44fd17f110122762f0944090ef076c0ec80232306227a407c3b30eff0914132424783b20cdc13181d50a2e148c2e89450822b07647624023804607540ec877f01565142011c023068a0d3c45240239232008c1a188c480470ecc29381db03aa145c0ec88e5004623d41108ff31f3e09a414c88ed1ffa246c32d402391ca248c16f891903b607540ec831d02c223140da83690f821dec0118ff31f3e0a5c0be402392460b7c48c83b303b6076418e88c5036a0da43dc87c110de2554278891711da058418f86a3122221dc1b0802305f6257c39b8669101e1784131895c8047246446281b511ca0ecc1b0802303ae004444e8115024604340c982471e8d248e1d9891903b60764493822111ea21bc18e891712aa058447688c509e206d447282e1124624a63e08368924f24640ed81d703b23f847f98ff5056e23b448d917f12be0bcc44e49118766076448c892711ea0cac110891111da246c0ea8f9f03b63fcc29385170cb6239414c8ffc92230ecc0ec8919124e23d4195822103b624447f94927923206fc1d980b5019a0d840ed801f03ae0764008886f063a245c4aa816111da028c46284f106863adc76b82b7057235441b4492387660d840ed81d703b20b848018fe51fea0ae412381929237076c0eb82f7120d245e0ed81d703b20c7c18e871526a5244613488e491b3059c90a48c3875e0f0a1d9c8c304be0eca44fc89f06620d24450489f91b20cdc44f490b825a01ca484cf41051a3eb2464c57304390ece46188c90766098421148fd86b2526c1a848d78e6252622c5c0b70b15235642f885d065a2162468c5df287922de45b894b098622ea45bc4cf096e22da439c32b06862282432c1d503b21d4220ac1bf28310ece461886504c2097c29188c9003e0f7428b93e70ba221cc20a88d10b8223240ea81d91e363b44756823711aa0f1c4338903037e0ecc94c48d583aa3ab40ec8ed1046e2324499886d28c62422468c5170022137c85d8a2a882b148c28b85d127ce007c1ee89370a4e008c0ea851703b2004485d8a2b03de110426f894f08761052439c8c910e623240ea81d90b8223447688ead046e235449e94631231235646488d51206177c05b92471149235690b81bf076702bca2085d907652346433885f10ee177c1a291d310b121ce439893712222574467c0b7242d2196461825f10ca230c9f388cf04c224b2467c8cf0e7623f2467c8ad1186232449485df016e07540ec926d1d324a6447e48cb8bbe02dc92348c9819217d41d948c39192099446188d70832233a461c8cb11a2230c46948c991a2230c46588c911ae234e26591f09193105c46748c784c61742461c8cb067a232245ec6b30ded22e626991f0916b1cb42df86ca90df05dc43748b38bde0972454c8a9088211147ae48a99ebe116c81348958e6e162a448c013060e1892446c10f0222) (ReplayFast.packedGroup 6 0x1a1c29780068bab25944a085d49f5b1a044a04f9f978e0bac52c4f8ba5ae221272cc1431cb139b6a068e6c9f1307a402d863f059e259429448f591ea416a7bfc4ad09c53dce3b280009edb1cfc37a4f698e2a1c2c34c4f5f95d60d0c5fe4f5d808643427adc139035d3d1e81182af1eb53c764a888a49e3710242114f158a961742787c8f70a513c162988f7e9def0abc7804dd580a2156c6ea4ed1854e3f224a9c56903f5185e3a286b50b96254439386170bce254a071d3050d3a15244a840db81c6036c0d74ec98a9e50c2762cec512c6044c4b04ec5821e04444bb4ead9d8a3ab42968eaa9d8b14cc29c8f289d634cfc140812f1c453a8e49c86f29d372e945588baf0bbe46aa74cc2e5178139d617489a69c7b52344d34d5592aa12ba0c5cd5526b6062a5e9cc1505ce2f4a711c51d05b6158c2cc4e198e3612c240fc53d103d382e705915696c72de451182e716c5385e2eb84769c2b19cc9bf4e11813a02644714e0ba51a4d026fec63f050537d67518f1304723b22254c4a903490c6e18d82349be3420c8dd93148977135425d8ae69bcf05bc0134db18d3619bc141447388e648d26d7c09d07bd36b617382f317a136a670e93069b2f0d9409581ae9b1b4c1c9734cbf9b5e32fc79b4d7f87aa1aeca6384089af31d0c26f85069aaf11b425084a31a2d34fe91b926f02ad345e393808928ad343e0e3812d02b133de062825c99e3093c70e4ced87f2463a674c52f0532439a031c06300be06ba47acf6d1cea414c648875f0f1223d47e3845b17464132671c52f215d33766ef82991b59330e01c8a4e888f330c2238f8b08be3dca223c44708923dea661d3a71f2132d604d81ae993749ec61d85c518a931b617d815a97530f741ed85af095d2c9e2a48d171a8a18d431b85a10b9d2c96339869e95eb05cc0d74659877211ea312c659150618d431b8624950751bc32c40898112355a534c0891505168604485a0912302244484a5f81124daa527c08923b5259604494329297022470a4941811252ba49fc089164924d60448ce892470224a714277811209da48fc089283511f6044847c9233022469f4915811251fa486c0892769240e04494a491ef0224a5048f38112520a477c089212123ae04494aa91d302246cb48e38112436246fc0891b19189604486248d430224350463f811218fa080c0890201236e0448940918b02248eb48bb8112440a41cc089107115a60448568914b022449f489f8112435230bc0890c2d226604490ce90e7022486640f7811203da393c0890e4d06be04481ae865b06d419694c9231121c60da833f292221ca431ca5308fe293a42fc6f10ba5216e4a8869a8f971d1ca5b47239c3a46ea38fc48b09022ea238cd42308fe123452f471197ee121c52446c78a36197a076c01d04650226076932d011113f64b282e112cd13ee141800f216113e6114832289ef00e40428a84898300e408e443d85c62f0220fc46921d5106e0a0915c87c302dc2ef91e48797204c6068a4b05e22dd21e4c47f091a29a21bcc1eb15fa12ec57a41eb897a135463640ed81da13e442d81ab899e12dc57a419d8a3e144c2e840ed81da1b1c20f40ed879213dc27e841d07c60f9c0768df507c233b2076c3bb08360de420d83c901da13dc27e841d07620f8467840ed88360f2427b84fd01da10741de83e1193503b620d86c7083e13041e480ed0f9607ac01581cf00a60ddc27b84fd08460334037875d0e9e4acc1e5874d07c210f2076c41b033a4d14076419d821601ac0d5871109ee13ec0ce871f0d2e055c53f441b88361b1e986885e883f106c1f08cf688370f2427b84fd0d8e218a1e4c4f709f213f42fc841b07b20f2431384c10c42218c70c80e710e214b420f83b1077a37f465a80530982338c2bc881710361d3c3b180f1156a337470843c9879213f427c841b07b213dc310933110c50f2631083e707c637d41d88e0b077a330c31385f909820f245d18d788793338c29983c90af218ac40b874f01e2459471143c986ee073429985790792205a20dc6210e461c6442f85b510c6106c4388e1907c637d2438c3e907ce379a20dc0430a22434c20d90d090c7343c1f38cf690bf13e427e911d267233b41f48d0e90b713dc27c8df115ee12fc585480f816e46da30fc5f509fa0d9c59345a18c3e16823d9c48b091a284a3d0c025255919de33b813108ed075e0bb86bf260e0c8470e90f123c1007e0eb885b03ae007c46d87a10e761cf4471841111bd1e861d980b500460c9c8fb4527844202d43d087c104961c04a4a41d7901e149c0ed81d70f660b7c42f887110c6227c177889922fe23aa431c2b505ca218a438c2df10d7164c34e485f85e20b8c17688c490b313448f847b3901e149c011832703b607641a883590d6a1d04a4d81610c421bcc25a87b310b2217c43583690f821dec6d847b380460c9c1d98871114a06fc3d948b791f21f02438c1b3076602d4011880f06b2149c1a886b50e8207640ed949b0c421bcc25a8161064e4732437ce9d1de20a6476a486d855e3d32431c8eb05c2245242ec6730d351e7e1478e9a83071d4c95582b50305149e29385170cbe203c00f8023064e0ecc48d8411081a218c3cf890d11d206fc17087b3a63e0da23cfc8f70766008c193873d1af51df60d9877c830715ec70b8070803f0ecc3d980b50f3e)) (q (ReplayFast.packedGroup 6 0x1cfca28869688fb182423e4031806a00c2a41c70523f552063a38696a8ff1cfc37b4fa386ca3e8aa3dc80b0e4d51169db83dd07b61aec8304dbd862a36f414344a5894a1022640cc81288a2a32640c48319012bbe26784cd15dd00c60188e86a8df1c5438586969c6b4b0ca6a8e34a8b7147c11854518a921b7c4b285d098f331e4606834715f5173628f85cca01f25a44eb848913a53dae7b582a905223d527b5d00f052e3daa149cfa71e720a4c7de4ea59d4a3a841f18ea88d530d0c8fb4335866a1aa206cc19901b1503635794ec9ad706ec6b550b78ad642da553c33d154d477e0d491de83d7134c0f5495f8bea257a1d0c5830741472e321940c8a7f1ccc29f4d7f8bda35fa097c12f239551261de9448922f019448b543b893e14441ef801d0a2610ea9e8c3090a2614449e88232a7b301fc03d8083003e009a2b4c1e90ad124161bb89048ee306cc3b84d6b8bc235aa366c3450d993d660e08f589b4304146d04b1589ae2c5298dc2a905563d92913c453244d4246848931aa30f098c00f9186a56f4adc606522788b2489a88ed43b28a20d041a38ab0a0d74f6456e444b88964474835545196fa0d3456c543b962a30ac19f8bb2a8670b5416d81db20ed1fee58e8b6b16f62df43fd8b76a78b0bb45324ffd9ffa0b849e252a385de0b945de4c6198e22e6c1778c0897830bcc1748a40947731845e0443d887a4a8c51382e114754a8e17382ed16c928ce95382e105da28ca78ecf1d00264a8a819c3e520654e9e9d381aea863040c0d74a8b803a05cc5454305970a30f45f68c3f060a2f225cfcb9f030950ae37d8b2b09c54c462458bfea4f7147c2d893110e4d175e2eb8478a30f179493d517b837a292a724ce4907ca3942885d17b2216461c22354238996508aa12c1011295508e26684cf15f94d869b08a5aa83719cca144f9f9f3e1c9aa09c7410df150361868280813b02741ed4371836a0dc2a03c8f72451500e38b86f8a7f31cdc1b549578e2a255a9fad28d0872476a2b4c05b0ad14f9e32b85e491230d9433a8891196e01d436b86570bca449270cc1a31c314ed611b8ecc956f2b7c5548345156d3d6e00e809d1eb52b0e19b8aa886570cac1a18ac282df0c8c0b78dfd063d4ebe1b28133004e06bc08182dca74f25546d752db803a4b6a7adc8bb1eb54e8e0d58c6909862bda0d5c4cb035512f626384bd18714e661ab90f309d111f623e94a70a5100ce0198e7a8cf719ec2b8537f86c606ba9bec02300261bd2264c03f11d112ee26484bb099e2bba9bcc065025a0eba922c55b248a4aaa9b9c5331ba93fd67fa8fb1047240829b6c519075d3b3e11c8ece8eab1d54a28536b9d8608ec770519b8a1e466a9b2c17709c504e616581389ff33fe411b9020a6c3121c61a4937926e009c07b8158a6b716c41175353a96208b29a0c23d1dc116262c4947aa6733b1ca548d92a66f3bbc74e82391d854cc661c91f117e54cb60968680a64f0e2400682310a220e1a98fcc3d0c9a30fa566d2f715994c462b18680a5ef0d0c1a7833717d54bbe3a086f48eb31d642af4bcb9796299451982e914912b7e19e834906962b7a86cc5c90b9624e47d14dc18ce604e25e5cdc105ce0bcc5e54dada5ee36b4a098a4a9b5b36b497742d9a0ee0b62866d0d921994c36023947ca3bb026c8ee5303a0ee0b7296cc46d0e4d49ee2da8528a4ef026c119526d8a821742929ca1116a62d5a927ce61035d48e69818c388a7f1cd43958c8e8a7714ec29f94251fbd437647b865e922b150c36b89148d730c9435c90dca46b28449028a76a44f42447c84abd85de0b8455e522395ba2aa41728ab897530c248788ba90b69025604a85b4a42b1c74387869aa4271ae435e87a2a3eb4d8486d49578b6a255a80bd017127d47964a88696a3c725942e751cd8b6247328efc0ff1bf9476e35f9252a3af05bc0d780ff0649414e00a9052a3a702241d751cd862208ba8e2c90322bd46de04483aca32b0074065490d91ee197c287868081b7036c4868178a3131b743598589145545962b488eea2a32ea451546318c620a0a867c6dd219d44e687d84349f4741dc393429b9f763e8c14d8f34a25b02241d450079f72401c7b151258e7e23aa33bd0f10ced44762308446a217111c232917a887b2df421e8a529f3f340c33d85289d333a6461449959332258c173899498333e7c618486390c612342418c189fe7252c4274c8b991601c25e0cbc11fe630a2881c1871a9e4c446a950f5881a463a877c46f035d43ae0de8966a1cf004c2be47a18a5e1a1c3d050dd8d7a14a2831c36714d2447a72fc51920c5050e0a281431cbd43665b481431c71113e22784651e414356080915ea1a73a1c74a844d1d19433e3748726a19b2da472050c58d0a3bb26d6cdad21893a2e7438e9307ca3a2a862c2eb177942be2e29222a123116c22e845720dd41ee53483aaa0ef19f433c8528a0d309141d98367044e0c3c49b81aea0cb147c14345af8b5e1c9a803c297200d418e28f8680a0c31a4434a8726a0bb00746b3505b8d021c9a829c01d0271413631f8662a03f0c3c1a85017861e06ba388c71117f5400e36d86e70e4d3ff65dd82e517fd3fce1758a529fcb0d3c52c4e59828a3962239c06508e53f8604b80ca9f5f3ebc345868920b92ca659482e7142523d647a90209f5f408c342901e800f) (ReplayFast.packedGroup 6 0x4be313821d023604bc84e832a9657456c5c6458997e630f41778b84865718843138589023604bc8e387150cf24bbc10e85510cbd04be0978ffd177504be310812e847f0caca0f8ad0825f046c2c48627043a31e42c48b2b096a0c9c313821d03ba046c20b8bbb02b645145dc851306a208fc0978dbe847f042c174866323e2526c911821f047e0612595c627043a162408d8c790c4e08742c487410236105c2718b2b1b16056a84ec351025e42728adcc4f05de2fea84ecdbf02b54046028855b22b531e60ad8d8b20211626310811b0c4e52fc2c4841728d608740ad83591b1624ae77984591e01162649594bf0c4e1624a358c7906b23bcc275909c98f30d642a3458998f2103413094bf02360d648a284eb145638742c48acd205531e61ac811b0c4e52fc495821d02b6362c2a38c7920371a243458f2a925752fc31385f9203648d449551b9a84653c4639501b8c4e087408d84eb082e056c1ac8d8b28d6406a808d1b90df52f461708bd085d32f644d38b7d05d22d927a7d011054e0a3c7a750119ede0a348084e9987aa138a60ec9390de92f565ea82e118392f6674c82e105de2f629e3d077238d4f1661e848118694cee1b191c523c13ff67fe933aa54730349518b74996b025c65a533b934e2d7c1748b72918b2314a8e52a781f624627f2d1db1c3a47824ffcfe513fe27b27f2c3431fc9265600791c48a8f3bcc75b8efd0a8e390a27ec4fd1329046e5dd811b082e3c141398a329777189c10e94bf1dc611647788d8b08b63a0a519d2a7146629241718bbaa2430ff40d7484d8e6221324ffc34513fd3fe633891209e0b3c149e393c5134d2816502933a85d74f8c55c89ed05d62b72782d3e517fd24ae7828eec916f22dc4954f059c823b8c0178eb50ab63bb47828ee2951f3fe4a0a8a8f14a5505617882ed185148d67718eef07d23baa8dcd0e1207f1ad41a8503584c23872819d159260e02722c4d3070b120c8a815d09d1de5409660491b918e13d3614a82ad1e993fe64d38b7d05e6289a547c2ef151d3fde52c82f118613fd67fa902507d240ca7fad02b207e0f8c81a450b870a142c7824f9d836625b25f8c33717e12b2e1a7833915951ece7fb902a8b2b3fe47ce8ff4823718842ca811b0f6647a498282730ce61c46519871094730b8451c47b38b2a08741e1840d246a046c130826324f229fc78b8a3b13561cf43d980b50d524f8a08dc11b0b2a5054aa0d305296719cc38c5415a3d2046e2ca821d0786103408d9235a3621a74978800b03cd046e53f8595081a08741318931246a01145388bb90236144400e922b296548d64988595081a0f0c130826324f204f45389415064e0da43e087ed105602a498083c5219a48d2a0ac0a92a8129c6a0a848d091629c2aa1c34b067a303aaa0d30125a64daa2cac5930b2a47a28add15b0af1406e81184592035409681483e7204902960529300aa7f42ec007894aaa7b240c21a553b89c64714256471f8e3e269aa9cc9a70916123c51355378dd6174aa9ad26f02b54d2e344934aaa47106405454fda9fa227aa6fd4a92a455156231828288fb04b47cf847d0e3a537ca2a5531999654c2a99c04711d154c6a8d83c2aa5f24343935379a6f20f0aa96c473081154ae0ec94f8a30f066c0d4815ca2431c543379186874706648904069874601a2a94c565236d549e8d0815aa8eb17d437e80c928e9549646f8528aa473c5c1d38d850ad60b6aa90d2e3270a0972a8fc5f501920972a8ecb230a5143d687a83c2aa371c9c5348680aa3341dc16b4f9d847608f47ce551794de16fc53955158b5a16c444f536ba6d63bba7fccff91f714d069a08eeea5134a246055513862a05e29a0d3411d394436940910d1a4954463df882127bd43168628ef0aa1f0cf48fb550da31e0f0aa84c549033a197aa83cd25240f02dc9035501812653fe12993b0916322c430154f98d261a3ca7c54fd8c6e1b546b154f9914a23dc6b148b5916a349a9efc5bf0c0522d638288b4a44f040c1914f479e8e3ec2844c463050937c614190f127e136a66d48df09bcf0c7c19082271bcd04869ef8c8c8007000ca054117a112045c22b8120a123489c848481197162e145b98b1f171e20445c34bad8a66156c5d654f78886117479e54ed928609723aad44d0ea90c46188835298b3317462c848914cd538e2f085df153d535e089811113e1533e162830b035d404e7d382ab0522404a7d3cfd1052a3e9a824d0491fa1533665f904ea093110c7e54cbf88b2110c824456f8ade32faa64c3c918c6120c53654c79ed63f125f3c5f517cd53164aa84b2a9871a7433994e528523b22a28c7210e261a5aa18c28522aa2462885c02708c703fca18444ba8a2174a223d10b088e118c22554c18e8e1d0c32e4a7d8e8e29f2a5dc6750d2d52de86a884ea00b1c8438986989f6f3bac77183e31dcd3d867b08fb7052e4012a59c3dd260152c62a489650da6173a6e1c5ab07b136ee6e1851f1b7512a62549424a95f2b6c31d937f820603fc9bf8280a95b16ac1ef4c6594de31942448c74a9571cec2c554a78e7e1a62a52c01309c9528633085afa2aa23da2d5c5ab0b5d51ee9db947aa9333514a6b539185e64e42a4ac6d728dd524636a946e982329342438c10a91f22948018022a91b0d3c1a18b82a6c34d8461c54878b6216b483046098ba6))) (q (q (ReplayFast.packedGroup 6 0x13de987819d0ba6424c6a580fb0cc613dc462854125c61bdc8ac870d033e45bc1324ac382320412507d14907864a448e94105820a02140ad820d020a021465c908f23924524662819d0ba6283c561854b0ba24e142d38f1b0e864bd499689649587213c9a190f122c2101a507c105010a423c0ce85d30ade096c87892e30a96213a444c26503e208742a095208c9f0f0c21183ff073a546a195c5a923fa4dbca2a938e84b70a0c140810322b104160ce85d3020a15348588ba325c6003c12d8a1705fa222421d826503fa199c7cf425b820a2e8c12d854d2162003c2e992e3033a0cac5078dbf050a4e4c223425b820a15342e890b1001e4b8c0ce864f041a1534858800f25c606742e981fd04ca096ca9092090509193e50b82fd05064f2c8648be9154e193caa54a0f841a436c362425b83e20b540d39520820b02a40828a1705fa551a082c1050a96174c12d95390e8617441b289650cfe43ba462c21d117b07c413246f7a5c64e14662819d003e0a147c488c503423d0a12dc54b2176003c2e892e3033a174c2db856f055a3b446df8283050a425c642930722b21d0c58581a12a42435c5074105833a174c12d95390cce0cac50b82fd111243c421d810522c253cc203caa715862daa195c667080e0caa333c74309be22f2195c0a90656213c21a82011d8d101e3a18667088e1bdc35992e68657436c21a832a84b7174c2b782ad212e0bf412d8743080e141c2b782ad212e0bf412d85d30ade199e26f92e7109d101e156856f0ba61d0c84b819d0332141433386f70d6a0a1400e8d6728d9096e156856f058a06742e981cb04b6101c2d4926520ba0a12932c36524c9101e2b78dbf088d096e16382c506ca138c3728941190a096c6df9307050a422400e8103095a101c1ee52658d6a0c5493281ae84b70d9412d93092111096e12d936ea6370bd41414efba76a3bea7b7d0932a713d1e0f88f169e8754841324f37855a54e279ac68719c50ab61568ed19ede3cd47688f369e6b0a8414f8f42855b3d1c98d8fbb055a3cd263cc70d18f12f5623f8bd4990f07044cc4b139626131c643555d8846556e1db8408a6e307049b84b0f89a612e45874f6f85460a741528f6eaab346440fd555783f608727a7cf4f2795555616b82d527e71c349f955538786102c1d7503da0821a1481e5379838e102c9bc55519f5e269a9bcd37902b9549e1de9526aa9f0e8c8c3954d808a23a2aa5cc831ec955261dd821caa8f3bc422e8e82a9ef2aa417989e8a777118c13f50f7a1ee11d2509d3bb14252dbe5b789a6865b130c196511fa23e463c12e54178bbe1784506537fa9ee3f542228f429fb30bec08c416f8b4a0d8c864816f190b0d94163896498c7122c2408c62941f4f246428a0f0bc24dfca0b4b97973612145cb4f919fb23e4278dcf1b08494156222845d20a94bd60e381569fa3071c9484fcd8762364a061c01f0762030c2114f1b87623c6a70bc0fd1c2d2e6600792f48ca72e643298fd10a5e3f32827c2c7061a1c9a7b3cf67055e413a877d0ef134d55161b1827ea4a701741dc9456a25b0aac1488ede895304042544c8999122aca7e2d53d109d223e447912c99132a6455489e91ad62a925aac1990a0d25ae240896a96a715bc3624a1398e6131c6444a0fa4a62d4c5078a1296a7494c5a98b5480c3025c03080ca9f571f0c20a42959f563f1414a8fdc95cf10d44274a0f890a124450744bf897e2b842618c36897f12fc26c8ae6997f1c348a548a3997e228aa8ecf010d0a3bf28cacebd11d2465408e487d920621f2a86c2b505f953ce08c9342a99b18b4a6647fb8ff62dd2a78c5af0cbd2c2e0d58b0aa9cf12e42698ae6a87310041e1506b858a0b1c18c81a5035d0d1e5fe8c55068e2baa5b7cb6f20d5507e7e286851f915056205950c8187030c204515b8a7e1cbc39c8c92818f456c39340c38186031aa05c96528021c9a9f2c94708413e9e7d384591d5d199e3878666a74f2fcc19f8ae087031c341c053a388424f3420e537f9a7650f296dd439261519ee1d2867aa5b310d48af92db21f54746576848115c9448668f91209abf17848e84cdd99ba357a96bc21907853dee15482ab1ef5456e2b485f6a277158c4a0487da2ce128496c887ca0cf110c8338fed8d0a502a7f5cfed1fd543be240848f1445434e3428dd8895312a438e846d238912a64b29401238a12a4877509d943a2c7c5c78b731ad62d7a83ec9390ded402e7de900b0532413a839cb7d16ca2c845138d6b175d0c660d7831921112eae35994f29733194c29e853320e521f64819162887f10fc43e44b797562e6425b8b9aa0df04b423c8e698e1a39a2320d30725ce190243ec87d20de110483e4641863e0c7432092fe96174e8c25f84d916153e7ea8f84229cd31c5438e8f9e9757132c25f8baa9cc7198c141812702ad36fe9739307210536be73482951cc50d861b094e699e71524a6085071c561bac6794cd78bbe335a6c6cf3f055a3f726bec6851d5531e638a871d0e423e7a5ddc5a71b5d13969bf82828977488432e946b0976139482c49359b1a35f2466c5a707fa4e9a30bca690a51164e4d38a2105e62dda270d13b1c8904be2e4861681db16c418b80ed1269046e097811b09c2164c96b815a8b270874270c593025d114601780511199113e7f284e08657434c22784511e19) (ReplayFast.packedGroup 6 0x2040e2813b019a103c724814b035e4de40bb809d14564eba724c40f06a20d6435a8081038a4a447248a0f0dc6146ca5b500186a20d6435a80df05f602040e28263034a138c0bb90a9035e052c6218e49838a103c1e18a69141d0c6e7248e44834b1ba43a5409b813606942d8831a9fcf4e9c5c2453b956e488464d905e82bf14ec0af4007a03a40347f39059000e415a7e1cab70ade4002553d05120ae2a9c7e15001a306101a05ec0bd256d3f5e7eb82392001510e2a7838aa86b147c6a5431d91fa0c729fec6e9234d4f562a692e2a797138c37d52dba5b64eb490440c78dce1b6c8018257018d4ed686a915523894ebe3a8912303dd1b1e28786c6a75b1acc87d50ff8a82107487f938508114e6e011893928fd3dce76787511bea3dcc956538f838a098c47e937d833a13924a4c04b12914d2e1319508862b026c18a92f921114cbe9ea8ad89a430d8c9c785af1a414c561c383892386144400682310ea943be23190eea58b1b8c2d7921ea56f4e6c9d752278a5a14bc83a50339b5e3992735c315277536be6d78291055639aa55bcadf156d3a6e560916128d539d619e8349159d2f6e17082ef17b52d9e73a8b668ff7047c8b0922720661fec20391f11d3540ce1989032a44f489c1749340a547198c2898bb9262943bea2a91551bf92c6658c8bd1a6020dec9a590fc963343bc95b92a316320bbc5e852b7a56e1f149978485268d46ae7b592c5298d129e253809c897b4cc457084bd186d43be57b8c6f181246ac5a5509b8662426c877537b845a08bc9b6c01526d94de61a88363202d4dbe5be8343156144068808efe98bb3c2479483e91e45171e2e38c5ca65b068c0d0932ca6cf1c5438594b0a65b118c56d43318662101a8abc3651b2e118c8ab53158a36144c2cc9556908b54a4422821ca0cb0c248329366a61314cc297852d1fbd3dce7b987d8a5db2dfc4218bae9e433b3c3a88df500021d743a780f11d4e3c840ef92eaa2af026ca8944aba51a455c11986bb09553a6e74d8b7c98932ba45fd837f189141f62e98cc520f93b3e7558ecf1e51173697685cca5eb17842bf51df9cc645548ef52d99c3a53fc204467b835e118c33d45cda71236642e651ab8bc246aa913d32f090a2c3a875c1b50efd2c3e27f8b0f268d04f609e90eaa0d304f491381b913793e760d88f9c9b5308bc3aa4bf1a62a36a48414b9784a241a258ccb97134d1ae60ca86b895972b2c5f88b18a44f04f48758a529ff708e47fd436183720d827c1c3e907ca3e0a33bcd930ced193e10b864e91cf4b6496d481f91ce39f440f8ec08c9f188400f82192562193c2a48b270dbe1b4c91386910caa185c1e152278c9e3f1631095088c9f08649aa864f1f8a489c205946f196e01d421f867325b1489e7e286210c9e4d5410c83c328de32dc03a843f0ce610d487d83f908453f169aa864f0e7e0bec31092b10432489c79d948109be04643398fc4a44f18840ce93550c9e099417d92b10432489c2118673287204640e594b68c9f4d5431092b10432474c97a82f522da04140ce86e70db6193a97ac62126aa474c809c1192121402e809900a956f523455b52ed998a06749c28681200535f66be8eaea1d7070487551fb868a47ea93dc54d275937f6aa28dfc8c2f259430b5265882e174a913c9410bea108a904cb0b1ce547f62428ad4a3a71bc408249238cfa248a69dcd3b13d928de51b8a4c9f23061c6a78d5325d63e428c4d2ed2ab1276626a84d313b126264c1897d09a226228b7c19f22c1456e2b481fa978f0b8c5e3512d8d1638da79ec4411e79321e6438b7ca23f1c9c2b88958a1df54744d350d996ea1f145cd5097a9ee269a4cbc9971fc32ecc26b8b9a932f132c2668ba084b309647f0498b9316268c4cb816d133d419e3a3869ea0673f0c806828b2039038e30d80e29fd72b6425c8ad69df7165c34e4bd386ca3faa509cefb17a50f8639683e083d707ac5094dbda19640ca33dc09b1b7917c62f8867aa0bb13fc8ad505b8e8e2c927f9c731292d257e064895e9d6312d45154925803e098c4924ba986162ea2486c70d1fe50e5e31d8eb081cb1c3448640db81ca036a1bac375072d255e38e8956a05b16b493d4feb8e82436248ac6e312293e9e36d91889f13076c7c446258a8618924aec54912b93e7e39f937c825f0d8c09745cd8b9a16043a5905a9e8753fc0764efb85e64ff2594cb29166939ce77d8ea882f73b840bd8e82954f510c7394935926a16a49bd433186922a9c1988abe9da30804765d51f04c936fea7f872697d70cf4198834b17d52bd6141922705012b0e1a4833d15b1231684f902c91132bd401343e3a88e08dc1f18eca8def1164a1a462d8b524e3c8fe40ed81da1c9a27bd11f04c90416561808509ee269c082930f198a06742e9801f0dee1d0c8b68d9f0cce4d1475e86d90cc6459c44482190ba645b436c81c71b3e02140548cc5033a007caa9914b0e42547420391830656379c01482010c5a3fac82490671e1922269bc8ddb230e251482d46f795861bdc17a810502a20214662819d0ba6099410c8367268a0f0c21194390bea0e7486a8681128210fa37bc4f7158602144d38105033a174c00f86f70cc645141d19161080e3ebc4a290ff2ab91bde5618085020a4c3c1d1888889ef2b0c082930f0152067427b82f50cc64d1484d912d1f4d)) (q (ReplayFast.packedGroup 6 0x104c20c8327170f00441318b73170a28745c78b8703761dfa679c26304fa1d0c1ac427d858a118ca18827d249d1326193820d01ce421c075825f01be0b7c0088263019a0bf43418d3f19e613248e68d211ad612d43e289010b824362480c01104c641cc4218a1b163a06f44804d6ba9120d62679cdf51d9e33cc3a84d3f80220bf4341908704c6033420c84130e8e43bc6908b73170a2c7c50e8b8f16be17046b54d219aa6061c6a78cf38ab2014c03793091c5132e662d9335169531ee00880cd18f6119c53f47238e46476a63dcdf51d9e48f43a84c1ba0a6516a5eac01104c642bc00882632a2d2c660088c469627326ca744aa7819a265c2758aa6960b19cc65b4a0f98f64cd45ab47c596fe1f145d74927961e2c4a461c01104c6306a422c3210e2a51bc6e347fb86360504745471fa02a4aaa389c40f11851c0e79d86971bfa005c978463d88da15ac31e86808c8746fc2bd45cd9736265c8f88b748adb4d04174871f09162f5228ac70f0e2e1bd2264c309277507160ce8cc51f59049e10c815a81031c0c34640778aaa4792008c0e9002201dc0e281a9299501de074807700220d8c1a880e706c62b046724077881e071400881a902ba32e470f83630e4a1c4c1b382fb1d7a37ec1a8820d01020f0c03b86c7075e249c32f85110a9236a2040d345234214446d4407786c60d4465c8dfb2135004607480e70102056c26492d5038a444c8a2821100220edc4224011899201dc2a181c501020574095815b2146049c108825f222645141d1826311d2003400885150ada104ca608cf30b5e53c43d195150ea915b687f8543188616143aa93b129f114562a1826306b21b8c47e89150dae237c9d8952a89771ad43a186f480ef049c26480810422071412f815d025645140ad83a304c623a40068077082612ec28a90931d3615b225dc077082602041d181c5024e1324108825f02ba04ac8898263064e0d646bc8743123e43bc13184bb0adb2aac5b98b87170a43ac5c744bb912e1bdc14582a51dbd01de04083a3038a056c4748011001a049c264821104be05740959113228a01dc131841d21fe12ec28a8a0e89770844131835906a21ad425d85850b1a4854a4484091d323c7225dd2a30ad9049e26480810832103c2c785970b9a07140ae81272226372c095815b2146084412f8573228a098c32e94f1269612ec37187fa8b9b08440e2825f02ba04ac889914502b60e8c474800d0b9a1454849871e8a2b4eec33186430a3e1452507d3190ea917361d181c502b623a4006821104be05740959113228a098c1ac85cd0ada43c487786e9087d15b6193857311fa08c470e902d27fa2c62264c081038a05740958127222645140ad83a32a6623a4aa684c9001a087412f88ef0a1e146428d856d0462435414188fd063a19843639093080e5332330c69d285219823a5c54f0d2a521c78746f78dee4122316c74327990eb653483ac81370e9c9e7856b013514ee28d8e61250d02060738080895b008c2aa8c1c865737dc9144081a72a02040e2832b083212b45d18d3f07120e1c0cf800d0a22144c12f82311cc623f498a44ad8656104c20c82fb272a02040e28263095a083406f825f0c5a398c877819d0e8614ea316c0230e96174c3168d7923064c2c4a48157035e03dca7588e89293052c4a4474b8a7635e43a1874b229203e4474800d02f21ad469086f48e9714ec854874b0ea914ee32e853a8e9745849d0935b2a5e1bd2256c32b0826106417d93950102071413183590e86141c42f913d041a086406f825f21de12b480b8127025a052c9da884e895b44f41ac83510d6a04ec06688fd22923af483d8da11e42269c2408f7286570bec9ca8081038a098c1958ba301be097ca99929102ae452409384ad262a103c5078e6327762b6c8ef819d03ae4f2c3a54a0faa662e8c5078b050ba606742a592e321aa4b6a582cba30eaa1c7c2b7854f0cba42ec8b08b04941f138c27581d7141e3c542a593850dca169ca9d4a0f97461d5438f822d0ade24fe00690b8895b02040e2832b01be54cc0ab812722924a4412f821917460bec9ca813b019a12b48328e6308722b6c9c78513070e0ec4790871e895b0cac12f80df04322e8c04081c5035e23f40a59087264e23f470e81c5035e052c09390a906b20d445d182fb010204ec131840f07624b1425691bb16163e4438f44ad834a138c9da84ac8657086419544bba4521b842d7432b85f64e5404081c504c6083406f825f1c92283c20e832b2002403407b814b1d7a23a40d7800d127e05e425d86fb24321ad499686c72536452c18f83ad25b1400627181d720a24032507ce4904be083417d9395010207141318a0f06574d2c2e9819d1cc60cac8c1909a941f02042078e4904be037c10682fb272a07148008a0f01ee052c47481af001a24fc0bc87550462144428f865f203924fe0eb893e941f4a440ab8a0f024e146c363915f087d40061068e4904be4e5404081c509c6075c8009051829624fe49f8754a0030f0c20781c525224dec3aa4e4981be0bec04081c504c60d44724934b10be0674800814b035e407697f843ea003071494890d5088d39261a8832704be037c10682fb010207148008e49201a052c0d7937902ee098c20e813b019a12f45158c4307f2119c7b9500da522310a724d001041a3f6c1a8825f01be) (q (ReplayFast.packedGroup 6 0x3c9c1528ea891cf06cc89848cd880e3eba461d23b0d161a247ee48898032188413244718db6145c28989551aaa12c41fe83fb119a43542389002859b00444218c1129f6230a00cc0e90a82152400c8011063a019200cc0190c42174c36c885f0022152c2a685490a82145c289851101d2039c06f80eb04be046410e81e900b61a74156804b134e3ebc2038f5309ca118c16681f711110c761b2945105f902b64939346803300440738c8501d2152403280110232039c64280eb01be15342a485410a26144434e825f00320d44844822f055a3f0caa840198a9a1504074821d01ce03ac12f854b002204640258c8501be188428b85130a1e33cc70e85d30d6a02b4947831d09ca38cc33b8019119a239a18ec31d23b62eea056c40f23222154aac80ad1b7a19fc8014cf38a9a1504074821d04be152434e80110a96143c8dd8cf308320f0caac8a7f29b2019a679c5490a821a7400886210ba618b48f44c898d3a47a2642c5490a820d94a288a1705fa337a640c1f12a613126a3a8264983741ac2724bf197e2116c79e4bf19f96111479c4a8b84322a2a5c3c3b908492e064758dc096c3141c3a4842096a70f1c3b387e723592c4e0f8927122ae45fa553d5030dde1a72545c20502352a0e33a85249473537c6c94a238b4e53ba4a9c3b725f509fe13f8281003a4be216bd25905ae18ec294490da4ba36fa480ce7f1d2608e473d4033806200ca43cd40910f123ce51c8a22911f21e48d291149023204460481bb14d920460e1917a8f8b2ebc1768a8c8e53302453682ed173519f617382ed16c119ee2a18a828ca742948148441206d188e38794028c23188c308887c8b631c9c1638a5e8aff0d5427491e12196476a2b3c079228914ee0fe811a8993188495840cb80ae032a254c1b302fd026e94485c5013511ce2ef857e8867087c3aa441d8022098c84e43a7841a1d5218cc06f0fb64a920d2c1a5144e06ec5be406580ca004408c43139d8e311a187c5b104610b2639382c912a50b0e7428ef71d3d019610c806484fb10cc27442479ece3ef20dec0bf237505cea2c932e817f159ca1640bd9fae41fa04dc5c1185d01961068065013602fc0de824704fa0b0c16282c701be097c07380eb1aa606bc02582630ba606748448319260e05cc05e940b0dca482213ec24700ca098c06f80eb26f9091e05f809b041a00442b7830f041a02fc2b7809b00ca16dc16f801104c6097c8398247099e3222123c263048d06f605f809b00ca0834131854b1e2a174c0ce92e30b4a169c13e8af505ee321412f87290dca037c07380eb211246ec0de840f1f9a2fc496d41bd8022503c71e8e73067a06f213ec065017e026c10680110ade09f4187c2f7040234fa13ec263198a174c2a585b705be004412f82fd273612d4123c90125d906f625e94e7189106960de81c3143502fe07580df0402097c0328263013600442e986e7017e0bdc0d2840f04f906960088351299e04de7638f02817f019413185d30dce091c07580df0402039c12f885f0136083416f801105fa02fc207943f200619cc09b83c30952111a09bc40f04c606742db854b25c61394193801104c64f241a891db161632044318843026d02fe8e1804b04c6174c373801105fa10748e1819d0db6217c1a880bf28160ffc1fc830f2376475c48640bf834a387479d80be834b0d4427288fd23ae2a2c0cf8b80826f5194a2085e11699026e03285b7041a098c0e484190826026c2e9819d0e86199c12f943f01be06948358136834b098c2e98667033a07242db84e5026f15bc408409b80ca098c2e9885f0dce4f32032c20d0402037c12f80e701d61324032809b026e0bdc0d283b128de3db455b9342834b0b7ca378f6d156e098c5898997062504de3aa801116a60bf204dc065099203ac073825f041a106420981370e8e1f2c1d4808901361d5209bc4130832019426480eb01ce037c100820d00221d5417e81a5026e19f41d341a585fa04dc6a98d8505b9019626480eb01ce097c06f820d019a11cc20783b10ca60694a3783590e7e32dca448065122e4bc43a881ef035e013422c84a706f644fa189c2630a761f120d2c4c908e60ec4207831301d6097c06f82010022098c17e9091034a09f613e8ec714fd01961d8840f04c6473480b8a6900ca245c389872708de16b487b4473862600442398359296632da29dd39f120111ce189881e861f473480b830f08e6345a189c4c901d61064209853b0e8e1f2c1d48d85111e23cc00a801706b20c4c35981788a77104c20c84c901d6097c06f820100220bf46798ec7074e361429d888e899303ac073825f01be083400884c91a420bdc5c3875528de3db455b867b0ade2a9a33dc4e50cee306c33d4b878832104ca378f6d156e2e1a690c4c901d6039c06f8201041a004417e8d210eaa2d4e09b8b531aa70b146a941379d8e04dc6a9c315035d348600882fd0832364c6234b8784c62c4c5c34c7b802229fa40fc01123d1132610680e7210e03ac12f80df0402004426482b505ee207c63d8d21058a06bc730938314fd348600880cd1aa6061c6a793ed1a42014c03793090eba440c85992ab21421a142e08ff098f7421c6b582c5202e31ea6b5c0111a7f3b1c362481f856a039c84380eb01be03342098cf31a7e354c0c38d4f00a601bc3ae875f21661e24955881e9a7f) (ReplayFast.packedGroup 6 0x237c34f43718e760dc2671cce3047a08dc7a54ce39e8208ec7984c799b921d5247cc8f91ffd175e63c85d68fb7014455a86850fb6338a769c23b1da537b6969837a9bab127c96149119222213a6e6c5a725bd0c6602983189b7f127c3f58dbe9b771f342e08dcc86eb16741ba4d6980a200bc6ea85c1227d23e67d0823d1ff518162e0860486f3132c1bc452791f2149a040c6ff010121ce294893912ca1be23a5c63b1bd9154ea1d90bb001a003c6dd40bd8b6e3c641f2855303ba02f46e48f09047a3b3c77e88731d2247e4727802d03ba1d2c77682a3284e1e2c3b18d6907120e1c00685111e7a08c26b4c3b119223c423a5c1d91a0a35a479590b90dde44f40068cab29fe1d2a6b4c87308ba3a42439d1f91c9e34149378047233e46841d88f2b0a223c448cc91dd00a635a4776811902a221ca05ecf1907ce0f9483685b70aa6077479180e71eba02f22a9c5531e320f946e48f088aa7405c6fd855317463cfa7eed3f121ae0a0a2a9d017257640742a9845d1fb94076846901797463aaa78ccdc91e31405630a842481cb1c7407250139c3e41320d1c1a103453ce62d68f389c5b00bc7164f8b8b2e3e2a7ebd2c71fad0c3e18791ce9f971d0c7e544f18e3a13c2545c21b1515031e38e80c680670e0c0194f9d8a62489a09ed06909fe04f212cc1b71f39017e02f8258a01b098c7bd5009838613fc9e4801126e12ea635e8ba887c707741f1450b8a5a142a800c54329f10e5e2a1839682df168c0b74ff18a9e4372072c72101c93e2e17d8f8a983b008c60e4de78046379a7f6c5432a553f5ea7e913c8b9f098c7bd90c92306173a7e5c6b324d53ed61e2933c8e130d7c39586690e1120c605b8169078e12a43ba87e70ff20fd438288309f5b32d41184f9185f61a727c7c04721593e260d881b3036a259a7bdc01925c505ee0bd8eea970f165c30d8b870dce1d0c36f810504be3e225c3cf7b0c362e1c2cb8f8984ca3e0e0088a709ef7081430d85970a824e14971825f12be09740cc84230a0e3dcea9b91d29ee30a7450c4f698b4617da1d5c47908ee15ac1d54c4f989e1cd439b8bfa989f313c39e8bfe814700a405190869d2b3a5439d873118ed3a56605872d181d377e8a690710b693626968849f0a3e384c21d8d890201049e10d81269a1f085c6874d998d1605148ae4cdd9b923a52392c05325d24ab20d6c1ad0e4a10225f5c5412782166489d8d98919b2e141768a5a918b23344d347c9a1b63e2478b4449889223148204449889240dc22690288893427c224902683071f1c3e787c921661d940c1433997d6269c19c90d31bbd2fae1b18beb19b938ce10d8a8b25611e3e719908a8d571e3c955416b8d5609c40b54f67975e098c4d24f6583f24f1a5b8c67708712dae008842086732dc419c834516d5253610d815a91b7004400f88db12993d4e00882649e9f00441d18097019536c68518db09e9b099479ec24f04393ce6129918a8347067c0d19016983718fc60d4f219d7e08f475b4f1d85323fb2787c5a71e293c0e0ed92e1013e442a77bc2ad134d374e0178dd30fb638b2386c71d0e2a1c34005800f17011ab68298cb489e31c341638dfc86bb0c6c0a2930083030d7426186ad09e206020e2c1c522493b7e39f942a932b265485d4e699cd211d274cc199034e05624e3c9cf138e12144e54e7f803a00341138cf68b0315242c0938920c235da724cdc91dbd38f633a94a69c670044915453b841e083429d4e29841a083c0fe8dc79746046a6e0d0831d8d36fea56801d129536167a78f4d20123d926b5c3f90785359e011873f0b0a163460e4d3f853a4402690c0d52a1641a268bc6550f452106386884099e71b8436a88f72a49321639b868c95cf4d5c5734c819f6a0f947dc42479ef6091a624c6c70aa23c3a608c5190a2248c475149d393a6120c4b44bbb9f1e3e0c7ba83e71ee12e1e20c8264962707cc132425584ca095410e49558de60714238488983aa09940fe94ec908b007c4a182648db7312421046198c3233146dc44719ed21bca0e2c6b10d5e1e8a063c1a72a590066444854b0032031c32780a90c4215240e285d3084a10840e387431af2187c49d43819fd23e6414c8fe2838b04643108019018e080444483670a96193c2a685490a82144c2e9842508421d0c2fa80c9038a199c2388c1b25ce065c2828381196e11e46234471aa3e4b0c37e856f109e53cc30f843508de101c0ca8844838b18842a585490232217c84840c78032188413280c70032188421081c508e215242a0869d0c42152c2e987430db6285c4aa850509be187c08c88a892ab15242a590128db711c431085d30e8603242fa81c506ce031c00c854d0a82143c0f88f4724e208748618b99259e359c5c384df238a4a320e2c36708e2031c2a485410d3a006431081c70ba610843a18d790bea032428386db1626071236dc1c71a1e09dc6ed44718c42031c00c8424818f11c493287430a92150434e80190c42474c8b4854b018e0f0c03f843f255e4242063c4710816144493287430a92150434e80190c42474c283819b020a152c2a683b9043a5054063846d087d11c62a485410d3a0064310854b0a9a144c444836726aa474c21181050db61b9c4aa83c3170e021403d807f039611c25c3c6fd2586080ca8f495588460d9c5c3839f073a320410e49279dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17aca0e9363086d2fae30d8bea9e8710549cb8d249e8306fc8e04f3fa5d633747248445052e3f52467cc3317e630fc46789c29e630bec32e4f23825a19648894f118f861e72769d51111ad3a963d1914c9d0b483c2e08a709ceb1c9c3598ce49cd7442495d8bba859316fc8c041f99e423a5a0fbc1f903ee24e41644571a43215c44394e69842e421a719c01f04ca250c9a7425784ae0992717cdbf0df521de43b8f8719b921b614582a51c910a6e14d886d19ba387e14b8e4890db0a644364dbfa07e1bca196cf05134e2aac5c58b6d16e6287439b810f0659367697e802d1b39016e02d8dbe9c33016c788487380b621ca6c4c05b1b11236e02d88da8d5b016c3564e1180b63d6a5f5c05b17d5378e02d8e10932b016c4ca4cb580b632d2624c05b189133ce02d8cf28b03016c2c04dd980b639a2486c05b1219184602d86109ba7016ca9f45b180b616c21d6c05b0759354e02d8d529837016c60d4dc580b6533a164c05b0591370e02d952e9b6f016c735431580b60c526d9c05b2a6536ae02d954c9b4b016c827461780b6185a6cdc05b223d365602d8f4281db016c076487d80b621f26c3c05b20dd35ce02d91949acb016c8904d5d80b64a9a6adc05b2a79355e02d8ff088fb016c23e4d4780b6400269dc05b238934b602d8fec9a53016ca8a4d1180b652b2231c05b08c5342e02d93669a0b016ca434d0380b64352304c05b0c1133fe02d947a8b57016c2d54ce980b6523a672c05b1b8516be02d85ae99bf016ca22444b80b6112a66dc05b2849334602d9002926f016c49b4ccd80b6433a48ac05b1229331e02d91b681b7016c06d4cc380b641ea660c05b22c932ee02d9060995b016c6ab406380b6018a2eac05b0ba92c9e02d8b269953016c661462580b61892044c05b011129a602d8a688b43016c2d04a5f80b6297a527c05b149d259602d89649297016c4a5494180b62502653c05b1a0509de02d8276923f016c48f491980b62462481c05b120523de02d88f691df016c4774ca580b632b2474c05b11d1309602d90a891c7016c47148df80b6237a31fc05b0c7d040602d81008177016c05d48bb80b622ea41cc05b1071229602d88a4913f016c44f40f780b603da393c05b0e4d06be02d81ae808332940208f3d1a8a3092020c0e70081329602d81d90cba545434987a311ee094c6124ca1a2be327e02d91551205325e14582a31ea92c7e1528cdc94eb266c5c78aab16da29d458f4be385f650a25cac25b23052066006881896b700e485a4a8b840a0be251bc27305f2004445e4899837e3652060c05b046608bc93b800d003a030444c4a35933a04643554a2f836606d45258011136d019602d808300c9284e50f82e1146919f633e87ac935f016c65a8936933b043ca6b8a1e84fb09f423c494580b652823d3c6ef06b11e465ba8b9d172a52ac4ce472188b2116c66e471f80b61504349868f0b0a259400991e28e374b7486b918e8d97016ca0346ab81ce3a122afc0191b99038607080a88a77372474244c980b6019218bc31726b511ee73a8b7306862aaa1f1c04715090d9e7578f2d047a3c021b1ced31e590cee02d8fac85130a74144829f1e650c767528e7307c60cea040c0810d9506b64a2857c83531854a00419b8ab61aaa037c28321e2005c7ee8cca80b7016c0f48363033606a410e806f035a48da0d4c1ad04f201ba0cdc367033606b41c4806e833701bc023803d06c606a40cd815706390d9e0d694d100dd0d8e03781ad1b010ce65098a3714f506b66c3806f07760ef402d81e9035a0b365d1821c835b0d9c03790ab041a339429d82df0c4201bc2db83390e420ec40d4847b06c63c3c2649537035a386420c93c9158e0b345f184b686cf01bc5d183670a7701bc1de83bb00b607a410e833906390d9e037836306ce153c9a98c7886730044958806f077a461c0cd81a902ae387c10682fb07760d8c310919f06a21c6c1b192ef06710d967c493eb1a7508ee03c807d004d073e2ad912c80df361c2af823b00de073c02d8051198e1e443d38cd11bf634146888cdb19d218846f141cf8476073c1b28ca701d213221b2c23b194201bc10b8ca9193e08dc65241cf839e0334264823a839f01bc2af82df06ca1e448028155942e00444d7406f8476083c65d81550abe08ec106853b25620334650837300b6073c01780510e3e37146cd9019044601bc6638cdf0eba36ac6fd8d290e991c7e0aa855f0476328429d92b10022016c6e98cc71a0a37ec38f464380a200bc298855b0c851c7e02d836306ca37646d28d471b6604fc15b8301145d08ee5ad8ccd041e083429d92b1019a055402d8cc704763304545802f00a21c7a11dc53100b60d8c1b38d69192e32a4960823b194933363d38cd11bf6339411e8d0a96b7157c6ec8e2f16b608f46b94b5b8abe14ec95880e71a092a2e02d8d2d1b6d1e463c88dfb19a1157e10882191516055402d83651aba086c64f8b5b230e38b43ae8bcb0e9e42cc1db8d650abe107c15b8d5a96b72a2c10c8d5d06ca165c6668a3295172a2c791805b06c60d940ee87911a2233946638cdb053208645ad8cde999b00447194a8b9e4608446668e33019a084410c821b1e462a2c02d87911a22337c6858c97054a50ba545cf2304222a2c0aa885f0f22344422f8cfe9e4737ec1088cd09e331b5437085689e23) (ReplayFast.packedGroup 6 0xffc0ec42158e1e1c7410d8263042a4f04264869a83b3360410d84130bda00440ec88830f464854432863914565394a644883a7a648e45e5930090cb48544a784ea83b307644329337028a220a3a5c25f01ce098c10885610bee16b47b48755265603ac13182190ac217dc2d693bf277a0d44a3c92150dde13a43a591da95df539431c935693b3371c10e49898e6e3d02407d1eb101d256695c869c92af394471d823d1c85015e02b8408916f2d0445b89ca92ab003400a8de3010d23ce39389591a2121166408fb28fbb26244ec93f713c91f561fe80ca8c930a8c58f42d385a606ba304c1c71b2d118e9958d7f09c50f369a085950126498a12dd2e7178906f64b2926d0c1106a611c8ea8818b251c06540a181ce028431d83cd0022028412f80c505fa0b1491880eb06750316106806f0ea90286037863b0d221cfc17b828304b600746ca406f8faa06a431d8e61037a1f7403792290d8e118c3248dc90dde1b8c1a8933304f6211413288bd00fe3d1c9ec951f19ee03149fa871d19ca0282422c1bd00de118c3ea81a9082e080c78b808514fd1f5610b81a98dda18ec3ee806f08c6372432f855103524ccc17a811903b707bc22d8900835318ec03792290fba06f41e184630cbe15440ed86ef0dc61bb4608821d03e20b3c0d485fa8c93020c1e180eb01be103c0449211035d118e37787dd11e501be0de863b0faa195c3ee81bd0dc618ec0ed8463108a18ec37181bd0fba118c4aa8283001e079c36b86ed0cae4a74184806f003a43c484a917d0dde02a40ed85fb197625444ab864904c9255e2068ba88c930214101825d0332141c324406f8506005c878909522fa076c1e18a690a5201bc42a85b492ab195c4aa81bc88c7398404183c306a2118c07580df081e0a0c3848dc50d3d1f760de863b0a9e25543ee828292ab18ec202c65f0cea0bdc3ea8660837b1bbc36b840512aa1b8c475863b0cae076c2f28943037a435c51b895704c906f6083908316e206f421d4957a79a1c624aac4050cae1bbc31d8283001e42fc479d0f12146045a202c63b0cbe101437790f12146153c08b44058dde1b8c2028c4322d2311a202c67f0bf6364c86b90830dde18ec083843b2376101436b86e3198600549db42578e3a185412b91c6908b1794422446381d6037c23148dba07211147b147f793fa27b417789e88fe70874130915a8fbb003c85c47d58b2e48a23e9c25104591f4630a87268eb7098c00f85e48e3f42e40078dca8c934cdc30ec61d0c911c2604492f08c9310f423f8b628c3b218c21e82ed08fe23ca1d9c2450766250a30bc25327410236046870886c302341b04193811a064a308c08d0eb517ee37186d70e4d166644f86ca8adf1b5439345358e7e25520c1c0510ab6060a02cc05924ad14ae43a88d9180226d492d91ff1006063c91944f598a2272c5748bfb0e6213ce354818f06f90eae5778c5109b62ba21d4c3ab075113be60d856e8947150c47b8528892f150c2b28cf888ef18346628d0b113e524a046cdc901190f3e3148726873719cc3e94393a2da04621bac47527e611da10acd090a461c7c24b420b82262e12104c6210dda52620ffc5051b5502361ba852b199202348cf8cea811b023429581191991023604684531a0102361058cef0022007c0ff87f30fa202342208cfa811b14ac6648375244a18e494d846d1bd6128467a83cf011a343466c85490dd6185c30e929283ff07fc683820b19de0dd42958cc9027613d427984ef09261104341868b19f633849128639253611bc0a88deb0bf6128c32e8cf51a1a06bc26f83e50802316a0ffc20b19de04ec2958cc906ea13cc2778543076e15940ff87f7092611043418cfb0c2216620ffc20b19de04ec3c68215193200bc3c68765076e0dd4038804d00a2515c6698fd703fe08246738ccf0726338210ac20b19de14ac664837502a6494c10a8ce11fae333c6738393853a3502105c13b0a6a326432487f30e9e0e6c1c98cd30416341a324c52b199204ec29a8c9902a633840a7803907220dd4008801f09e613bc24984410d061a2c67d8d07244a18e407e8da10a8649446128deb0bf6236c04b89568a6b00bc41f8bb68a570dd422d8ceb29a24b2c6998ba3076232648428d0719de0e4c0a0883e872b37cc281872686eb344c1ba839508ba33221cacf5b06ea0e5464c83bd24dd0e561ba8f5b25aa341c68983951a1a14d493783b10d0a33bc95290c1176d0dd67ad83951a2613d402190bd1bf647e41c48ba321760ec42958d43193a3524221868508ba353469e8d191a6a36240e6802d262615640298d390c920dd22bac3b124dd152e07394b4873713d4279839a872b344c1ca84591f0d0e562a58f5d1b92344c1ca8dcd1f110e561dd83b119de152c96484f509e615d41c9839500a632f22bac7d50e9e1f7440b808d0aea32b46d345758ab214bc2a586850aea11742fc934525c6348a7c4c45d268a34e27c3cdc919d53d6e6e48f5b1a253d766898dc923863d6e22c8cea9eab187437285d28c1b18349c24f4b8e8e2172689cdc91a2532b63108f7a976f13d4279925e879f0f941e747d3a29649440e38747195a540a3a9c40b17e5143628685e10fa61d4c954857b221e479a498d4c9126229c25ced39f173a17145db4b07a0aa14ea2d0d0770b4117ae5838434886f247c6ad84030842)) (q (ReplayFast.packedGroup 6 0x6f40b78e7307c6173c2ea919f0662115c35545d5802205bc77d8f6e87c706742e98af50cee13941f191250d8a112c15644e5859e13921bac8df14d20f0a0dec1bd010654dc26481bd002204640de885f2a6e0dd477d816f033a331400885d504223cda2eacf55201a05bc2719307003218342ea8083081e0f0c4138efb002205bc916800b001e1c4c142867f142e3614a9c4827843a097c38d43759df640340b784e3260e0eec9a28ba3055a23120dec16f2a6e209c00c8f55037a19cc77d85d10b4e18347aa864f1e3626540d08f7e82df105c0b7841911060994101886506e9220e10b816e906f478423690f286eb105c00c92652a421d0c5aa416f883220dc00c86211ef649943068dcd198a06742e8874312ca05bc37686f10a0e09940ca8199267a38cc938869d0d02220c1d8837491071a741e1863d087d05be93287430832006431085d112ca06746e695231ef6007c41b816f10ca41f42838883033210c2441d16d0e86141c0ca91590816087445e8b131106467c1e192f1110a3edc11f8ee0910b0c746d648838e86141c0ca915911050dd66e9837491070cc429d84571ce5219620c8837104e54dc34e416f8832006493286211b9a18347bd864f003e331449c87430ba205bc2d8820d033a38cc0d08199267a141c6e98e2b268a3f0c5834847810a451241bc61b0a8220dc20c92e324da211c28381991093099410288b2908f106430d8597104d20de30d87430ba51c6e8c7846d0e35209e7b985d28ee748ac8688cf688eb11e423a813512a51c964998ebe80a71c941dd83bd07624114738805317463eea029c6c9028240c402981dd156a36743ae829b0e9e03c45b8903a8e4b47cc77846c99b923a0a021c04321c51a3636f87268af3004400f850f0a323d92168c2d109c9009601280f0819f0d64a3580a91dfa15e40358261042e080c1078ee11d6e3a7c345887f0a6620743c68d150a761b24392868d0e622ce406789c28e4b2e4c62b82e104e62f32364cefd1dc21a2c5ff8b7304e61a7414590a31dad1a36398868d12f62a74067c0b5019d1a3626e8b9f1bb915e6054835928d615e478084591de61174937853a8af302a41ac946b1c863bf42fc86c91dea156434685090af21a0c29687251dfd1a36029881710361d3c3b180f1255a3be4233868c8e4b32cc93046c981520d64a3582610cba390c2fc868304e6142496e881b1d6e1d8c0288ab50a76510c7ec811a8d1b2ad429d92251f1e24aa335c6910bf6195432b89428c031a3c2d584a28bff00bc01a8e3a8abb219444189ee82f705ec045450d8e7a543a243c2f1182910c62a693d511110d6e1de9548857b1b54370872685772ca4501929e84d7085c2644193a236235a08fc62713b1022e04585ff15c2022c0c98af7023e12444f8419395a2064c08f808b0e6e27c4179897d08162bc405b8f408327106457b80112841051e909914c8117022ca108ad115f6051c57c808b09fe1b240c94147828e2bc42068ae0828f2bec3a2808b0c4e051c16f8b25032711fc579414784c625f40458ad10e7a162c0358ae115f609cc55d8ad1011643e43de87af0c4e1d140a38b2515e6121c94189f103d23e2c10e414795f6022c17d942081172bdc5db8af701161064570408b95f22bec57b8ad10e7610c44f888ab115e25f4570860105be0bdc0538abb0f7a1f043df81230f5e1fb4410808b249a0af415d855d0cd6102c5789329235a3494940858b0b3a1f5c296850c81172bec57b843113e22be4568860105be029c3e087ed0f7a1dcc17b8abb02462ab44be8ae103760d6c45588af04d62234241814700da102c57880b7265246b4692819301161c92300cafb15c2165c21889f10e8e2c942418af288632edc218452585f6004421080850a4a22142cb8efb232e467c48b83c288632be4008897d15a206fca8184b50c022bf42df8431068a1c14a2046019ea600440548ae105f6540c04285971df63e2c55395371e7a1d522ffc48115e510c62df91fa81031cb4218883701021a3442487070bfd10c63968827108e18021cdd4d516e247820d5cd27069644d4718411f810a2b440d58afb0ce646bc1cd87452362105c08f82df15ee03f442186152846503439341ab97522b4208fc41715ee22b40ad914905be2b4442184b5284606ac22a845709161acc08f843119ba2bec9f38cba97532ea42458af697532ea45dbc41715c12ea65d482ef15592ea65db8ddb00d600444be8ba918222bc25dbcbb71823102c5704bb7802225f457c82df082a1f043f6876d038e06fc0968af1016e34945d49329072201ac57092432a0a3e3c0ab439b95f21b241cd8f528d9304b4008897d12160e4457b86c915e243b457046c9837e1cec05b85df1a4a443488883f70fde15cc3e184150f3a0b7c364941b15f90e6e48583910ce600444be8af9038e0e6c57884211a4a3c8c3f782df1f550e6e3a381c7235e102c1cd861e975306fc05b858b218e2254380876715f61f9c90e890a886710cc99a4b1f98c6319c23f8c709107043c0898a1c8e971d2c222845b1ced2196087811115551d2e72d84411cb90c462fd831119751586681884e842b1c3c38e896524d907660ec84130e9507660ec82631e72085407385610422097c7b4875483b3039c13182110bda0fec1ff926d0432076210ac219042a039c108932b07f6) (ReplayFast.packedGroup 6 0x22341d894a9082248e21dac2030aea056a01ec11f007a0ed2464d33b09d1223669988c9111a29f41de869d233e056c479808a911b34cc464869d233e0ef40ad83b1111a5322499c48d149524ae3a89337027e2402479c5ff11a3267436448c99b02534434e4093803a024c67b48c7816a386c8fb88c58ece1c048de48af87f24cac2538df30a0a140c0448cc2915b4e4454b82ef14591f3622d86c88f930a8c14e853a8a4302d40df873b0f3a21e43dc85732232148410e47c783d223223d6cfa9272228a41778a928e9b06fc0dc8a548cf345fc33c8d4a8de31bc45e18b7f05ca30b2378cbdb16cd04861b791b502411a6e26c8b148cfb06d40df89768bff1eb433e8a128b1b27f41768adc8aa74ecc6b944558e8e163444f885a81870fec47940359f2a3de422e9074800b00a401a8087217200d40028eaf005a394a002c005005a030c2218ea6818700140168031006a1a6c2ff8087005203f479d926f0186154c22a8ea88187103420780c2800b00d4018869b0d06021c2ba8e3b0a7a393c1f880051c8d1a6e96a80868c5f052c0a881ae8bff00d40438031081649ba043c5ff1bca3a8201ac03508161044074803100523af404380c904c900d601a8119006100d610b80310c5e03f407c801701d2007c01488e308060ff4a4592cb0d364534a628f7f161600d234dc01f06e500d678380351d5118be0188029023901660a48058810f021c47180f9023914de287851b0ce219821b9c5851a8d00ce31c9138806300cc0189087077e0dcc7348033006225648434373806600c41de908686c338bc1ac403180623a8215cc99d0a7508de6e48e4084471c9c8a68d2d0d35079e64f843a82034d8c080419b87b24db41ed412f8c4210840b7842281e703bc656934081df03bc31080f3025e174a079c0ef1d8603cc77584531dc503ce31085d301e63a7411b8ee10dda3bc412a845d261a1b22079c25504f103be99b80ef17463b8a077d33701de083c72040ef8f923bbc29b83731d86167c0e89337005e03bc7418d8b1de207f475a855b00a235a444287930de24ad476a82230c5e0ae43c2923f0eba03cc1b0807081df1f240178eef0a6e0dcc76181d1266e4dac2328ef103ce07f40078eb500a2066c76a80ef0f264ad4111874d0f8e22b23c9c02f0a6e1e4c85987cd115b205c1c285c12691221629b92ab248a36ec3c9419b80de450c56d8683056a066a3e4d33704223bb2378d33717ae0ad40fe92ab1d691b9686585b31ac91b6e7d7869d1ded1b6629d93e905460a347d2468d8e3a18f420446679dfa183e79485cb847a3aaa02ec079126d015e02e8056807700ec022815a8a473c648cd45178a46145c2e845c98da61a3227bced109ed16862d0827b0dd61a7450b812e8b43168c102888484f71bc401186d904f6172c2e485a084f709ec2d186f10dd6183c0828f05025d183e37286d90dd64854475427b8de2008c37585790c1e09ec5458e3c84f709ec33385a325c6099445e951f084109ee3338beb0de2168c01185130b96153445e8265238e45fc10e871d28ee01f403c8285004e09ec36d4285803a39fc14246678af2168c37880230dd61904082860f8c1e2f4a320c5971c79168e36c86410dca1bac2d1812f242a23ac0088a328b47190409786e50cce146428885a30022311c3e48bca8ccf0064463464184c606f2196c1190aba1b22097c12f0de21bac34e88ad065a02a48628ee115da0d0c5ff432d8de2403400888ad0dd604bc34e8621198a067437291c31912311c3338019270a1f2444b89350c82459c6c2832c915b18840de461b974a23445d7412f8c3604ba203c11919061b22097c1bd025d06b6804887515b104be37286d911be1504706861b025e10940d68011296625020d6c1d9202904be3788023080e15040d680a91dc22b04097926d25c62c8c0d08848880f1bac34e41ad8dd61bc40118263033a06b48e1873f128219cc3338d5b112d0a2629d86c90512101a455c5d30cea112c71e488da9860f0a14fc2a1053e3372062c01f12860312442ccad0c4206f476584209107188412a91c289f3346c94e893900de13e21cac40b072921960b4837c904f06fc05b8d2f23ed202e5258a6f12d2518c5334713901602741ed944f277206ba373c5191c051aae08c853a8bab237c70645cf8e6e1cc46494053855e192402943a988020ea2277c727061a24620c0c7330301139627782ac89570aa41558cdc87c7027c25592c2863b020c20785d307c60edc272825f06391396a14882724f64bc218ec2550ba6039c00c85d10b4e18346628011037a05bc2728a7f00223edc15d900d0f92173c373831c85770aec175818b25ea28ea2e7c1fd1e2d13960b78f8287c706f412a808307860f8c19385970ae600642e885a70ba605bc5c3801101ce097c7db8a7f24f2483c9e48d9310f20aea0bdcfb702f50f8e1f1808304aa0f0c00c85d10b4e174c8068255037a2e1c073831c87c7020c12a8211078509565d18f7b02de09541f18ed108450f8e12a8f150b4a0674a1b94490032132465d865e84ab0eeca2494371e1e05bc1f182551e350f8e1dd94492a9206742e98f7b286e06f40b7801101d6037c1f186ed19a23bec272934506a223f40bb85cf0536269c25b903c8b9f285c33f8a7e87c7512406f80eb002242acaa48f150b4a3dec1d894370032))) (q (q (ReplayFast.packedGroup 6 0x128c0ec84fc872f19ec1028597042a0b646948397107613f21cbcd290432150c7118907033e2c8c1cb48cb84ca257c210483b84221e3e07387548dcf19ec2c282050b2e0b6434782190a864c8c711890705ae067c1cb8d29164519ee10c85850422085434786930b2a4d04a808222821f4eac08781111561185ea0b932486e7039c98042f98192556a16cc211043225343c78219129a0b6400882f90c4e185c1b993868c2f0b6417c86170dce1ac444f461785f2189c16c8011003e232c8b6842485f3086c10c914505b2189c102867b05f220ec38b821521460d6419086170ea920ee313867b0d2623dc6b1456d961608e216cc83b1406165c4fe8011003e08642a18d83042a49a491882d91b0e1e3c68e856d22da232c1298754907727f410c883b228a03e4260483b8022280c37186d711be20ec505c01f1a3a0d441298229094520ee2cb854324d223f2334c6691075280e2cb865c8cb7196c5668637064127f610c826e93e319541d988a493df1d248b44929a20a24a241dcc8510762d724ecc0a912ad26762058c58930b338c29d4919aa32285a0dac1bf036a2612489c5df221e46122f6cd7926ad0dce00f8d1706e617b41da430784c6007c183889e8a570beca0d85970a55218639784d1122509ae32e826a8b9304649af86c8826f188409b45819b4a404a28bc1071231112e49e85c883ef46ec1a8413790c21604212826b0a92020c2c0825f0022145c2e9844b270a1b7c050869105fa07dc09b495d8ab638da419c1831065160600c858112ba174c3a186eb27992576135858192ba16049718ed1084125768e1886184aa160241fd19307b91ed619886b5156d1dd639f8d6710c11bfe08c8ec50d9114ae39f82fb121646bc42e941b0c72195c1b98947289635b475e815a813f2e8c7dc4097812e027c20444f5a8d60eac27a852b10862b3a1d4cebd11d2047407e83a886c70d8c7804477a59e451466343cf884a40541e742158c4e150c23b82150c4e165c6bb86df0d95107e41f841e8d7713543da449d82d24a546e787750dfe1fe424e46b78e7606fc6fc83430f821dec3b680d51ae205f60c7806b02fa042c0ad464f82a2072a2c0c0830c9d14e635b86bb1d4911b69508eae863b14e484041719606120457f40db9cb239b2041c31d01061324806858101421bb4369831f0dd626740418263081e0954662844b14460f0c48b81712752036c1d7846d25c905c6041826304aa26741e185810dda1bac511844b033a331401189d912ba4b940b8846d1b9527662c086ed0dd61064806820d2411036e6ff80da8b03098c2c0499d84320c724bec5651b71219e62982f317f90aee0088263057636b2405c69d134d1a6e26e910485370a6c40582a510cd079ea11869b2371040608081e692d3267404544618472240423081ee92cb39ec1538eae8c1345141d186088bcf20e435a86a10bce3e7a4a9d309202113862708e4c9293335417e4943803a385a2b7c5590ab63fba150c0e50add08e67548f2504723b32147c2a1051e3b5a33cc67905b525062a795268acf23bc2b381fa8fab0bec77d4641922a19ea2e5c5cb1df90c76131831c826b0bdc32040dd81ba1f52034c13500d11f4e3388e188127003404945cf8e76173a305c0970fa508563058214836306c451749358a9e4dd20d1c1950345184e3098f3890df0684437431583420c522bcc2f50af124c62d78528829b05344a44703a9761c0a0eac1d5189123ce5c0872690630c9c74d44c7898e20c2468c0991c21232e2a18cf288e31cfc238486f832a36da18ac195062913be6fe82cf09dd219e14782a71e65202e66e8e49051a0a6a3cfc86f10da1e7c7574809a90651023dad1ff24b6063c43388028d8745cc94244cd84a608cc358872687931cbc9fd43b583b2108219bc33714e6292c1a283c914960ed48f88a6c87930cdc53983b5099a29b20dbc34f036e13542df82c90e0a445a15cc2b901150ed60458a5b066e29cc1e48a6f0816106453388cb12d10cde52d833714960f24537873b0816106453383b512d116de045811911a10cde538808b066e10645368a1f099e292c19f91f0866f0cdc52186b501161cfc1e48a6f0d8616dc0b78fcb0de629ac25a8a4b02d21cec1be46c38116287c08c899d0d860d2429d46c38116267408c83270dde1b0a19bc7b5066d1b0e04583c901523a3c2678a6d0816202a2dbc3c912d2022c5378a6d0e7e16dc193879b096a0d844048efa8b6f0f244b4833714861ad45368a6f1dbe51fc2db88830c9e12d48948c950bc215cc50586c3272601ac9ea8f3c866f022c53684cf05fe0f2453783370f3625a41a88a3501151ed60b788f31f9629ac04584192946287c04594d70f6a046466e828f10e2292a479c41912d2022c0b3873f079229bc50f8119133a0ccc29d86ef0816141c5258a67032a1cec3ce87710f82130c3f68a6b1f6a46b2443c3490f350ae608c82b89013220c32743c987920b7c52d88f312610f264798a7111e629b452590f90f8220241e48a5b149623cc536873d0c4e098c4b481bf110e179449a85008bcb19cca5c8745074201d432b85e50e4d24d62668a7291e7105c52d45758686090a1dac0b70d52022a01ec88d007a0ed4538403d876a00f4446857504de2c7c7c79504876b0ed420b8575a3f254d21dac88d082e2f7a01ec03d076a) (ReplayFast.packedGroup 6 0x2fcc008808b1bf21ee488c9335043e233407740bb814e02ec91785a30c5902ee05380e7082602ec0a181ff04be004420c835d1412104c52e80b90376098c52493c314c602ec05380e9076a0f14a3987c712250ed620c801103760d745328a4905de050c05d825f01ce104c07490fd06360fd43c1841c86bb050c05380e701d20d74074841301ce02ec05390cb0769050e0dd80bb014e097c0738419082603a41318d33043a07a420e844b10ce170493781428897098c77785c126b910760088263149229745318a09278618121fac15f072e3f6a0ddc1bb014e10640088a3304f329f433a8041251506ee05d80a701ce104c0dd81ffa602072686593368377029c69986170d3902ee0dd80bb0832029c008821114fa28ca05dc0df037602ec281841904f2029c07381c9082600449808669093e07fc45441bb883209e405380e7082600440dd8bcb04db4c0486580ee83771064053841329be364c58c40bb8832039c07480a7039251e413c84e1089600441088c5d028a1a2c53240a7883212840088c470826106412f80e90992128405380e70bda5344281813705be072400882f70d2202ec136841d037600441318a4914ba298c19e946484db0044131826d0b82298a136c011037704643fd40bb802233942d583dd20a602ea053c2df0022098c19b8c35123a248459c8c3317e630ec0dd80a70912178405c943d0f7a1f0461e88570a5a1ebc3f682f707ea479c5e48b850b3a1564926826d174d17b60e494790c5a197426444a18942106407484c90826004417e933901421972250c0e90992097c0e484190826098c3a3869128f2128439393bd0b5e23542f68944894313241318747039251e43488219292219ec2509485128919ee2648cab1c2919a66f984a707b61fac70981af002a00744794641817a3ca2312c7251d2d185e20c94d08c272a542468c8e893b0f1c24e4601808e42d22e3c1bb101116361778a7a8b0f4d0434586668abf2df47b3889d1641121e24385928a732b640868b7c89471954a0d8d02892f48d42af8fb6889748d480680ee828f051c92b42e792123ee2171c2a305163d5a0a3c14f0072054c008801f1bc60ff449b40e38cba031651b90a30022053c01c8153023a23a400e80f9028e5304a3c80e309be195432b91610dd61b5470980c50fa63e7c30585b4828f051c071c039023a007475e8a372146362c008814f029237ec0a9801f01c5051e01c811d01fa03e400e814f11d228dc85180111bf6007c32a865722c2031419881470dd6112ca5e8b0b0f51051e0a78dfb1b1628dc851803911d2047407c875522c2182a071cd4501c61d5419d8233028e379a071cd4501c652620dec1bd084903b612980ec85b30b6455489e905ce2a9216cc2d913da0b844f542d985da0b8c55c4189a12e1fdc178858c8083150c02086270312128c0118497042b197c91886391bb106260c481dd0a72085425180230a86010410282d9043229fc20594c10cbe1b2c918863b0c2624642ca456392d625c21cbc53905b2010420c8a7f043201041028f170a721064073825f0312077410a84a305764d020c4c189072e14e41dd821904221f347d9439785b2086425180410a8614e40118205072d14e629c80410c4e08542a18e0d0ac637dc251849705b2189462388e526ad14e602082d923d1128e02086270c820864020820509463c5c16c8a170c02161c20785390c4e010416c85730c2e0cdc9ed94530922171a30bc21905b218042c380e70776085429c8041064e48d425a91f124f118062c380e70432150c0208627040a128c78b83bb042a14e416c86470ae628ec300923503121bbc6c8912711b5180651d881127b631c43348bce8b0f0b64020853914e214e416c804124f2189c29c804105b2483c29c82d9027a0c9c2b991b50f7e20842e086028947128c29cc0410cba01042a192690c4e245437786e30832161c28383511416007c35c44a380820b6453f40bf911602fa1cbca17080a48c431d89188447120c24789de8083189c02083970b2e232a0c4c2d9023101061cb801f1a52086468b821b00821614349868f0446062416c94ff26a243321cbc2d902320e5a1dac751028a4cda1cbc1890b0a084410d8597042a086407381d91a5a24aa0dbc11901b506262c2868f05b2150c2b9818909fe0ed412f8539279206dc1cb888113da0d042678616872f13f44f489e7067a223a0dbc4ff279227fc0db888f072e128a0dbca59036e27b229cca5509fa27ea290c4d1066d13f626788d8876b062427f859708490e5e0db89e68683253c45241898b2e0b641a08397151a224c19385850422086c34782190a8615cc52983b504be0764508889f0d46051c0c48a44876b2a34529873b112625b4290879d14221efc4f8882127be2a421cbcdc9072e0ed2251ca9510f228521dac5970d1e1a4c9d183b50dde4e621cbc585042a1a4c16c8413003e0cdc699839714560fec300439785b204643778d33066e165c10a821909d214e444f83fb0aba3a2a1a0c3410a3e0e5c06685850b2e1a3c2a18d4500464f944524341872e1b9c01182190cf6161410282110d1e1a4c16c85430ae6345c3d182d7094618ec2ec84fd068249d408c86d886831cec1708607148220bc1a08f1089fb28b47698a1a872f19ec10c80230b0a08142cb868f0d260b642a1839705ae)) (q (ReplayFast.packedGroup 6 0xd0c44d426b81523ab46e88ece84d309a4135841123d109ae7fe82df147109a6a5f826905be3ff4310908f1b26435c51c83ff07f249bc314887d14561622134c2df10463ff212acbf5240e38920ecc1b3037e2b3a0e2c0b5016e2cea0d2c26125b9019e033918e826b188412a405380a61b22087c53d063903ae17d810f0b2e03aa087c0eb12821a72075c0eb0d3a510c2a7838d02b503ae2a2838b02b60efc4ac40e984d20b8419483031069039e0668f7d08ba41e2066c44508863372053c7211cf2117472d40a18e423dda04fc55d0a75026e1aa8acd0a75020e16294ae80cb14e452940238022008c0328337091a0284011c023019a026c04180a700220b7c0ec873f1c5e12d406f91f1087a04d448d8e3d013e071206fc3270f6a3db2032c0650143008c05380e900221324073406590560332011c0cd034a03ac41580eb034a004404d8065023203340418023014e043c15d80e70a76028434886ef06a217ec5dd80df0fd503ae0d28011014e026c03293c902320334135843d021e0aec07586750a7617042fd85d9288109ae0d280cd04d60cf4469426b834a0044066825f091a27a212fc343117106960538011066e06942468728834b026c032808b019a029c00885b71b1e02843488b9b057621c415c8c690dde0d442fd81f701bf51748ed406587360764066801104c6019406f884309a62c5c24889fa81bf098c0538c8d014e098c008848f151901960ec8065081e0334053826b01be1704a328d5f04be2d3206fc26b03b2019420780cd014e004413185c1067a069406f42bb867a4dba135c1d900ca103c066809b01060044421841309a609ac1938dbd066109ae0e1877f13e6124458141d9819a029c0088a8f1026062445c81ab86860622073c119021e1b22066c0a701ce2df40088a530222098c6138083023230242e080cc81cf004424683370022046424680e70022320a073c01104c629542e08083019b039c749409b8136029c00880cd03561ca400889328357033404d81ab05da2e840d58345019a0bb404d80a70b9906ae04d8011066d03ae053801104c61f12066c011014e026c4088337019a098c2468c39181231bc893840f2882177c62d40cd819a026caa140cd8136029c4cb80cc81bf186c5be40cda1b22dd41a28ba08137026c0538011019a2ecc2468a2c819b026c1318b9d04be029c00881a504c6033406f8b7d16fe2c7426885e10591037e1a288590abd026e04d808301be06ac2e2834b01d506ae06f809b0106008c0d580e706e603bc865840f180106ae053801104c6184c19e80df0136020c2e080eb86b2408206fc0a70022098c06f80eb05da0cf45ea8a91152a47c412f82ba81d70044053841d1855037e053826301be0bb40d58c270632037c1768263014e06ac613872d0696171407541ab891a037e053801104c6037c52a81ab0bc2097c50341ab94a6134432881aa81bf0d2c2e280a70022098c3988859151a037c075cd27104a205436840df8022178412f8a10813709ac34180830046029c074801104c6033404d912701ce03ac10680df094213241cb825f0402148470e8d0514563ac40ec822f04620cec1e186ad08de113a290c62503de3b3c321875089430bdc1354473844e243206fc0eb01be03a417b94af09910766053801104c629845fd8c51189a51ac2e3409b83b2026a20ec48d14b1026e131809b01060d6455b80e71dfd076616f882a8107020c09b80a70022076420e8b27191110760ec80e7026e10748068083014e004413188ab2836112a0ecc41d245e1cfc09b85410082020c0ec80e7201a029c0088585121e33a4339844b8e2203ba20ec08300c91066a0486028827008c0738eb0876b1704458439b814e3e0a1aed3dd18610c662f0825f16650aee00881c3113a148450a41bb891a313205dce352201027e0ec857c80cb029c40f402381d2033469980bb01060ec40118065099249f40dd90431cde40bc823852f063200b404f41bb817634cc01180e909921a74053825f03763f3415d406580ca029c00882631d09019601180bb1a66019434e40db8b7e317a011c02301760ec42078083014e036c193835d0e7e1ed419886f91b7a0e6c271435d81b60d7400880a7279202ec207826324f229fc90783431f9a17049f1943d04be538a1aec0db064e008c11f86b5014e004453890b9001a008c5d1854f0176020c699888d197601d41d993b10f1d036e01180e90176020c8cf80e71746036c1fa86e300de1bbc053835d076a0d4434890b9001a24348ed856c87eb14ec0a0895681b7004405393c90176103c131833701b60fd425a91f114aa27b42398a4c87eb467c1fa853b0176029c207801127920cdc06d801104c64d7c641877f117227ca1fac0a70176103c00893c9066e036c01183b11a660d741da869100ea42e40068cdf03ee4d5c58591f110c50ed61d8801105fa364c0dd435d80461b5c3718ba30a9e02ec2078d3301d2098c12f95490b5e15a40ffc4052311008e1ac802281b700441318a53151a1dfc53b4023814e467c05d83b1010634cc07480110046036c88e848d13fd036e47a80db17a906ee0538c7a8047008c2a780bb081e098c32e8d4519561a5412f8930828719cc57740bb817603a4a6884c8817734cc053801129a23222053c41901ce029c12f80bb1672104c61982631876) (q (ReplayFast.packedGroup 6 0x4d62002c263009a189c9958e29297e00140dd85f905be0bec10b820108f604642ae813d06d238e473e8e7b1d221f049b9876d016a3482065ce1b1395027e08c809e809b0984131804d0152032ca68847b1c520c3c41e82fb038e28dc338807d0ace047a187c6c10c4e18842fc81190aba00c429d8e911d263a1c377850b07d23a3a065c5f904c602a4313862110d638a410082fb08f604642ae80311cf6337429d8e911cfa2eb414c890126663a02026c0cb107a0bec03e811f10d65344313905b0c42104413087450e2a1c7433886751c5252fc8ad8fdb002a005c69d830f0a0a23bc2538567009a098c3108e0911522fc43a58caf1d16233a187c62104c651e40ca9151119d0aee25f84b50bf22494313862104c60eac23886b30cae0f3ca09892f12a20d440fb85b327e906ee310826104c606ec5a38a9d131e2cb40df862716720aec59d932b17221dac3df83431aa20da44138b3f05be0f147e584df20b619549d642bb84c22a74596841104be2d020ddc26304c2263c59681bf11ae0d143e0876d167221645c88b4108222cea008c01114c606ec5c78bfd05da1722134c04120b500465758011139a2ff41348c55068e37743e0869b187509a615d801104d2540c07581c70e8e249426f8c4b0a56311421b84291b9224ec7af86ef1df10aee15d8bfc84d30c645758bfd04d230ea0ddc30f189a122c0dd8c5305f6298a187caeb061e0c545fe813705be24945c7835906a221c462584df1f9605dc8dd806f0cd6387447e4315861e0d645758b8f061e04dc16f8bfd06a221c462584df1f9646ec0bb839300de23f470e831518a60b7c187832717fa4fe43e0876d0ef62e3c0898481233a31140358fd112910c669ae8a62862b008c4e6430f95d62e3c1a4830e846b48c432e916104690c3e5c781130a764d3408c813b026e37ec77f8e43041a3d4ca268e9f049e07840ef8eb7202208640ed42738046109206fc0410439024611e8f0a811f037c55b4025804a220c7e34025804a5344012926f1a6609ca012ce9f0776076c29683b11f7e4aeca0f81db23f23994012853b0056106a012c38f2576507c7e4802303b647e473291d9274a0244047862f1f621e84012846722c63f02139cfc903b647e4732853b0db61f6c1008f98845746ec187935b2495076e6e48efc839306fc20c414f828214ea067cdc90b95025e3148097078201f459294c880b3189c02c8057049901e6037865c80b3098c0548079019e025c02c8e9900fa310c0a792510e3a098470e84092655053e2f480cf00fa1884131847b23f213d43a08e2904c24d0470e8351106e4c0425e4059812e098c01c8059029e0ea46fd8097029e098c02c803900fa007c0678cb50476250c62140cf8c4238a499b409780fa47a4313807d2a8101e63138057a3f2015c0e4807d04c64054995930528ce09cc34e892f244a076a02bc057039201f4131801f125e1a748a680970072489403c8d55018a0c9c25e4097a60a519c03e82630e8a405499581c91d3210248a687d30d3a007c0674057839201f413190152656007c982946700ae025c18a822b0dfa102411880d908c50c56a5f8621206a28aa02bd30528ce45343a287d30d3a24bc0e4807d297e098c80a932b0c42007c02b8e9908120c54067c11706320f5400980ce86334c1434e8635125e10d218ad30528ce01f4131901526560724139ce99081208ae271849f03b745343a287d30d3a098c00f84e31afe004c2754057803e00e491281db00ae28ac2da94c52949076e03c8146839301f4a5f8273125e112c310807d297e0984139892f26c23874388930081970464a35855d06b214ea03ed1f90c4e098406581db04c6105c0548615039210443a4801f049a09cc497869d229a1f4c519807d038e27bc7a7807900ba26bc0a4822b15820c5437784a322e10c5613180ce8457007411580131191076e0e484170e921884131824d0d3e1a747fc8657019d032e131841701521884313820f04c210448658315019625540ed40cb8d3a09cc13184170822432c054801f0c42032c1ed805d17322b6c8ed83510ea90c5620b824d0391017603e81c700b9072620b841104c601ac10782610152188413181c92602270c6198bf316724cdc3fe821f101d072631081c88607050480842c9891e0cda162c7932569075691881d4857730ec626825f15d509a61a193c3002227346bd8b4304d24f0c15d818f09b20df215dc0111e822732134c24504d209ae595847b05be3ff47828f47038e07c48bf843922a61c74008824d04d60aec1649271015e068418182ef058a3102181c9b517fa2b3c5fa81d90bbe491c06a8c010ed253743bb926717f10b267fe82df1e0a45fc18a82511b2d0b1617789cf28c6314a15dc0c92a3e0c546cb426b9e0a0044126899b16e62aac9e184f309b21622134c26909fe3ff416f8f47188509a62458b44849b09a4135824d04c22cf45a2424d84d609341308b4084d709ac1268c4f016a09a415d86a915da2b942428ae885772ffc5fb848517f509ae126826904c6271a126cffd04c60b7c2088261057609344da89cf05de266a126c6210c4e104416281d91c5202d4a6f82630bf20ad406a876722320934125821f015237d43ac826a858b02d438085e30589093605a824d22661c04162cbf50d522b8a15dc98f165a2d1454e8b3b0e6e) (ReplayFast.packedGroup 6 0x4dc2e98a232a6e06746858dc90dda3f14455941b026a43ec9048f8b1b1618740bd41d790a603a60c78d608003108400083ab01d2033c18181d72972120c20e41d7868e104c2e284bd06961884212864d20be0d4ca5f820d05fa076418482b081d3033c310835901d201041e68e2904c216549a0824d2582075c6b740e9819e0004130838b2792112c32e80cf068e12f40eb82f709420f3c11080e883af033c18183590c8e00041c593c9019e0d1c25e834b04c20bdc0eb83190d4e124c4264303819e0d6425e834706961884249902080030004067c38f097a0c0c18c8113019d0c0e1c584bd10e20e3a067c38b097a0cf41c7858906d21f043bd80cf096a0612067c6b30e82188471786f906a201bc130872280030d6400084bd068e0d2c06784250e8a28dc1e7838b0e620dac3de87af05f621741e680eb083a4ddc08d40cf800212f41a3834b0c4217e4326905f2046170c1068fc906ce077c6fd853b0432080410b80cf1fd20c0c15d40018c420d64798804107160f340008d6f1c5209362ca824d26810f36310820f079913360128fbc845b1334116422b9c3a08aa249c5c508250ac61d5842504021224763841c800312f435e80010b2e1082000c52b0c8e04ec341815b02160e3c2c4833f0576076c1b480010f7a1d843b287ab0f5e1fd440e82b10566124c43f8267250646341e7452b82b614ac35ec2e1146e0f3a295c327071e1624085864706d21ef43d5852b0566077406f452b83d2042c19386470f561ebc1588267231a0f3c941841d0a560d6231bc6370d7a11b2084c109004d1d268088ec08e5318842fc87511d9e254c31247259c7239f48088e908e233b6c74782971d510cce1998bec8ae3554c04483c2814b06fc1c7405d8c4615c2011c0230149007e00f805c836b008c0da4701804627620dec0230379051e0118146842b007c10a4341803e0d02327c0230c9d08ee00f823a8dff008c37f452b803e14aa080c02302011b9e00f89308cfb008c33e45538046154a2f2c01f0bc904be011812e88ab007c22a4077803e01da061c01f018506b601181ac8db7008c9b146d9803e216a27bc02309ed1b46011877289f3007c27c46cb8046212235cc0231a390f3601183cc84af008c12b4431804610c221bc023086d15c600f85708a6b007c29a406180460182351c02314e90d9601183648d27008c3c8468f803e21ca33dc01f2605175e00f85d68147008c051466b804622f2334c02316c1190e01189d28c73008c444462d80464d3a30dc0231da1185e00f8ea2829b007c0a6425980460962309c0230fb918160118c868c07008c4c545ed803e53122f4c01f1b35017e011805e820b008c08245e780463c6a2e5c01f1b0d11f600f847c8447008c11145c9803e3e8a2e3c023201d16d600f90e68b5f007c44845ab803e41da2d1c0231d89162601188748b0b008c43440d9803e0362009c01f0025160e00f87a28afb007c4ad4569803e160a1d0c01f0741159e00f89508ac7007c4a7455f8046528a2a2c0231fa514f601189aa8a73007c4a3453380464a5a294c01f1279148600f89388267007c0994265804609920e5c0230395142e011896e89eb008c4d444d180462662264c023133512fe01189a0897b008c4d244a38046258a013c01f004d128601189b2890f008c4d8446d803e14a2231c02312e9115e0118990889f008c4c6444b8046264a222c02313b510e601189b88853008c4b944258046278a211c0231385108601189ca883b008c4ee441b80462742209c02313a9103e01189d687d3008c4cf43cf804626b21e0c02313010efe01189768757008c4b643a9804625e21cdc02312c10e5e0118986871f008c4c1438d8046259a1c5c02313790dfe01189be86fb008c4bf4373804610821b0c02308450d5601189b6868f008c4f2433b8046270218ec02313450c6601189e0862b008c4dd401f8046007a173cab70f6a1be2136c59305da121a134ca21022627ca103c2691e9502a653f8c4702de008c205857705ce02a413640a58d9222a422b87cd1b9618e4814800f003a081c05242e78a9e42348cf871f0d92111477442238446158a171d00705c60b9a187d19f02b506de09d81b685773724721426380463d3212ac0cb002109363ff821c83b311b479641bb8e82103473a41a9881a032a09ec621064e179c56040cb9c520984002c1a9064e0014065824d0c42098c1ac83510e8204f462788b7108612d41b0806f0e46539c25e413d81960d641318005049a0c9c0dd87c10fda104409e89cf131e25ec4e189c50e6e0dfc90289c9078a137c0fb41c58a6614b47e341a9a97e06a20ddd3f906d206fc4e741a98c421d5470e847b038a06ec31381db0a6600142fc82170402390c75b802d0351071623d8005049a3b820ddc6270c42076c2fc802521fa085c10080871f7a49047cc41a9a022491409d950c827b06fc0e28f4101aa1cdc3b58aed0f7e5042065c263136a07640d480cb08222fd45b98c0104c626d45f984d7159e51ac09e8b908353098c4da8261165a1884065841117ea2b3c0ec8bf3015209545c884d917f21d9c26f91191e4a4cd471481a8819700149888bfa800b17e449282630376013400289b517f62fcc05a81c110c23004246847f149214ac5fb4005809a098c0dd800508f60aec8f88b8d01962ba409ec7690226))))) (q (q (q (ReplayFast.packedGroup 6 0x40c32a86570cc24864037867528361a0c05e80230b6d02f616c85ff09b21c4462e8ea90ade2ed2051d41b000a09cca8181191c0a015e6e58116803f001408186550cae198490c806f0cea506c03e826125960d4439194710ca6015c042861c800b195432b873f0dde1bac36a80bd003e52fc3ad830711d61c9c65d8673014601f41078261000a021430e8ee0814706dc15d81db0d0638a40e280df0fe6069400a8ebd0146457477a401f8caa195c00f83b304c903160209070803f007c05e86d50dd61bbc65d889f018a05b418781190762223429d88f50b824d7a0b6c6d5113e1cfc47586570dd6007c65d87270ce219cc2b380c502da46240f98855049e377a0b6c6eb003e1b5465d889f0e7e1c9c33980c5017a1bbc06f8ba322820f0c0b68d6b06c2137c0cd416da2023e2c15c40c58cae1b5439f87270ace19cc475801f017a1bbc8fc86eb010a03148fc82b906c2372488084df0a0a23441ed40c58816138c15c8dc907aa440200fc0bd0daa1bac37786550cae1cfc1b985630e4e32ec2b3809f04b205b40628e9904e610241eb801e84b332ec3938673013e159c63683a31d7a458c6e483ad04e635fc20481c7258636ac3aa416d8e7e29a47c99467068102f605e86550cae09dc3ad853927020dca05ec6550cae09dc3ad8539017a05b412c848d15622ebc5d28b8d097a10145be843d1b45096605e86570caa09dc3ad816d076612d44f484a31452289c50082591a5505b605e86550cae09dc3ad853909be05b44f484a31452288419b841d144905b624180bd0caa195c13b875b0a7205b412d83bf15662abc13c889884b7120c1a1816d89be02f432b865504ee14e46418b7b02da2ddc55484c709a105b613b871d0dde195411f8c0504b611e47ee916e817b0d2432a865704ee1d6c1d986ef017a05b4141833d13d90a0e2468ad9158e2ba41c78aa105da1014141913682db27ec2468b10817b195c32a82770a721d6c375811907661c7434184df0116513c0b68ac9161a27ec5808aa311824d7c45f825b078e120c7c08f8528c251cc584842b08ea02f4296859f1a6105b604584df0caa195c13b83b306ca14e413c816d08c60f041be83a91c4a4e5ca0c416d8cae195413b853907660464377816d13e62b4c54f8111065244dc3648ac5043e0bdc5ca427985be09e416c416d8116137c37784b50caa22642038ad715360bdc1e3816d28c22afc141c21f1729075e39c81d684ef195c36a873f0e4e159c3398cbb11d61bac377865505060cc45ca85b329a651c413b80eb02b6074c107823d17e109de36a873f0e4e19cc37783310cae159c4758655172a16cca699471050609dc65d86eb06420b645b183430906286a190cdc911522e8c9a041ff870e2e8c0ff80de8507046436a8cbb0e7e23ac13e86ef02b20c841984277867a0a0a0acc195033e06840ac827722890a0e32b86d50e7e1c9c2b386730ce2227c65d88eb0dde19541988b9504520d2456a828322c210c416c84068863067c0ca8159018a4512141c2830c62003c858821d08fe099403e8ad888431cec279441d96a60f320ccc1990aa50f3e19e931c879b06cc5c843418cae0d021b5c2f715050c662c08d5c862316442f242f98bea0be206ec09901b90c0e31090e085af040c5e842b18b4e1c4a144c691062109f607d8db08187030c67f42218c4e1b2a098c13104f90826488909083f716ac16b41f1920211940ec41ad8c521f42052c589201202940d6419d8a8a1bfa0bdc2cf198105be09b85a0825f32b40774103820a006600c80ff0c4205bc10282650436186409b88a7242a11542d488b303320e8ca3c85a12599006600c862104c90066656827b0c420064a8f83728033080c13d81370206087479e81f1026e08740f480ff00321884008812f21260a6c08c8135a28a23f2097c69d1ffa269c5b984c916be06fca0c87bd0f5e49fc50e9145106223f47d74103825e03242a6862125c6067431c40ff81fe05bc09a40ff81fe2c9c36f86eb0a92188408292e3033a141c0cc863881ff2c9c37580ff0726041207fc019026e2c9c37691c30da6152431092e31b920c7c198828908b63bca00cc10526aa04dc00c816f041e03fc304817b14fa040c32290d7188d040e3a181370032083c07f86090c4216842838199086103fe00c854d09f600642a686210a3e174200cc22100320a0c310819c80330c0c102801906060884310813725c603fc34e914d0c76082457a40ff8c424b8c07d813701fe04140b782b102b6003ca3e8103002e43c450b83190a32147c2d281fb15ea13e442f8448863303ec09b80ff0562056c00e800f0bae311a181c0fb01fe04dc13d82b10606150410e430381fe03ec13d82b10c4204dc181821d25c6257c35c43038c420dca158c137020a45d47024221844209ee0b78104844308849aa8105026e1d0c158827b0a0d0ac608281371e2e05ec53e81c7188d0886310866a83ef2d6c0ac417b826e09e46dc857912fa19dc62341058c42174c0bd8621026e09cc77d82211b9204140dec24d134d0416110862104e600640bd81371df604146e681bd049a07dc0568f27124e3bac153930f1d1d093680d90c4844304dc0bd8621037a09cc00c860d1df60d846e6955b0342469c6e4822104222c2c4934221934e12dc79386891dd505ee3108273026b18842a492e30082) (ReplayFast.packedGroup 6 0x2fc60380c3066e071c0368d79181e136c00d808d031a527a00dc09f038e35e4607812d03623094652817702ea08ec5f0801b1fa102360d88c0b0eda20b43b387e70ed60d7c04f88fb11fe02bc0648611180614940b285df2502303430385b90b76023435283d08187022c0d88c0b0ece1f9c5de835f013e0d540918bf30816300c05b91ad0bbe18441e28161267a01ca05fc08b0ed21ddc2618169017e480c19b40bf8ece1fe404f80bf00eb1d4c04f807516d502fe04f81c7092a022c60784e927fe141c2138cbe817b00f408d409f9812027c95e8c0d06aa30245f987d5000a022c35d8c0e813f123419b409b800a3bea03ac1c71af2102c20b80210116044c1aa840b180602dc0e38d79180e45b425a81b101aa05a43b4877702fd01ce9238c0e80db302c3998739181a30240398bf280af09ec0368012806309ec018805700260014036d4890ad2525202bc03128f2065420580730232320c036827b011e01d48488cdd077619443e5805680eb026c6a28cab1cd601d42a78d750c6e4e7203ace8708a63a3a018c0730232320c036827b0e8e027c2cb803120ce1a7429b90710cde00146f784e9013601d49d48dff2aa615f499d40759d0e3a2c220849f1d1900c62cb809f00e60464641806d0e8e023c01884e901361afc03a8cab0d2232ec05e80bf0e3e42e42a791e1001a030a05fc27b1d16085caa983c3082e005405f40bd99564ea495d82172aa501d666e865100af29642418c1e8063165c04f80730232320c13d87470026001403a84df2922372479d8cdd086a213c5d180310402015c08c8c830b620c24480409f80e6320c0368597081619cc08c827b0f960014274809b02620dac56d94d523b637242bf8dd51d923a2a036c06d00e7102c20b852480db0cdc0368483180901b620b806d04f6022c04f808f022619cc08c874700e619dc2cb8697000a050c04d87a729a901ce2058c0b18060d5404583911a4a1fa43f787770ede28fa036c27b0116027c047811306aa06cc3a38683082e102ca3c91691816300c0cb8119066e120c6028073040e0e441d883b719623dd47c6806d12ba08047a4409f8986136c6038c0f000a3f2a047c0e916fa134455481b3011e02f45bf8b75018a027a074c4d1155206cc05e8b7f011e177c05b87390916133c1fb848d08fe269c1c88a1b12162de2062c7431552023c1f880bd16ea008426c84df22d2320c08c8dc91d1d027e04f8b82811f2ddc0628b73081602f45bf84d116fa181439c808f163a02d42f0811516e9023e554808f00260c9c05e8b7f16fa1ce42688b7509a603a48d4408f96fa02f45bf8b8324b6135440187e316ea16f41f683c5011e1bf2062cb7716e6269c205848b16f902f607f8b7d16e602f406240ff882e2dca062caa909a210345ba8b7709a602dc6b040bd8e6a1cbc4d38b8316e60c4423f8b78804313445bd8b7f16ea2ddc01087ef0ede0f34554409f816e335a047cb7f16e62df4268808f1c1e2e0a047c39115522df408284d1013e2ddc1ce8b79090a269c002873f011e38bc25a879a813f1b0c69240959d563abc73d8e3b0fb63a5a02ec0cb04e5015e7408e911cfa3c7473d404d802601341a880050e7e0174065805680bb103402bc69d026e0834132861b045201da026c0050d3a085c02b932b009a0dca02bc01306a2001465b869d026e45e403a8f3b160a1cfc1e192f10e06005c8af805704c2105c7f284e280af19c41b0850509ee407c3844049800a14d201bc4bd08422df2011c1f103dd007e002873f0de615a42384013800a004c09b88411ace32da009c00502061dd2002c04100ae001432a86570e7e008ca8180130dae1b4c8a6801f07422eac08b83b100b9007e36b87b5013d004e07f80050e7e1be40248037003e004c85c800d012a243413286911e790256002873f012a1be2051c365236a1f0405184d92209028e16c889913e604445574095800a008c39f8507032a010e03788fc8027001401180430092015c00f873f1b920dd400980950b5a118204ac727197619cca0a80de808700146e48057009200dc00f865706e60e1c2b18cbb04c61182011c03706c2158c0828057009200dc00f80050caa195c39f80230df232ec39385670086098c6ef8d6b04e5010e65d853702b607fc49f81cb0e4e159c65d81050192010c85c870d035e407c6ef83d50ad9008e01b873f0e2a1ad48a68023127e08b430d405d84020172011c057003e31b48a686570a42015c10085f100461c6202bc11900ae1c545f140578092007c08c82fb01be0014a8181051d7a1cfc37c806f231a456c79e81348093195c8588005001e012402280950ce6015a04ac73f041a1a7a01bc6550cae1d6c183801f0e7e00dc5d190b900160254a4a85af19761fca04ac657006e0e1c32a875b060e0ec431080050e7e1be402e8201229900de32a86570eb60c1ca5f8621003e001439f8683012a028c37c92190d1e1ad43598557161600dc0dd8a2b047e076c15d8e55209500de04a80050c421cfc05186f90d662c2c90c94bf006d028e32a86570eb60c1c00f94950bf632ec339811b21ea032a04ac417009900de09e902b2661007e00f82170189007e0208217003d008e00283a11756045a00fc1030caa195c3308567229a007c01b90df1946025200fd2cb041e080c00f80a30772021408c8031000a)) (q (ReplayFast.packedGroup 6 0x4ec6e4820d0c02421c31382010e51048e1308dc900fa189c31085f91f3a0dd4aac8e290245050e313806100c60f0a06ec3cb0285017e20b81cb00be02f630a835906a21a8435a8417081a18a41308627018a085c05e806326ca0c9427886db183502f620b840d0c4e17e407884e302ee1c2202fc41703960d64377861506a21a8435a8dc9081a18a41308e290c4e017c05e81bd028e0b5c253832502f618fc08f80dd05a206ba0a3c11906b60a6c185817a817b017c3108e2900fa0d6437793091b92080410b82fd056a02f202fc3590dde372420690cb06b238a4031805f042e0b5a031c74104c247340d686150346103486584170c4e188403188eb0ce600148bc8f9103961ab4a7a8511132a3dfa0a1c08b0036161446c81118f821db40884063877a09848e681ad034638a420690cb082e188402f813b00c609bc10081430c6a487a0a1c07d0c4e18842fc93091b92048e843872508ba1d2409140639f1e467c7bf917880bf1d0413091cd035a068c20b840d0396017c08f82fd0cfe105c53f405f80be018c169915a80c30ec41dc840d2196105c13091cd034601840d6871b122e047c0d781cb02a20bec17a863d1efe045a09eceb3052e39f2098c68503b104be6398413032632e2091c45d1ca5046e1ac8ab70575016610b805881ff001479d40bd8c4217e431292450ea1025e13685930b1a293203ed4bf0196103403e82df0c4e188420b80bd012e087c10682610c1e029400d83690f821ee43b69119022203fc9009285169102f605e86270c42190205ec0cb081a02f208ac013156d04462098e1b169503fe22b9335083502f686580978c4e188404b407d80fa189c3108dc90196103432090cb012f38a4767407d8c4e02f40658085066e01f46e4806b012e03fc8128eec81ff022c00d84910e7a35c42074097817a032c0428096817b38a4a5f80bd007a189c31082610c5218547768eab1e123dc450c81db05160a8c7678e91239a3b7407d81ad059e37f2078c3c304a903a60778eef1dc608dc77388f10f9e1d94980802f1dda03a475a821d12ba014412680711b162da2074c1fd01c3087479e810304ca032c20680e10786185431493410e36473439340e1843a08dc79e8265019633c474e802d039a040c1d885f91dde3b9c2ce8377046e3bb42968ee50ab2374440b881b0e9e1e143b192ad01e218ac6ac84671dd2458c5b440d9882e032a046c08d01b208dc07480e1025d03a6771859b0f6503661078236811b47e411b408187623c4a03ac23d220101ce0489100802301cc0a581c7002201d48b68d790dca020428c85110562104430d407586b20232008d26f011a01cc6fd8011026e28ac3d38075017f032c1b9407580e649bc0088dfb026e0dec5158503011a01d420880bf0bea099205fc137041a43f404382190632190410084591db23c7475c408da4de01cc0088dfb0296071c23d8137220240ac37283a68103347c6b294db035d0046039808d0196052c0858b850022022c16f81c7017e020425a916d22d219a406c870b01d205dc17a830481d306bc1fe84b0817f022c00d83710f7a1eac5c28c3d02ce05a45f68c371af230fc13a826706b25352046c2fb00e5020600d808b0022108c7f3873b0ee101ce06580750216451430480730116023405f80810e8e540c13e84b5170a2f2461f8423036637845f68041114e4e72040cb850ae600445e48c3f187a4c7c1a682e51936020205fc0750746071c6d580be81b330fc2118c3d0efa30da05fc08d00e6022c03a8609228a071c0ae83731bb64f143a3827d0d3e45340638011187e108c5c2872d03660cd45f6832519e20872046c1c700ea0e8c07b81030c1245146ed8d7922da49bc8458dab262e02fc062808d12750316002869c817f24ec002832a80e7071c03a83a306e6376c05f874700e603146bc80050d3a485420492c312be1ae434e40c5838e01d46ed80bf0e8e01cc07583a301ee040c84588e91b5600a406c8fdb0022031464d8f131ca2366479440d9817e1d1c06c851f0a26010436c40d9838e01d405f950309d2376c3a3807306e6458c6bf8582817f49bc0e38075074603dc0818609228a376c05f87431af245b484588e91b56003406c82d70656023689e808c81b3344472f83de817f01d430480be818b170477740bf9ffa51ac6e483591dc1023610e852311de093c3aa4075811a238c0a981c700ea540c8b6866901b249bc32e843e80eb040c0e38039011a238c45d815300fa086c1078dfb24de130407e837300ea02fc1fe930121fa190434580c3229a00142f684e8818744f469f89a6817f1a741fe82d680eb0234471820f038e054c03e814903ee0dcc20080c9098203f493781031bf601d405f88970dee21b45c240bf89d2007400286ef046a1d52046c15302b101d603e88e300ea0dcc38580d90a0612ba03ac07d11c601d40e388bb041e086c6bc8373028e03642598715229a4d5432e8555040617a203ac40306e501ce23b85650ad61a7a00dc06d181a006c2408c0480372fcc00d809f00e6367c19b4073811a00c404f401b813e006c605841717e5006e00d85f9013e01b46068075059101b6036809e8037022c00d8b2f0bc20d5405a807280db00c45f9401b84c2006c1aa808b036201b45c88c02811b123c606406d8ea6027a00dc7690eee2ef404f83550116) (q (ReplayFast.packedGroup 6 0x1ec0e58f02819f0b1c33b80e4819700041b082730082083c5d18d6a817b027437088f71a3e1444002865e8173372405c40bb9532501458d40b98dc21bbc002809d03aa1bac6788754813b00041fd809d0fd502b67988118813b137c1b0409b80020d8204cc13305a902360e58a4e81030a44724407d91ee0754009949c80e7407c31740679d763afc1f28eb880c70c9c08a4061a27a48c441f405f9b5e0aea00ac015003a026409c81ae80b3134c85340558f9a0232026cdc121ad000606c8e290c4200046e4875500be016201ecdc90ea1000602c800100aa06a4130807d007a01ac042804d0d061a2c0408894809b00f42cd8059042e0ef403582611c3a087c0008055035238a403e86270c4217e4284881d0f1a01341938343067a022c87e8d4100e50136026873d23e235c4758808a809b06fc9f7804d01ae235c46387672232018a01ed4bf007901369f791d4807b098470e821f00aa00040df81a91c5201f431386210bf23ab40308327118e00f4070836904021f043dd876d0f3203540698243016e4fbc9248b4910860f9c75d403d84c2018410f805500020c9c46385f9009a189c07881a900fa0b7c345811f007a07a403380b727de2d3c42c80c516a1018671486270c423ab42fc804d01e2087c00080550352098403e895700c20b7c874868b028a047c01e881b03d21d8c03380b30f4a01c2033c21f037e035490b87670ed64464403824900c61cf4265850080c7283c0628b5880c338a431386211d5a000402a807d0bf203cc10081f9249202d470d88c51e8101660d4932a809b032c02c804d00aa06a41308e2900fa105ca5f83b1010e018c70e8067023e0274030809a813b0b7c10f812f108612d41158378813718842fc90fd220207e419e8bac80e701cc87e40678e36019c18b81ac80c738a4a5f8059076206a413086210eaa1d440f7845903b2018c16f811f0e364b748c78067035a47d4186933e80c738a43108755064e189c7ed8055000206fc03e85f9266e0da410087c10c4a1db470d924880b30ee402c404d809a0ec4065404d819609840d4804d00c61c6c08f82df1c5252fc04383910002015431084170136087c04e8843096a018490c409da7de2d2c04e8c5a813738a403e86210bf207bc920862480c752fc1308e290c2a188441c86a1045e1d540f785fb08b20762026d4bf0352098471486150c4217e412a83b1009a06b441c86a11f4e36a2026c5f90c4e18a430a8e2904c206a400082550762105ca5f80550c421c6c08f82df00c6013417a805f0662297c05d8754809b01340408f4113121cf45f7852716ad020605b80b5169e4fbc2488a0c80c738a4a5f80870bf2095431386211d5a06a403e805f12ae07e46de90111c4e1fea000c0d900c606a422282610896189c02a8081226607a499a821f1c521884a5f87550002017c16f8059023d02061c78343014a44643dc8ddd06de0da41a3873705be0314212406380aa06a41308e2900c6200440691190f86445419383430c420df423194bf0865018e02a873d038613fc0d48501096a4cac30980570916018a02bc00500ad018e20784d3072d01560d4805500c6006c0d480550872098459880b518264cac0408c1715a6134c6b08735182a017c00940818352098402a8b31087202d400d8081182614cc430408183520154031c41717e90156130805500c60364599406384c20154227801b01361dac40387690eee1d9c3f381a90c4213fc99594bf00c63d641f984b5078a0f9c0408a2a80c738a4313862104c2113c0e080b710c22cdca5f8ead00fa17e46e88817103642cc3b191ef015a387405c81f91d7e3aec1f280631d7102e6a5f82611c5201f410080b901e6004c3458b348173080c0a140ad8eaa1894193820304021d4499b8c9126d22a6a02ac09b0ece1f9c88c801b0bc602e49eb824b226638948f39205043e0f1406c80ad1b92015403e855b1c52189c31085f91d5a374440b874f08fe0e62056c05500fa156c71486150c52189c31085f917ca30848f091db1b92041c7568dd1102e1d3c1cc84671a75026e2fc809b015a0f3412a841715b102762f1809d23cd02b606c838a813b517c125409b803606a427f932b250a029404e8085015a20041e4833b017a1cd41bf82fb013502f628084d3075102b6130844f0172178c30a862922321f9c9eb824b226638949028487043e07a418a83c523c2476c08f8903020e4c6a04ec48d071902460488ea080cb1a347bf405f9b92105c20683270c420d641a886b504c2017c181800500de1c8c714809d00ca08e4193840d082e0d6413083510d6a017c181800500de1c8c04e8065017a372431090cb01ba0ef45154065815a044403284d3097212444fb4065951e033c9f7898900ca304c61084c71fd5044600d8337079616142488110813b0d641a886b500be0c0c130806f0e46001420b840d013a2c2c05e409d810a017c1a8835904c21ad4181806f0e463724206862101ba526c04e8a2b233e452206ec14306b102f6045801b11b2104c6388c6127de262202fc3590e820d4435a805f010a048c0a1811f228a09bc19280fb0c2a13ba02fc417039612d4130832700be02f406e412386b20d4420b80850286048c8ed84e282470d6404282f50dde04ec3a0826106a21ad4206830b028e048c0cc862e828f0d6404281430dde) (ReplayFast.packedGroup 6 0x184100803c80c314ec73d823d1d2500f608181bb0e0217040fc81411e3e107c7894033806200840198fcd05f900ce010857680630b7c0108001096a001400987cb064e00c44b4808b0abe01b432183690f821dec3b68a3e806300040098dc909be1d0c07f80050f96356c193840b0042520433a8031004606ec05185a2804733742218e8c804300cc687800100421bbc01991f909be1d0c0118d5b109d00ce00084df0042008c666850502ae00cc05f80c72586064c0ad4033804200040ad8dc90066421c28281572522137c8e4891f0e86008c60d8ccd0dde0c9c25a840b122e00f40758d3302064dfc08780e702b60b7c09d8061030e3cfc6a74061934e023c0f1867d0e6e0db43c587c10ec61edc6ac81a900c20c7425f83e9077e0f1c24c40618cfa0db43e091050b162aba01ec0010a0a055c0108023199a102c48b92d702b5008e011820f006708340ad40238066000438e80210dde040c2828dc9007a494c92880611142008a030c00100421bbc26f8505034e247c427403d8002372404e850502b6055c0a6825302a500ce0d88253000214148fc815702524a445f384df2392247c0108dc91a661bbc09d908702064dfc073810f1d9e00f4098915c804304ec00081030a0a004c010803323f22e8c0ad91c92522055c8a48061076201ec91892bb2172020c006916104661d5203dc0010a0a137c48f8d33174647e408187430a2a13949bf80e71b92043c05440618e8602fca6885f500c21bd2019c0210026000426f85050e8600cc05f85f50c3e01ec948815702560a84427407b8042000428284df0e8600cc05f861f109e02fc2fa807b057a031ca344033802602d40428032816b000408184df0e86210437a86af109e0824573846f0cb23f4203ec00100f602744208394806700048a4850525221b1c093857080430004081874300661bd435780211746141410791c925221582019c001004237245d1801309be1d0c03d86d524621b1c03e85510bb20564236847d081618ec107914922c2040c01991d1022614ec7458332806709544d38aab17122e2c0c08b6c8043004c3a180330042534491886c70a9e102c0f840218002141401991f92522137c8e4891f2292040c3a186f50a2a12ec272806108162c1c8fc815b05be12d4010823f02c21cec3018f41016a02ea054d37f210e078c3c587631ab2033472540618002141405f83870712143c0068cc7094900ce09380010206137c3a18061095a01ec08b94710066372408180a921f900ce0198117010a004c9e241179a1e00ca054c07503a5018600981030d8e2104030917724a20e9405f406182061d0c00986c704121bd2019c0130002137c28291c92522247c01986c7109d00ce000850502ae4a448a4815b02061d0c256857100f6020c8b08ac10a7607dc6e491008003040c00086fb0e861be4357921900261b1c347854f05ce007c8b682b8803f3724815400182060004100801f000a05e200fc001003e1d0c8b4840b07260bf42838197006645e43798cfd05ba1ad428b887680674f8436b806f1d8e0b7433d871d0a9e00cc1ec90cb07ba0184428801d03e500ce019811680931c74129938a803f00048b682fd0e8638bc037831280031d0c8b48001003e012408c874303ea096c05480011e2e285a0fac0a9000201bcaaa8a16815300042db8dc9092e007e69991f905990006000801f0e8645a420581a302f202a450b826081531d0c8b4854f0762085450b80a882f31d0c6df400182f20814000417980220462000c1a304ca3f2c3a186f30d621ad4357817904c607d414081fd053600020bcc389001a003c95f828702f223f2132c26522da0cb2136cd37134d09960d180051ff9098e3a1861703fa1552130d2310b6e3fd4884849684b71bcc5d584468107069c0414259879616da04fc25918520dfc08a809f011e2b74269888684b309640818115181a2b746e485c109be13647924259981a04541ae811518621cb41bf8add16de1374125c69b105a212c8d9424998322f045ee40a1841e028402a82491b922592124c20f0142230c40540a180aa09241de868b0141092602a8649101508ee1c18e9d0a96211202ac06b00aa021408c4235a66e0a8c480422faa3e026a115c4290b7e0522105c0d31e8202c405987a5065d07fe2a185d483ef082c045400180021a8a010c001004106d600081b483e700046504101800204020f8c0010dcd0486000812083ab00043a641c580021eb20e1c0010de106f600085ce837700049af41b7800213da0d8c0011ea506b60008b9c8353000434941a580023a520d1c0010cd5066e000862c8327000430d418d80020f3a0c5c0010bcd05fe000905c82f700046324175800214fa0b6c001031505a60008c9a82cf00049914165800223b20b0c00115910576000912682b300042fb4153800209920a4c0010a15051e0008ab2828700045234139800231f2097c00114f1048e0008a92823f00045464115800230b2088c001175d041e0008c2681e7000454040f1800228f2072c00113f503860008a8681bb000464640d98002295206bc00118e9033e0008a948197000461740bd800231da05cc001191d01ee000809d017201ec26f8e1325860974132407b8002032c05e836107fa0fe413980410172027415e86ef000a0994a3a825d22c2033c10e808500fe)))) (q (q (ReplayFast.packedGroup 6 0x482c018800126aa27fc3ce944108323bfc2ed835705fe008a018c73b004200244fc84d909e5008e0df87c10f761db43cc80d301aa1e9405880b300e21d743af87950f1208941218241067a20a2004c5c10042008c269879b06920022011c4ff00ba026c26580210156279c43d83f103821ce489783b5220e44a46b0880510061c1c2ee85db032202c405987a50fe21f8c1f783ed0a620f1401b86fd07220e7423589f480430084000842907360cdc26e822b069e05241c68365101100861cd83ab066e097c1c64011802200049aa801100022adc1ac81ad1b923bfa00ac39d2a0900460478015002213f40a340158042008c9cf8015132e0084011c013134e122c00840158062008c0108015134e004c5d0401580220054897880d0f86325434590f9011d00560118021002a0042018c01100460024010801589ea004c00a40098e7207048979129192a441c40288011006203490d87070e0a177c2ee85db1ac21ec43fc87990fc6063c0c880b101661e941f683ef06ee14c401e803709360f4c48287e10fbe00c43c0827102d60024319403786ee00dc1e989050fbe10bc3c0403d839a07441204037885a10ac3ab400986ee00dc3c6803125fa09040e883010012113423280f4806f1f841e9844d093500c63cb878d044a4bf4120402380221b04047834510b21732010c3270022023c8f884b506b2017402b80158916269a008c08f097a06fc088873b00420c9c1b787c10ef6005416f8011144e2ac46b8817d0d5100860108bb3002a0b7c0088a2702a60444082801305d2454c90c84b5006e2ac2010c4bd011e06fc08886c1068a16fc7f08808802b005408884bd040200840478153037e1054a1e87bb0bbe1e645d2951f043e15d45584021822217045cd40158046008400a8011144d005625e8111011e10543e0876d0ef600544d38733156204ec08588dd11c22e6c10584d902c612a2011c05517190086364823702b605045134015971a165c0478111097a2ac40628bb317622e6a008cb8d011e04ec08884bd02a609140088b65087a10543de87af002a269c362927f091200843eb8f42804309140888105174a0e745028b9b0b8240ba00ac4bd022210543dd88150b2e3bec06286470d9a2eca008c153171a00440d18f47002a01ac09d86c502823bec364801d9b16037a00acb8d028a00460478111097a06e409d800f151e00443b587bf236a0c9c00988d71765004606984bc801f015411b4001802a0004007827b002205ba007c05b000200546e4801d233e1d0c26f8051001e3c7c2208f0a803b00546e4801d0eaa1d0c25d8841103208b200ec7430002137c00a80510026003c5d18d8b041a084445184bb24fa2fa2007c001002a372426f874300b60074028803d001e0084011919f0082021c333934d0061016e00080151b92137c28287430dba1bbc02d806112764c5c8b38ca700da04b4450807583b211640f7406d82320052030c001002a468428886010a0a36cc0d0919911f9016e08c820d041e553a01ec001002a372426f8743003a0144007803d0042199c020802280a3459c94d86af0de900f600e8013002a372400780210eaa008c018881902324d34918823102761c041008245006b07e4019d2b500a2322a018c0011b9200740078021011615cc00984df096a161c06b8c6b003617f44324023800200546e487550a0a12ec49d860b1b65008600a8ba31b16228c25d823e803b000400a8dc909be14149618e1300fa1d5407b8011229d003e00a8dc9003a12ec49d8ba3008e1d54007811c803b467c6c5807521f9003e007801d1c0e42ea00ac0010e86005401880230042001437786d503fe00f429d4021806600c401186c90002005410d8d330042040c3a1884f014e016c6e48e8b028a0cda019c0230062000400a8d330042040c26f85050e861c5438e8599109e356c66d894b1e96384c6ff8e8b04b100c600a8d33006201044274031802a34cc01081bb12d2040c01885c1006900c60028d828047086400ac021002a15740108001020600540188dc90066008c62380611d1622bc6c982fc80c3000426f838723da0e24289800f08763a32011c0050f9600546e480010a0a1d0c26f8437000a008a019c01500420cdc01980050f96120c61a4033804200545ef4031804200542ae86c9018a3c1200ac0210002137c25a840b002a0314018819d007a0ae429d826d190600cc0308189093a025a01ec021033a102c00084df007a269c13686c90796062404b833f098e308a01ec021033a102c00084df007a1b241e58189012e131c030808f05e22942030c2ef05e6289201ec19d0816320c0d580338376015411b8899028209a2018c001002a0314205802109be1bbc0508031033a0c9c6e490cd049a2a2452b8d5114f500c6062802104b1005620580210002137c2828743006200cc00a803d0dde213c9738101129215da01ec021002a0ae400d8343011500560198021002a040c03e8dc902063a2c0dd85c108b63c2a00ac0330062102c010800109be14143778dc9007a02741ca84a707b6005433f82fc807b040c1bd8e8b0c821a141364033800200cc6e486ef064e0ec4018840b0042137c25a82fd1b2617ac01e81bb004500f6111836505be008c6418929113205c2019c03307620004018802109be0bf46c985eb174647e40818dc9210e) (ReplayFast.packedGroup 6 0xd4473f8bb9008a093477d81052a3e0e7c6b593d1004e03a404c80fd05d2070c8f08b0f0f3501960ad806880af01c4001805d1b92019402b80830432024c00893330f3d024e699807481070024082821d1d5a01dc008933329c2020c0498d7d00b63a5a049c01102a6091400481df01263b04019813b129229fa049c0090d0a0a6402d8eb281073cac75582991db90196038800300ba06cc0418065013501de3a881d91d9e1a1403040658dd21b74004821d02a617d4a8f8ccd01920b7c193810500220d4480f82290126062c2aa80770b920192049c4b5078a35ac1c18113030a1de43bb87e50f760da41f5801a8107372403881530006017400482190136547c17c92f30f3e0042038c00300ba041400980710126020c6e48036810708446e4820d01560934866815b0105024e082805d0006145437d8071096a004c0a9810b012600dc108820d015609341a1811503ae30a2049c0090126375a01bc00906ce255c0fc803704323ab4333809d8d0a016a01bc009043a34cc22c803680e3083c10b80850232008a001c05d000608346c5826f041e3724034d0cd0041000e002804100ba002408280030dc601bc36b8dc9013a054c10b824506a2027c09d82f5019e0f0c1ba808700e2012e80f8473044e094431a90b70c7a1a04317806900960422067c06f0dc6153c051949b08e608a429440a3832a06846d99148813f0d4410b81530dae01bc3718005008200240e582fd1292248c02485fb11ee0b2c04f921f0785027e0a99063036e407c0d7409d80060c9c002804100ba002410e806b00aa021406987690ed61ddc3df8021151e00b6248911518fe027c61140039b92010402e8105000600b41a48010805b04ec00481f90cce3a7c0a98245010a255c0168032800704140208ead001207e43338153039609140678e9f0006077c04e89570d560434019409d8eaa054c128821719521f249a0400382a60914333809d0006255c10b80a2819f00141a1927880eb040c03a40cd82ea06f40bf8c28818f000432e40c39a36196a05fc4ab1b19014e324805280b3070402c40bb82063bfa05ac1db058a025a059c0091dda3ad4778852f00b502c601e8010811302241d740ab841a3724015c02b1dc101c676787510066189201ec071067a2b0c1a491fc805708446e4820f03b60aec08180091dfe3adc296868b00b500a61088dc9041e091408180091746046c1ac8ab703b63bfc75b82c51de5007e175853d02da09247078a3a800f08446e4820f00da091408180090e2e094c058801f000e0d6401485130aa207941b18011051e00ac5428d9f15e9001e00f84eb000d00a61d9801f01620844107824500120044858811b06b22adc5dc802903b614ec015813f051a18ec0198fe2803f02c400384b50bde17cc38e820d0422040c00480010b6a00f42a88515064e02ac8f8801f1bd215140c4879b038902ae0088a8f1bd22f6201ec5f3042208342f785b5000202c400384b504a60ecc008803d05d2055400f833d1c0100f6387810300124e340fd83511839007e00882e902aa070c4439222800f2e8c12985f50e2e1c3c38e820d042237241078103001202ac34c8cfd01620d641b1800706462b3400f8546800f040c1b1820d0422083c004819f05b600f48b58bd7063e2b34003845f1de500f61b2803c8163094c1068dc901dd02ae12985ef0be608346e4820f0206002400e855103f60ecc31d80ab0caa188c47e916b142e03ba055c20d041e08440818359228e2b34815936b0012151a015c29f03b60aec29d802b027e0a9c054c0331fd1029e00786c902820082051c1030b0d00d6081800912ae421c01a409d812e4ad4859878725fa3a7a04bc10300123c847cc409188e608a42b3408f8012037a045c103006d0076004801c81070d0c52b407d82a64ccc4a44071867a0d2456e406d80ba01b40008dc902d2040ca358efe80db014402e406182060024767862500b7054c122855b03d900666c5875d0eca42cc40e92ab1e6a0ad415b8bd71c9100260fe8dc900da00643aa80510011006600c8008806f0244779400980da07f402d805d0762026c1ce8009076e01840828dc9006e3b3c16f868b00e201ee062835880e30b7c0828b1f21fa0b5c0618a2a80c304146e4806100db093c0a9406183fa1d5202dc00901361bf40a9403d8a7a0ce40b683e10491002601e8009013601460008358801307f40048103040633c46e4803707e201441fc8df480a3010408187511d9e156495987d90e9e1d9440b8c911202467c7ed8087002215ec1788d58807b07f40818cf118f100260fe8008803f007c62e8687159500266e48cf10206080c3a88205006e0b7c0d181d91d9e0024008879f054a198c878851f0a263a9c01e8df50d3a285c2e58cec807b11a43d04009840a080c0818cf11d9e00dc16f875112561a740ad8009213100de100933680470ab40084021866e00260048021023e132c07280090042047c46c80d88043002400080cf0042048c39580e50c9606ec49640218012000406785c50042054c0ea80d91fe60d1426287bd0f821eec07087af0eda1e6440a8b91048604bc10f85f50192547c0cd927103d2081c07880f3024a19b4160826723b6050c26b86ce8013008400485c1004627b4529803100022962018c72d09ba0d3c12540238b82372401081bf0e76)) (q (ReplayFast.packedGroup 6 0x2c008802f00d200741068033004a018c55b82fd0002435c01e4033805e0074100815306b20d4400286d70dc601bc17e80491aad00be6e48023840208340058094803b002c1068c6d229200742a7804d004a030c198926922c100760d8800b041a04ec1008011048a372400e8025006a02fa00ec00b1b92421c122813b00464ccc00e402386b20004117401d9a9e061c0198f2f08ba3e6a00bc00b099a0aec017800b03b60aec0198f988017004400b8053001637ec01c801d0045002e00581dd053601040224053802e00e40ee85730041008e0058058802f37240118201043204dc01c81dd002e255c008800b00a6076c1488edc80a700e46f2813703ba3f6c0298f20802f008c00b82010432016c02f8061007204dc27082df03ba054c03687510786094c1288391051201cc03e806480c304dc10c8201002e008c02d805f064e0b7c005803903ba018462e815300da3b3c1e1825304a20e4414480731292006c939817b0b8e07247a180010816036a030c2190402008c00b805b00be04dc01c8de503ba3f6c16f815300da0f0c1c880530c4a094c128828900e601f491280611456019600d927302f6171c7a1899c80c335ac705405382a60914029405f8dde02b202dc011001600e402f813703ba3f6c008800b00c2016c76e82971d210186005813c80b7054c12280391bca014e019848f00b5008e6e480170432014c8cf81370022002c01c81dd1ed6008c0a98245006a0fd40a082911d01014e00b919f0022002c01c805300bf38e414b8e3e80a7005c2a782190022002c0ee805302a6078402f8683000a1a54030809106a5017e0a98949018e29fa029c017007201361ac8153019e0d42011c00b00720aec15482911cad005e6e481370432005c08782010072077403683c300ee008c6f692d30c82019c04e831a804700e46f28137021e00440118f2b1ca63c341c281831d81008e01c8de500160a6476c8edd0d0a257475940179b92004401181370432043c100800b0072077400b866700be0e0404e83668047002c1558080802f005c08c8153008e002c01c815106b20d445cb80a32935005e008800b00ca337414c8e808017372400b863b001637bc002921e802f005c00586010022077425582c2802f005c100802305ea0bdc0058d33026e043c01c81dd00ee0c246da804d006f000453f4023807207740058d33026e043c03b830904fd005e008800b0c02014a006c14f0575002e0088103002e010400581dd043200348728022802f054c122800b03ba01e409b8201002e00dc8518adb01060bf434a869101da23e422d8984810700e40ee813b1bfe00d433340378022077c09b8039006e37ec25582bb0a76076c1578141015100de01c81dd006d005e03c8201026e054c00581dd056a0bdc17a80170cba00040e58c7900af09446a94017802204dc02b8dfb002d015e01c81dd0956015c15d853b03b653a444282af1fd100360ee800c802f07741b38459011500361b382a52681002e00b80fb001a13c401c82190402020c331925521e2146c18481532a3e42d4005811922960ebc1e1806c8107005c006807585ea0462006c017216a003403a8309286a08ca03ac0791b9201040ee807480f3077401c80218012087200bc02100de197403c8021043218ec01c82f715b6472c6f880171976332c03640798072077404780219b920082035ccfd0335008601082190042077409b815f00724ccc03b40218e4200e40ad806b22560082035c0391c8901a649a80051d9101961578e1e8073085c0368085002201b4035800f00721f249d2806d00d6003c00880390f920a741458b5b1dad00e603683bd00da0214034803900ca01b4035800f0406004451890b526a20262034c06d010a01b4101806b001e0044324804100ca0a8c145827b03ba07140ef807905c601147a88f450b82073a032c06d010a04646e4806d0b2e0314008806b001e0a8c145827b03ba08d46da8e8080b307743cf405783ba091a022c1dd192e3d82018c369264206d2016c24d0165007e04d8dc9003e000c02e8009020a054c122802d25ee0d5ca3a8eff057602ac1db83b1016a3bca016c00309d600c410c81530bea0324122805d1b9200b400f8003020a011408580572376062c51581eb003606942794057841a086400481532a3e0f8c6b58011156e0d6476482c2808b01741f8801f008a46ec94683f91ad63e3c0048e391d2239f47108e888063000c0f3800300ba007c6e48065003a3bec066810b005a075c279815d185600c46044045800604140f584e703ae0574792402d9b92000c01686bb017a097c065402d8006041405c815d06b2483200fc06b0006007c0b286bb00b235c4607401f80ba085c035808500aa001c77d86470006447406987690ed61db440a87bf105a007c6fc88d70171007e61588b5020d001e0018009003e3c5c53f400380ba002408281b30006054c0388327000e01ac10b808500fe086c77d80a10216239c069818f0ed21dac06887770f7e12d467e86d1049a008401681211851001e001805d00ae08341088dc91df609340088007008a04e408a80dd016e1432022c00700ba015c108807100060c9c1068dc900ca2e8c1e18391008a093477d81b32a0e305494c86b7015e0232003c05d00ae08440388003064e08340a98dc900ca2e8c1e18009000e) (q (ReplayFast.packedGroup 5 0xbc011800b08a1004e00d8459002500de29d845b002500a601481528017002c11d403584d6054a019c28502a500c61148152805f002c7d9402780163f3a012c00b1f61008e0058f96803f002c7dd401d80163f7a00dc00b1f9100560058fc68027002c266400d80163a7a003c00500f60034042800500aa151402880070311003600683590002001406280150026151400f8188802700440fe815b1772144c009933322fe005e0aa801f157a488a00ac00506b2000400680150232029a00acba30786054c0fe815b00762ee46c583510a26004c1138015004e03f444b4015873e026a009c3a302b6054c09a825d04ae198a006c021000b01b410b80051bf6001401280330002193c006811901f613c41e1820d1fb60bd473190a321e2146c8a5802310de0074317400d800a046400580050066000432780a5005e004c00d84b5004a0f0c1c8820d010e3f6c100801105be04ec0a582f5001a1b9465a90fd00621b8436a923102a60304a7f8245178a0af46e18017006a199400a833d1586063439c8501100a20043d787e7006e448c27684511a4a013c15f8bbe806f110473340318016402c8198295106600c200dc02f000a006c01986fb00ea428a019c0050066046200dc0050232002c01283c3005e00141068201002204ec17d80330df62064918800d02a6030412294d5002e468c19e90fd003500361069183001900ce09d802f041a080401b4025800a011c85a820d005e00140088119001600940a880331b6606848b083308067002c56f8024805f00141ac8001005e03ec2788601078600cc66683ff013500ce03793330002193c67e811901f613c417a8e6321e2146c8a581b6805f001401781188063002c019402f807208347ed8005005e017c018901f00ed00c63179439007a0662017c00b06b2000419380050216083400882df005e407c021864705661eac3de8031008a05cc11c404582ee0d42021c02f203e06840358358805f00e41ac8001000a00bc317403d84a223f201cc359000a011c000864f023a23a401c825102a500e600280f911f900d60058ea0803b50e404440059b920012006c153066200d2002c005003a08341008011001a0004009803903960bf40a98245007a015c3aa403d801646ac1498ec712ae02c404b82c5017500e6005800d000a007410682010276423c8a48153048a005c198916121e22fc2006c005041a080455b800d006f054c55b8035848a005a011c20d00ed00166e4801d078608040118359000a01bc01a82fd1d8e001401b40358dae1b8c1ba806f000a0834847803502a6012c1a84035a292010a019c4591f3500bea1c809a803b) (ReplayFast.packedGroup 4 0x11000e000456f83590006084402080128007000c003800106b2040c002800902b6002c0fe801480170044001800700022b7c1ac8103000a00240ad800d007e00e2004c0110006001c0008adf06b2040c00284ff041e021401280090069001e0828011000604ec00280071a66084c020821b040a057c0ad83a300ba163c2cb800b002e04aca19867900620882003c105000a000c0368085000e211c137800f03fa362c6fd8015108237a45eb9161066200aa00acdfb00222e8c56f811b03b63b8475b8ef3003238b2007c005000602140104009841e000c34e80c506b2038c03180368007006c00880091a660844020806d0b2e007c0818545038a00742df80270002000c0c440098022040c0048ba3002a01b40038dc90046003c0168d8b0d92116c77140238a8a071401785bf069602ea00ac009018a00a2004c0110206008c03680070012087402a8545038a0054017c027000201c40c44027915a3fda011c01102061a74062907100da001c013802f02ce008c00ac5bf06960052017cadf0049009e0d189070a3a037c31d803300fe04ca00fc02f08b2007a00ec02708b2007201cc3a3038e23a2011c02305da2f1a011ca5905c2290200dc137000b0864002400b801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32174 : (runProg 6 (evenMask 217) (s32174,get4 s32174 0) p32174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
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
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h22 h36 h42 h44 h78 h84 h86 h88 h90 h96 h102 h104 h106
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32174 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,Z7483,(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4952 u90 90),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z2010 104),(R (R Z5716 u36 36) u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2881 u24 24),Z6580,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4078 u96 96),Z7852,(R u84 Z184 84)⟩,⟨(R Z1283 u90 90),Z5044,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z5857,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3068,(R Z6888 u6 6),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4520 u96 96) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,(R Z5169 u78 78),Z1452,Z1452⟩,⟨(R Z2478 u40 40),(R Z6087 u6 6),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3234 63),(R Z6991 u6 6),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z694,(R Z4763 u78 78),Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5540 u90 90) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2678,Z6250,Z2678,Z2678⟩,⟨Z3464,Z7146,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,Z7641,(R u65 Z30 65)⟩,⟨(R u22 Z1025 22),(R Z4971 u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5743 u96 96),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6664,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z244,(R Z4142 u78 78),Z244,Z244⟩,⟨Z1301,(R Z5098 u78 78),Z1301,Z1301⟩,⟨Z2327,Z5966,Z2327,Z2327⟩,⟨(R Z3123 u108 108),(R Z6907 u6 6),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z512,(R (R Z4555 u36 36) u102 102),Z512,Z512⟩,⟨Z1496,(R Z5427 u90 90),Z1496,Z1496⟩,⟨(R u113 Z2535 113),Z6110,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3259 127),(R Z7026 u6 6),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4820 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1799,(R (R Z5558 u90 90) u102 102),Z1799,Z1799⟩,⟨(R u49 Z2719 49),Z6314,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,Z7192,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,Z7684,(R u65 Z67 65)⟩,⟨(R (R u22 (R Z1099 u6 6) 22) u24 24),Z4990,(R (R u22 (R Z1099 u6 6) 22) u24 24),(R (R u22 (R Z1099 u6 6) 22) u24 24)⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z5766 u36 36),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u113 Z2955 113),(R Z6719 u6 6),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4179 u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1367,(R (R Z5128 u36 36) u78 78),Z1367,Z1367⟩,⟨(R u42 Z2354 42),Z6022,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3177,(R Z6931 u6 6),Z3177,Z3177⟩⟩,⟨⟨(R u44 Z580 44),Z4676,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1513,(R Z5469 u36 36),Z1513,Z1513⟩,⟨(R u113 Z2568 113),Z6154,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3292 127),Z7051,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4858 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1863 104),(R Z5604 u96 96),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u22 Z2769 22),Z6478,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3618,Z7242,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4008 u96 96),Z7733,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5017 u36 36),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u42 Z2154 42),(R Z5802 u102 102),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6747,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4407 u90 90),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1395,(R (R (R Z5148 u36 36) u78 78) u102 102),Z1395,Z1395⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6055 u6 6),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3215,(R Z6971 u6 6),Z3215,Z3215⟩⟩,⟨⟨Z618,(R Z4733 u78 78),Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5512 u90 90) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),Z6194,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3355,Z7115,Z3355,Z3355⟩⟩,⟨⟨(R u22 Z882 22),Z4894,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1923,(R (R Z5654 u96 96) u102 102),Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6532,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3670,Z7296,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,Z7577,(R u1 Z18 1)⟩,⟨(R u84 Z1005 84),(R Z4956 u36 36),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2029,(R (R Z5721 u96 96) u102 102),Z2029,Z2029⟩,⟨(R (R Z2885 u24 24) u40 40),Z6594,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4088 u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1289,Z5049,Z1289,Z1289⟩,⟨(R u44 Z2252 44),Z5865,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u44 Z3087 44),(R Z6892 u6 6),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z455,(R Z4534 u96 96),Z455,Z455⟩,⟨Z1478,(R Z5180 u78 78),Z1478,Z1478⟩,⟨(R u49 Z2509 49),(R Z6092 u6 6),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),(R Z6998 u6 6),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4767 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5545 u36 36) u90 90),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2684,Z6260,Z2684,Z2684⟩,⟨Z3489,Z7161,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3829,Z7648,Z35⟩,⟨Z1064,(R Z4976 u90 90),Z1064,Z1064⟩,⟨(R u42 Z2084 42),(R Z5748 u96 96),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6696,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R (R Z4152 u36 36) u78 78),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1305,(R (R (R Z5104 u78 78) u90 90) u96 96),Z1305,Z1305⟩,⟨Z2340,Z5986,Z2340,Z2340⟩,⟨(R u63 Z3128 63),(R Z6913 u6 6),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4590 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1501,Z5441,Z1501,Z1501⟩,⟨(R u113 Z2540 113),Z6122,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,(R Z7034 u6 6),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z752 79),(R Z4825 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1813,(R Z5573 u90 90),Z1813,Z1813⟩,⟨(R u113 Z2733 113),Z6346,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3563,Z7218,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,Z7691,(R u65 Z71 65)⟩,⟨(R Z1150 u24 24),(R (R Z5002 u36 36) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u42 Z2142 42),(R Z5779 u36 36),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u42 Z2975 42),(R Z6723 u6 6),(R u42 Z2975 42),(R u42 Z2975 42)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4314 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,(R Z5135 u78 78),Z1376,Z1376⟩,⟨Z2358,(R Z6031 u6 6),Z2358,Z2358⟩,⟨Z3197,(R Z6937 u6 6),Z3197,Z3197⟩⟩,⟨⟨Z593,Z4692,Z593,Z593⟩,⟨(R u22 Z1517 22),(R Z5473 u102 102),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2572 113),Z6159,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3298 127),Z7064,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4863 u36 36),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1874,(R (R Z5608 u36 36) u102 102),Z1874,Z1874⟩,⟨Z2781,Z6486,Z2781,Z2781⟩,⟨Z3633,Z7247,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z139,Z4020,Z7757,Z139⟩,⟨Z1236,(R Z5023 u102 102),Z1236,Z1236⟩,⟨(R u44 Z2191 44),(R Z5807 u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3025 63),Z6763,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4454,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1401,(R (R Z5153 u36 36) u78 78),Z1401,Z1401⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),(R Z6062 u6 6),(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨Z3219,(R Z6976 u6 6),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z622 15),(R Z4742 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1627 u24 24),(R Z5519 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2633 113),Z6202,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,Z7122,Z3393,Z3393⟩⟩,⟨⟨Z917,(R (R Z4907 u78 78) u90 90),Z917,Z917⟩,⟨Z1941,(R Z5661 u96 96),Z1941,Z1941⟩,⟨(R u127 Z2840 127),Z6548,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3682,Z7352,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,Z7587,(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4962,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 Z2064 104),(R Z5726 u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2891 104),Z6608,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z225 65),Z4104,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1293,Z5053,Z1293,Z1293⟩,⟨(R u44 Z2261 44),Z5871,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3101,(R Z6898 u6 6),Z3101,Z3101⟩⟩,⟨⟨(R u42 Z475 42),(R Z4542 u96 96),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1482,(R Z5187 u78 78),Z1482,Z1482⟩,⟨(R u113 Z2526 113),(R Z6098 u6 6),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),(R Z7006 u6 6),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4804 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R (R Z5549 u36 36) u90 90),Z1765,Z1765⟩,⟨Z2690,Z6282,Z2690,Z2690⟩,⟨Z3503,Z7169,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,Z7659,(R u1 Z43 1)⟩,⟨(R Z1072 u86 86),(R Z4980 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2121,(R Z5752 u96 96),Z2121,Z2121⟩,⟨(R u49 Z2932 49),Z6706,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4156 u78 78) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1311,(R (R Z5111 u78 78) u90 90),Z1311,Z1311⟩,⟨Z2345,Z5996,Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R Z6917 u6 6),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4628,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1505 22),(R Z5456 u96 96),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2544 49),Z6130,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3268 63),Z7038,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4838 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1845 104),(R Z5582 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2744 113),Z6436,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,Z7227,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,Z7701,(R u1 Z91 1)⟩,⟨(R u88 Z1158 88),(R Z5007 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2146 42),(R Z5785 u36 36),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u42 Z2984 42),(R Z6729 u6 6),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),(R Z4334 u102 102),(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨Z1383,(R (R (R Z5139 u78 78) u96 96) u102 102),Z1383,Z1383⟩,⟨Z2362,(R Z6038 u6 6),Z2362,Z2362⟩,⟨Z3203,(R Z6944 u6 6),Z3203,Z3203⟩⟩,⟨⟨Z603,Z4700,Z603,Z603⟩,⟨(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),Z5487,(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2576 113),Z6166,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3319,Z7097,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4868 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1896,(R Z5623 u102 102),Z1896,Z1896⟩,⟨(R (R Z2802 u86 86) u102 102),Z6498,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3642,Z7256,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4034,Z7766,(R (R Z165 u20 20) u36 36)⟩,⟨Z1254,(R Z5027 u102 102),Z1254,Z1254⟩,⟨Z2231,(R Z5812 u102 102),Z2231,Z2231⟩,⟨(R u127 Z3049 127),Z6828,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4472 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,(R (R Z5157 u78 78) u102 102),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6068 u6 6),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3223,(R Z6981 u6 6),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z657 79),Z4749,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1631 u24 24),(R Z5531 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2645,Z6220,Z2645,Z2645⟩,⟨Z3410,Z7129,Z3410,Z3410⟩⟩,⟨⟨(R u84 Z948 84),(R (R Z4912 u78 78) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6560,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,Z7397,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,Z7631,(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4967 u90 90),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2074 104),(R Z5739 u96 96),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 Z2897 104),Z6624,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z233 65),Z4114,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1297,(R (R Z5088 u78 78) u90 90),Z1297,Z1297⟩,⟨Z2317,(R Z5955 u6 6),Z2317,Z2317⟩,⟨Z3119,(R Z6902 u6 6),Z3119,Z3119⟩⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),(R Z4550 u96 96),(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z508 u78 78) u90 90) u106 106)⟩,⟨Z1492,(R Z5192 u78 78),Z1492,Z1492⟩,⟨(R u113 Z2530 113),Z6103,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),(R Z7013 u6 6),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4815 u90 90) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1789 u36 36),(R (R Z5554 u90 90) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2694,Z6298,Z2694,Z2694⟩,⟨Z3528,Z7177,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,Z7676,(R u65 Z63 65)⟩,⟨(R u22 Z1083 22),Z4985,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2133 u106 106),(R (R Z5757 u36 36) u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2946 113),(R Z6713 u6 6),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4172 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1355,(R (R Z5116 u78 78) u96 96),Z1355,Z1355⟩,⟨Z2350,Z6016,Z2350,Z2350⟩,⟨(R u127 Z3163 127),(R Z6922 u6 6),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z562,Z4640,Z562,Z562⟩,⟨(R u22 Z1509 22),(R (R Z5464 u36 36) u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2548 49),Z6139,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3272 63),Z7043,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4851 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1851 104),(R Z5586 u90 90),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2755,Z6446,Z2755,Z2755⟩,⟨Z3614,Z7236,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3978 u78 78),Z7729,(R u65 Z116 65)⟩,⟨Z1167,(R Z5011 u96 96),Z1167,Z1167⟩,⟨(R u44 (R u42 Z2150 42) 44),(R Z5790 u102 102),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R Z3012 u106 106),Z6737,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),(R Z4374 u90 90),(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1390,(R (R Z5144 u78 78) u96 96),Z1390,Z1390⟩,⟨(R u42 Z2366 42),(R Z6043 u6 6),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3211,(R Z6961 u6 6),Z3211,Z3211⟩⟩,⟨⟨(R Z614 u108 108),Z4716,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),Z5505,(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2597 49),Z6174,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3326,Z7106,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4875 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),Z5648,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,Z6522,Z2806,Z2806⟩,⟨Z3651,Z7289,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4048,Z7786,(R u84 Z175 84)⟩,⟨Z1260,Z5033,Z1260,Z1260⟩,⟨(R Z2238 u108 108),(R Z5816 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3057 127),Z6847,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4516 u36 36) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1430,(R (R Z5162 u78 78) u102 102),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6078 u6 6),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3227,(R Z6986 u6 6),Z3227,Z3227⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4757 u78 78) u96 96),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5536 u90 90) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6228,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3455,Z7135,Z3455,Z3455⟩⟩,⟨⟨(R u84 Z952 84),(R Z4917 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2004 104),(R (R Z5712 u36 36) u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2859,Z6568,Z2859,Z2859⟩,⟨Z3733,Z7432,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,Z7567,(R u1 Z6 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4953,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2013 104),(R (R Z5717 u96 96) u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6588,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4082 u36 36),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1285 u90 90),Z5045,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 (R u42 Z2246 42) 44),Z5858,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3071,(R Z6889 u6 6),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z449 65),(R Z4522 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1469,(R Z5170 u78 78),Z1469,Z1469⟩,⟨(R u104 Z2494 104),(R Z6088 u6 6),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3237 63),(R Z6993 u6 6),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4764 u78 78),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1712,(R (R Z5541 u90 90) u96 96),Z1712,Z1712⟩,⟨Z2681,Z6254,Z2681,Z2681⟩,⟨Z3465,Z7148,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,Z7642,(R u65 Z31 65)⟩,⟨(R u22 Z1026 22),(R Z4973 u90 90),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5745 u96 96),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2902 104),Z6668,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4144 u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1302,(R Z5099 u78 78),Z1302,Z1302⟩,⟨Z2328,Z5968,Z2328,Z2328⟩,⟨Z3124,(R Z6908 u6 6),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),(R Z4568 u36 36),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1497,(R Z5429 u90 90),Z1497,Z1497⟩,⟨(R u113 Z2536 113),Z6111,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3260 127),(R Z7031 u6 6),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4821 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1800,(R Z5561 u90 90),Z1800,Z1800⟩,⟨(R u113 Z2727 113),Z6336,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3553,Z7215,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,Z7685,(R u65 Z68 65)⟩,⟨(R (R u22 (R Z1100 u6 6) 22) u24 24),(R Z4993 u102 102),(R (R u22 (R Z1100 u6 6) 22) u24 24),(R (R u22 (R Z1100 u6 6) 22) u24 24)⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z5775 u36 36),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u113 Z2956 113),(R Z6720 u6 6),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4184 u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,(R (R Z5129 u78 78) u102 102),Z1369,Z1369⟩,⟨(R u42 Z2355 42),Z6024,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3194,(R Z6934 u6 6),Z3194,Z3194⟩⟩,⟨⟨(R u44 Z581 44),Z4680,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u22 Z1514 22),(R Z5470 u36 36),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2569 113),Z6155,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3293 127),Z7052,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4859 u36 36) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1868 u108 108),(R Z5605 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u22 Z2771 22),Z6480,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3619,Z7244,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4010 u36 36),Z7742,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5018 u36 36),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u42 Z2155 42),(R Z5803 u102 102),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6751,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4410 u90 90),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1397,(R (R Z5149 u36 36) u78 78),Z1397,Z1397⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),(R Z6056 u6 6),(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨Z3216,(R Z6972 u6 6),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z619 15),(R Z4737 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5515 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),Z6196,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3357,Z7116,Z3357,Z3357⟩⟩,⟨⟨(R Z888 u20 20),Z4899,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1929,(R Z5658 u96 96),Z1929,Z1929⟩,⟨(R u63 Z2826 63),Z6534,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3672,Z7321,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,Z7578,(R u65 Z19 65)⟩,⟨(R u84 Z1006 84),(R Z4957 u102 102),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2061 104),(R (R Z5722 u96 96) u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2886,Z6596,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z212 1),Z4092,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1290,Z5050,Z1290,Z1290⟩,⟨(R u44 (R u42 Z2254 42) 44),Z5868,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R u44 Z3091 44),(R Z6893 u6 6),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z459,(R Z4536 u96 96),Z459,Z459⟩,⟨Z1479,(R Z5183 u78 78),Z1479,Z1479⟩,⟨(R u49 Z2514 49),(R Z6094 u6 6),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),(R Z6999 u6 6),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4799 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1761 u102 102),(R (R Z5546 u36 36) u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2687,Z6270,Z2687,Z2687⟩,⟨Z3495,Z7162,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,Z7650,(R u1 Z37 1)⟩,⟨Z1069,(R Z4977 u90 90),Z1069,Z1069⟩,⟨(R u42 Z2089 42),(R Z5749 u96 96),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z2912,Z6698,Z2912,Z2912⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R Z4153 u78 78) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1306,(R (R (R Z5105 u36 36) u78 78) u90 90),Z1306,Z1306⟩,⟨Z2342,Z5990,Z2342,Z2342⟩,⟨(R u63 Z3137 63),(R Z6914 u6 6),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4600 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u22 Z1502 22),(R Z5443 u96 96),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2541,Z6124,Z2541,Z2541⟩,⟨(R u63 Z3265 63),(R Z7035 u6 6),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4827 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1814,(R Z5577 u90 90),Z1814,Z1814⟩,⟨(R u113 Z2738 113),Z6402,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3566,Z7224,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z87,Z3878,Z7693,Z87⟩,⟨(R Z1153 u24 24),(R (R Z5003 u96 96) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2143 42),(R Z5780 u36 36),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u42 Z2977 42),(R Z6725 u6 6),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z349,(R Z4326 u96 96),Z349,Z349⟩,⟨Z1377,(R Z5136 u78 78),Z1377,Z1377⟩,⟨(R u42 Z2359 42),(R Z6032 u6 6),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3199,(R Z6938 u6 6),Z3199,Z3199⟩⟩,⟨⟨Z594,Z4694,Z594,Z594⟩,⟨(R u22 Z1518 22),(R Z5477 u102 102),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2573 113),Z6160,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R Z3316 u96 96),Z7080,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4864 u36 36),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1875,(R Z5615 u36 36),Z1875,Z1875⟩,⟨Z2790,Z6490,Z2790,Z2790⟩,⟨Z3635,Z7251,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z4028,Z7758,Z141⟩,⟨Z1238,(R Z5024 u102 102),Z1238,Z1238⟩,⟨Z2215,(R Z5809 u102 102),Z2215,Z2215⟩,⟨(R u63 Z3031 63),Z6817,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4462,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1404,(R (R Z5154 u36 36) u78 78),Z1404,Z1404⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),(R Z6063 u6 6),(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨Z3220,(R Z6978 u6 6),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z630 15),Z4745,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1628 u24 24),(R (R Z5521 u90 90) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),Z6210,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,Z7125,Z3395,Z3395⟩⟩,⟨⟨(R Z939 u20 20),(R Z4908 u78 78),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R (R Z1946 u6 6) u40 40),(R Z5662 u96 96),(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,⟨(R u127 Z2841 127),Z6554,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3684,Z7359,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,Z7596,(R u65 Z23 65)⟩,⟨(R u84 Z1011 84),Z4964,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u104 Z2065 104),(R Z5728 u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u88 Z2892 88),Z6616,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z226 65),Z4106,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1294,Z5054,Z1294,Z1294⟩,⟨(R u44 (R Z2267 u36 36) 44),Z5872,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3108,(R Z6899 u6 6),Z3108,Z3108⟩⟩,⟨⟨(R u42 Z478 42),(R Z4544 u96 96),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1483,(R Z5188 u78 78),Z1483,Z1483⟩,⟨(R u113 Z2527 113),(R Z6099 u6 6),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),(R Z7007 u6 6),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4809,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1786 u36 36),(R (R Z5550 u36 36) u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u84 Z2691 84),Z6286,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3505,Z7171,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,Z7663,(R u1 Z44 1)⟩,⟨(R Z1074 u86 86),(R Z4981 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2122,(R (R Z5753 u36 36) u102 102),Z2122,Z2122⟩,⟨Z2935,Z6708,Z2935,Z2935⟩⟩,⟨⟨(R u15 Z305 15),(R Z4160 u78 78),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1314,(R (R Z5112 u78 78) u90 90),Z1314,Z1314⟩,⟨Z2347,Z5998,Z2347,Z2347⟩,⟨(R u127 Z3153 127),(R Z6919 u6 6),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4630,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1506,(R Z5460 u96 96),Z1506,Z1506⟩,⟨(R u49 Z2545 49),Z6132,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3269 63),Z7040,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4845,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1847,(R Z5583 u90 90),Z1847,Z1847⟩,⟨(R u113 Z2745 113),Z6438,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,Z7228,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,Z7703,(R u1 Z92 1)⟩,⟨(R u88 Z1159 88),(R Z5008 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 (R u42 Z2147 42) 44),(R Z5786 u36 36),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨Z2987,(R Z6730 u6 6),Z2987,Z2987⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z4340,(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1387,(R (R Z5140 u78 78) u96 96),Z1387,Z1387⟩,⟨Z2363,(R Z6039 u6 6),Z2363,Z2363⟩,⟨Z3208,(R Z6945 u6 6),Z3208,Z3208⟩⟩,⟨⟨Z605,Z4704,Z605,Z605⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5495,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2577 113),Z6168,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3320,Z7098,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4870 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,Z5630,Z1897,Z1897⟩,⟨(R (R Z2803 u86 86) u102 102),Z6510,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3644,Z7264,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4038,Z7767,(R (R Z166 u20 20) u36 36)⟩,⟨Z1256,(R Z5028 u102 102),Z1256,Z1256⟩,⟨Z2235,(R Z5813 u102 102),Z2235,Z2235⟩,⟨(R u127 Z3050 127),Z6835,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4498,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1413,(R (R Z5159 u78 78) u102 102),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6070 u6 6),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3224,(R Z6982 u6 6),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z658 79),Z4750,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5532 u36 36) u90 90) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,Z6222,Z2647,Z2647⟩,⟨Z3434,Z7131,Z3434,Z3434⟩⟩,⟨⟨(R u84 Z949 84),(R Z4913 u78 78),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1999 u40 40),(R (R (R Z5708 u36 36) u96 96) u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2850 127),Z6562,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3725,Z7412,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,Z7633,(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4968 u90 90) u96 96),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2075 104),(R Z5740 u96 96),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u88 Z2898 88),Z6628,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z237 65),Z4116,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1298,(R (R Z5091 u78 78) u96 96),Z1298,Z1298⟩,⟨Z2318,(R Z5956 u6 6),Z2318,Z2318⟩,⟨(R Z3120 u108 108),(R Z6904 u6 6),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4552 u96 96),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1493,(R Z5419 u90 90),Z1493,Z1493⟩,⟨(R u113 Z2531 113),Z6104,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),(R Z7014 u6 6),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4816 u36 36) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1791,(R (R Z5555 u90 90) u102 102),Z1791,Z1791⟩,⟨Z2700,Z6302,Z2700,Z2700⟩,⟨Z3531,Z7187,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,Z7677,(R u65 Z64 65)⟩,⟨(R u22 Z1085 22),Z4987,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2134 u106 106),(R (R Z5758 u36 36) u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),(R Z6714 u6 6),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4174 u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1362,(R (R Z5118 u78 78) u102 102),Z1362,Z1362⟩,⟨Z2351,Z6018,Z2351,Z2351⟩,⟨(R u127 Z3164 127),(R Z6924 u6 6),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z565,Z4644,Z565,Z565⟩,⟨Z1510,(R Z5465 u36 36),Z1510,Z1510⟩,⟨(R u49 Z2549 49),Z6140,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3273 63),Z7044,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4854 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z1856 104),(R (R Z5598 u36 36) u96 96),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2764,Z6454,Z2764,Z2764⟩,⟨Z3615,Z7237,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3994 u90 90),Z7730,(R u65 Z117 65)⟩,⟨Z1171,(R (R Z5012 u36 36) u102 102),Z1171,Z1171⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z5792 u102 102),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R Z3013 u90 90),Z6738,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4378 u90 90) u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1392,(R (R Z5145 u78 78) u96 96),Z1392,Z1392⟩,⟨(R u42 Z2367 42),(R Z6050 u6 6),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3212,(R Z6967 u6 6),Z3212,Z3212⟩⟩,⟨⟨(R Z615 u108 108),Z4720,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5509 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z6182,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,Z7107,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4879,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),Z5650,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2808 63),Z6526,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3661,Z7290,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4049 u78 78),Z7806,(R u84 Z177 84)⟩,⟨Z1273,Z5034,Z1273,Z1273⟩,⟨(R Z2240 u108 108),Z5833,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6884 u6 6),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4517 u96 96) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1440 84),(R (R Z5163 u78 78) u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6079 u6 6),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3228,(R Z6988 u6 6),Z3228,Z3228⟩⟩,⟨⟨Z690,(R (R Z4758 u36 36) u78 78),Z690,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5537 u90 90) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6230,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3456,Z7136,Z3456,Z3456⟩⟩,⟨⟨Z969,(R Z4918 u78 78),Z969,Z969⟩,⟨(R u104 Z2006 104),(R (R Z5713 u36 36) u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2860,Z6570,Z2860,Z2860⟩,⟨Z3735,Z7434,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,Z7575,(R u1 Z7 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4954,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2015,(R (R Z5719 u96 96) u102 102),Z2015,Z2015⟩,⟨(R (R Z2883 u24 24) u40 40),Z6590,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4084 u36 36),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1286 u90 90),Z5047,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2248 44),Z5860,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3085 44),(R Z6890 u6 6),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4524 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,(R Z5178 u78 78),Z1470,Z1470⟩,⟨(R u104 Z2495 104),(R Z6090 u6 6),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3238 63),(R Z6995 u6 6),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4765 u78 78),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R Z1735 u36 36),(R (R (R Z5542 u36 36) u90 90) u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u84 Z2682 84),Z6256,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3467,Z7150,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,Z7644,(R u65 Z32 65)⟩,⟨Z1049,(R Z4974 u90 90),Z1049,Z1049⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5746 u96 96),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u88 Z2903 88),Z6672,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4146 u78 78) u96 96),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1303,(R (R Z5102 u78 78) u90 90),Z1303,Z1303⟩,⟨Z2329,Z5970,Z2329,Z2329⟩,⟨(R u63 Z3125 63),(R Z6909 u6 6),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4578 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,Z5431,Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z6112,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3261 127),(R Z7032 u6 6),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4822 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,(R Z5562 u90 90),Z1808,Z1808⟩,⟨(R u113 Z2731 113),Z6338,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3559,Z7216,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,Z7686,(R u65 Z69 65)⟩,⟨Z1129,Z4998,Z1129,Z1129⟩,⟨(R u44 (R u42 Z2140 42) 44),(R Z5776 u36 36),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u113 Z2958 113),(R Z6721 u6 6),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4186 u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1370,(R Z5130 u78 78),Z1370,Z1370⟩,⟨Z2356,Z6026,Z2356,Z2356⟩,⟨Z3195,(R Z6935 u6 6),Z3195,Z3195⟩⟩,⟨⟨(R u44 Z585 44),Z4684,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u22 Z1515 22),(R Z5471 u36 36),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2570 113),Z6156,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3295 127),Z7055,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z789 79),(R Z4860 u36 36),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1871,(R Z5606 u96 96),Z1871,Z1871⟩,⟨(R u22 Z2773 22),Z6482,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3620,Z7245,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4014 u102 102),Z7755,(R u65 Z129 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5019 u36 36),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u42 Z2156 42),(R Z5804 u102 102),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3018,Z6753,Z3018,Z3018⟩⟩,⟨⟨(R u104 Z394 104),(R Z4418 u90 90),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1398,(R (R Z5151 u36 36) u78 78),Z1398,Z1398⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6058 u6 6),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3217,(R Z6973 u6 6),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z620 15),Z4738,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5517 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),Z6198,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3359,Z7117,Z3359,Z3359⟩⟩,⟨⟨(R u84 Z906 84),Z4900,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1930,(R Z5659 u96 96),Z1930,Z1930⟩,⟨(R u127 Z2834 127),Z6536,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3675,Z7332,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,Z7584,(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4958,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u104 Z2062 104),(R (R Z5723 u96 96) u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 Z2888 104),Z6598,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u1 Z213 1),Z4098,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1291,Z5051,Z1291,Z1291⟩,⟨(R u44 (R u42 Z2255 42) 44),Z5869,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3093,(R Z6895 u6 6),Z3093,Z3093⟩⟩,⟨⟨Z471,(R Z4538 u96 96),Z471,Z471⟩,⟨Z1480,(R Z5184 u78 78),Z1480,Z1480⟩,⟨(R u49 Z2524 49),(R Z6095 u6 6),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),(R Z7000 u6 6),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4802 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1762 u106 106),(R (R Z5547 u36 36) u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u84 Z2688 84),Z6272,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3496,Z7167,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,Z7651,(R u1 Z38 1)⟩,⟨(R Z1070 u86 86),(R Z4978 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u42 Z2090 42),(R Z5750 u96 96),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u49 Z2920 49),Z6700,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R (R Z4154 u78 78) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1307,(R (R (R Z5106 u78 78) u90 90) u102 102),Z1307,Z1307⟩,⟨Z2343,Z5992,Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R Z6915 u6 6),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4610 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1503,(R (R Z5454 u36 36) u96 96),Z1503,Z1503⟩,⟨(R u49 Z2542 49),Z6126,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),(R Z7036 u6 6),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4834,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1815,(R Z5579 u90 90),Z1815,Z1815⟩,⟨(R u113 Z2739 113),Z6406,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3572,Z7225,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7695,Z88⟩,⟨(R Z1154 u24 24),(R Z5004 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2144 42),(R Z5783 u36 36),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2978,(R Z6727 u6 6),Z2978,Z2978⟩⟩,⟨⟨Z353,(R Z4328 u96 96),Z353,Z353⟩,⟨Z1381,(R Z5137 u78 78),Z1381,Z1381⟩,⟨(R u42 Z2360 42),(R Z6034 u6 6),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3200,(R Z6942 u6 6),Z3200,Z3200⟩⟩,⟨⟨Z599,Z4696,Z599,Z599⟩,⟨Z1519,Z5484,Z1519,Z1519⟩,⟨(R u113 Z2574 113),Z6163,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3317,Z7095,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4865 u36 36),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1879,(R Z5616 u36 36),Z1879,Z1879⟩,⟨(R Z2800 u102 102),Z6492,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3639,Z7254,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z152,Z4030,Z7763,Z152⟩,⟨Z1239,(R Z5025 u102 102),Z1239,Z1239⟩,⟨Z2229,(R Z5810 u102 102),Z2229,Z2229⟩,⟨(R u63 Z3037 63),Z6818,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,Z4466,Z406,Z406⟩,⟨Z1406,(R (R Z5155 u36 36) u78 78),Z1406,Z1406⟩,⟨Z2401,(R Z6064 u6 6),Z2401,Z2401⟩,⟨Z3221,(R Z6979 u6 6),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z634 15),Z4747,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,(R (R Z5522 u36 36) u90 90),Z1629,Z1629⟩,⟨(R u113 Z2635 113),Z6212,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,Z7126,Z3397,Z3397⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4910 u78 78) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1948 u6 6) u40 40),(R (R Z5663 u36 36) u102 102),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨(R u127 Z2846 127),Z6556,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3686,Z7361,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,Z7604,(R u65 Z24 65)⟩,⟨(R u84 Z1012 84),Z4965,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u104 Z2066 104),(R Z5730 u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6618,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z227 65),Z4108,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1295,Z5055,Z1295,Z1295⟩,⟨Z2295,Z5938,Z2295,Z2295⟩,⟨Z3110,(R Z6900 u6 6),Z3110,Z3110⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4546 u96 96),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1490,(R Z5189 u78 78),Z1490,Z1490⟩,⟨(R u113 Z2528 113),(R Z6100 u6 6),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),(R Z7010 u6 6),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4813 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1787 u36 36),(R (R Z5551 u90 90) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u84 Z2692 84),Z6290,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3517,Z7172,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7665,(R u1 Z45 1)⟩,⟨Z1075,(R Z4982 u102 102),Z1075,Z1075⟩,⟨(R Z2130 u106 106),(R (R Z5755 u36 36) u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2940 113),Z6710,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4168 u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,(R (R Z5113 u78 78) u90 90),Z1341,Z1341⟩,⟨Z2348,Z6000,Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R Z6920 u6 6),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4634,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1507,(R Z5462 u96 96),Z1507,Z1507⟩,⟨(R u49 Z2546 49),Z6135,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),Z7041,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4849 u36 36) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1848,(R Z5584 u90 90),Z1848,Z1848⟩,⟨Z2750,Z6440,Z2750,Z2750⟩,⟨Z3595,Z7230,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,Z7722,(R u1 Z104 1)⟩,⟨(R u88 Z1161 88),(R Z5009 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 (R u42 Z2148 42) 44),(R Z5787 u36 36),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨Z2992,Z6731,Z2992,Z2992⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z4352,(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1388,(R (R Z5142 u78 78) u96 96),Z1388,Z1388⟩,⟨Z2364,(R Z6040 u6 6),Z2364,Z2364⟩,⟨Z3209,(R Z6959 u6 6),Z3209,Z3209⟩⟩,⟨⟨Z612,Z4706,Z612,Z612⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z5497,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2593,Z6170,Z2593,Z2593⟩,⟨Z3324,Z7104,Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4872 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1911,Z5641,Z1911,Z1911⟩,⟨(R (R Z2804 u86 86) u102 102),Z6518,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3645,Z7282,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4040,Z7768,(R (R Z167 u20 20) u36 36)⟩,⟨Z1257,Z5030,Z1257,Z1257⟩,⟨(R Z2236 u108 108),(R Z5814 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3051 127),Z6837,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z429,Z4510,Z429,Z429⟩,⟨(R u84 Z1428 84),(R (R Z5160 u78 78) u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6071 u6 6),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3225,(R Z6983 u6 6),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z659 79),(R Z4753 u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5533 u90 90) u96 96) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2668 u36 36),Z6224,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3451,Z7133,Z3451,Z3451⟩⟩,⟨⟨(R u84 Z950 84),(R Z4915 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2001 u40 40),(R (R Z5709 u36 36) u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2852 127),Z6564,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3729,Z7423,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,Z7639,(R u65 Z28 65)⟩,⟨(R u84 Z1020 84),(R (R Z4969 u36 36) u90 90),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5741 u96 96),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u104 Z2899 104),Z6660,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z238 65),Z4118,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1299,(R (R Z5092 u36 36) u78 78),Z1299,Z1299⟩,⟨Z2319,Z5959,Z2319,Z2319⟩,⟨(R Z3121 u108 108),(R Z6905 u6 6),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R (R Z4553 u36 36) u102 102),(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨Z1494,(R (R Z5420 u90 90) u96 96),Z1494,Z1494⟩,⟨(R u113 Z2532 113),Z6106,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),(R Z7015 u6 6),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4817 u90 90) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1796,(R (R Z5556 u90 90) u102 102),Z1796,Z1796⟩,⟨(R u49 Z2706 49),Z6306,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,Z7190,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,Z7682,(R u65 Z65 65)⟩,⟨(R u22 Z1094 22),Z4988,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2135,(R (R Z5759 u36 36) u102 102),Z2135,Z2135⟩,⟨(R u113 Z2952 113),(R Z6716 u6 6),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4176 u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,(R Z5125 u78 78),Z1364,Z1364⟩,⟨Z2352,Z6019,Z2352,Z2352⟩,⟨(R u127 Z3165 127),(R Z6929 u6 6),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z567,Z4646,Z567,Z567⟩,⟨(R u22 Z1511 22),(R Z5467 u36 36),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2550 49),Z6147,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3274 63),Z7047,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4855 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z1857 104),(R (R Z5599 u96 96) u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2767,Z6470,Z2767,Z2767⟩,⟨Z3616,Z7238,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4002,Z7731,(R u65 Z118 65)⟩,⟨Z1181,(R Z5013 u36 36),Z1181,Z1181⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z5794 u102 102),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6742,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4405 u90 90),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1393,(R (R Z5146 u78 78) u96 96),Z1393,Z1393⟩,⟨Z2368,(R Z6052 u6 6),Z2368,Z2368⟩,⟨Z3213,(R Z6968 u6 6),Z3213,Z3213⟩⟩,⟨⟨(R Z616 u108 108),Z4726,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5510 u90 90) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2609 49),Z6186,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3351,Z7108,Z3351,Z3351⟩⟩,⟨⟨Z864,Z4890,Z864,Z864⟩,⟨(R Z1920 u102 102),Z5652,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2811 63),Z6528,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3665,Z7291,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4052 u78 78),Z7839,(R u84 Z181 84)⟩,⟨Z1274,Z5042,Z1274,Z1274⟩,⟨Z2241,Z5835,Z2241,Z2241⟩,⟨(R u127 Z3062 127),(R Z6885 u6 6),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4518 u96 96) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5164 u78 78) u102 102),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6080 u6 6),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3229,(R Z6989 u6 6),Z3229,Z3229⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4759 u78 78) u102 102),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5538 u90 90) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6242,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3458,Z7139,Z3458,Z3458⟩⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R Z4919 u78 78),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u104 Z2007 104),(R (R Z5714 u36 36) u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2870,Z6572,Z2870,Z2870⟩,⟨Z3739,Z7443,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3761,Z7576,(R u1 Z9 1)⟩,⟨(R u84 Z1004 84),(R Z4955 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2019,(R (R Z5720 u96 96) u102 102),Z2019,Z2019⟩,⟨(R (R Z2884 u24 24) u40 40),Z6592,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z189,(R Z4086 u102 102),Z189,Z189⟩,⟨Z1287,Z5048,Z1287,Z1287⟩,⟨(R u44 Z2249 44),Z5864,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3086,(R Z6891 u6 6),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),(R Z4532 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,(R Z5179 u78 78),Z1471,Z1471⟩,⟨(R Z2503 u108 108),(R Z6091 u6 6),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3241 63),(R Z6997 u6 6),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4766 u78 78),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5543 u36 36) u90 90),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u84 Z2683 84),Z6258,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3488,Z7159,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,Z7646,(R u65 Z34 65)⟩,⟨Z1063,(R Z4975 u90 90),Z1063,Z1063⟩,⟨Z2083,(R Z5747 u96 96),Z2083,Z2083⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6692,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4148 u78 78) u96 96),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1304,(R (R Z5103 u78 78) u90 90),Z1304,Z1304⟩,⟨Z2330,Z5982,Z2330,Z2330⟩,⟨(R u63 Z3127 63),(R Z6911 u6 6),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4584 u36 36),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1500,(R Z5432 u96 96),Z1500,Z1500⟩,⟨(R u113 Z2538 113),Z6120,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3263 127),(R Z7033 u6 6),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4824 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1812,(R Z5564 u90 90),Z1812,Z1812⟩,⟨(R u113 Z2732 113),Z6339,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3561,Z7217,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,Z7687,(R u65 Z70 65)⟩,⟨Z1141,Z4999,Z1141,Z1141⟩,⟨(R u42 Z2141 42),(R Z5777 u36 36),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2965,(R Z6722 u6 6),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),(R Z4188 u78 78),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1371,(R Z5134 u78 78),Z1371,Z1371⟩,⟨Z2357,(R Z6030 u6 6),Z2357,Z2357⟩,⟨Z3196,(R Z6936 u6 6),Z3196,Z3196⟩⟩,⟨⟨Z586,Z4688,Z586,Z586⟩,⟨Z1516,(R Z5472 u36 36),Z1516,Z1516⟩,⟨(R u113 Z2571 113),Z6158,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3296 127),Z7057,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4862 u36 36),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1873,(R Z5607 u96 96),Z1873,Z1873⟩,⟨Z2774,Z6484,Z2774,Z2774⟩,⟨Z3632,Z7246,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4018,Z7756,(R u65 Z130 65)⟩,⟨Z1235,(R Z5021 u102 102),Z1235,Z1235⟩,⟨Z2189,(R Z5805 u102 102),Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6758,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4426 u96 96),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1400,(R (R Z5152 u36 36) u78 78),Z1400,Z1400⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6059 u6 6),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3218,(R Z6974 u6 6),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z621 15),(R Z4740 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5518 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z6200,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,Z7118,Z3392,Z3392⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4906 u78 78),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1932,(R Z5660 u96 96),Z1932,Z1932⟩,⟨(R u127 Z2837 127),Z6540,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3680,Z7349,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,Z7585,(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4960,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 Z2063 104),(R (R Z5724 u96 96) u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u88 Z2889 88),Z6600,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z221 65),Z4100,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1292,Z5052,Z1292,Z1292⟩,⟨(R u44 (R u42 Z2258 42) 44),Z5870,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3099,(R Z6897 u6 6),Z3099,Z3099⟩⟩,⟨⟨(R u42 Z472 42),(R Z4540 u96 96),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1481,(R Z5185 u78 78),Z1481,Z1481⟩,⟨(R u113 Z2525 113),(R Z6096 u6 6),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),(R Z7001 u6 6),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4803 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5548 u36 36) u90 90),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u84 Z2689 84),Z6280,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3498,Z7168,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,Z7658,(R u1 Z39 1)⟩,⟨(R Z1071 u86 86),Z4979,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u42 Z2093 42),(R Z5751 u96 96),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u49 Z2921 49),Z6702,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z300,(R (R Z4155 u78 78) u102 102),Z300,Z300⟩,⟨Z1308,(R (R Z5107 u78 78) u90 90),Z1308,Z1308⟩,⟨Z2344,Z5994,Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z6916 u6 6),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4616 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,(R (R Z5455 u96 96) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2543 49),Z6128,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),Z7037,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4836,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,(R Z5581 u90 90),Z1817,Z1817⟩,⟨(R u113 Z2743 113),Z6410,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3575,Z7226,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,Z7696,(R u1 Z90 1)⟩,⟨(R u88 Z1156 88),(R Z5006 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u42 Z2145 42),(R Z5784 u36 36),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u42 Z2981 42),(R Z6728 u6 6),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4330 u36 36),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1382,(R (R (R Z5138 u36 36) u78 78) u96 96),Z1382,Z1382⟩,⟨(R u42 Z2361 42),(R Z6035 u6 6),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3201,(R Z6943 u6 6),Z3201,Z3201⟩⟩,⟨⟨Z602,Z4698,Z602,Z602⟩,⟨(R u22 Z1520 22),Z5486,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2575 113),Z6164,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,Z7096,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4866 u36 36),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1892,(R Z5621 u102 102),Z1892,Z1892⟩,⟨(R Z2801 u86 86),Z6494,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3641,Z7255,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4032,Z7765,(R (R Z164 u20 20) u36 36)⟩,⟨Z1241,(R Z5026 u102 102),Z1241,Z1241⟩,⟨Z2230,(R Z5811 u102 102),Z2230,Z2230⟩,⟨(R u127 Z3045 127),Z6827,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4470 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,(R (R Z5156 u36 36) u78 78),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6067 u6 6),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3222,(R Z6980 u6 6),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z656 79),Z4748,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1630 u24 24),(R Z5529 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),Z6218,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,Z7127,Z3399,Z3399⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4911 u36 36) u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1950 u6 6) u40 40),Z5703,(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,⟨(R u127 Z2847 127),Z6558,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3688,Z7366,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,Z7629,(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4966 u90 90),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2073 104),(R Z5731 u96 96),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2896,Z6622,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z232 65),Z4112,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1296,Z5056,Z1296,Z1296⟩,⟨Z2300,(R Z5954 u6 6),Z2300,Z2300⟩,⟨(R Z3118 u108 108),(R Z6901 u6 6),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4548 u96 96),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1491,(R Z5190 u78 78),Z1491,Z1491⟩,⟨(R u113 Z2529 113),Z6102,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),(R Z7012 u6 6),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4814 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1788 u36 36),(R (R Z5553 u90 90) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u84 Z2693 84),Z6292,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3525,Z7176,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,Z7674,(R u65 Z62 65)⟩,⟨(R u22 Z1081 22),Z4983,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2131 u106 106),(R (R Z5756 u36 36) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2943 113),Z6712,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4170 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,(R (R Z5114 u78 78) u90 90),Z1343,Z1343⟩,⟨(R u42 Z2349 42),Z6008,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3162 127),(R Z6921 u6 6),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4638,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1508 22),(R Z5463 u96 96),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2547 49),Z6136,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),Z7042,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4850 u96 96) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1850 104),(R Z5585 u90 90),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2753,Z6442,Z2753,Z2753⟩,⟨Z3613,Z7235,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3976,Z7727,(R u65 Z115 65)⟩,⟨(R u88 Z1162 88),(R Z5010 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z5788 u36 36),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨Z3002,Z6735,Z3002,Z3002⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4354,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1389,(R (R Z5143 u78 78) u96 96),Z1389,Z1389⟩,⟨(R u42 Z2365 42),(R Z6042 u6 6),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3210,(R Z6960 u6 6),Z3210,Z3210⟩⟩,⟨⟨(R Z613 u108 108),Z4708,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z5504,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2594,Z6172,Z2594,Z2594⟩,⟨Z3325,Z7105,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4874 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1913,Z5646,Z1913,Z1913⟩,⟨(R (R Z2805 u86 86) u102 102),Z6520,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3649,Z7287,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z172,Z4046,Z7774,Z172⟩,⟨Z1259,Z5032,Z1259,Z1259⟩,⟨(R Z2237 u108 108),(R Z5815 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3056 127),Z6842,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4514 u36 36) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1429 84),(R (R Z5161 u78 78) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6072 u6 6),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3226,(R Z6984 u6 6),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4754 u78 78) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5534 u90 90) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2669 u20 20),Z6226,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3452,Z7134,Z3452,Z3452⟩⟩,⟨⟨(R u84 Z951 84),(R Z4916 u78 78),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2002 u40 40),(R (R Z5711 u36 36) u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2855,Z6566,Z2855,Z2855⟩,⟨Z3732,Z7424,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3813,Z7640,(R u65 Z29 65)⟩,⟨Z1023,(R (R Z4970 u90 90) u102 102),Z1023,Z1023⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5742 u96 96),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u88 Z2900 88),Z6662,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4134 u78 78) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1300,(R Z5094 u78 78),Z1300,Z1300⟩,⟨Z2326,Z5962,Z2326,Z2326⟩,⟨(R Z3122 u108 108),(R Z6906 u6 6),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),(R (R Z4554 u36 36) u102 102),(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,⟨Z1495,(R (R Z5421 u36 36) u90 90),Z1495,Z1495⟩,⟨(R u113 Z2534 113),Z6108,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),(R Z7025 u6 6),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4818 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1798,(R (R Z5557 u90 90) u102 102),Z1798,Z1798⟩,⟨(R u49 Z2707 49),Z6310,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3538,Z7191,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7683,(R u65 Z66 65)⟩,⟨(R (R u22 (R Z1097 u6 6) 22) u24 24),Z4989,(R (R u22 (R Z1097 u6 6) 22) u24 24),(R (R u22 (R Z1097 u6 6) 22) u24 24)⟩,⟨(R u44 (R u42 Z2137 42) 44),(R (R Z5760 u36 36) u102 102),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u113 Z2953 113),(R Z6718 u6 6),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4177 u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R (R Z5127 u78 78) u96 96),Z1366,Z1366⟩,⟨(R u42 Z2353 42),Z6020,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3166 127),(R Z6930 u6 6),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z579,Z4648,Z579,Z579⟩,⟨Z1512,(R Z5468 u36 36),Z1512,Z1512⟩,⟨(R u49 Z2551 49),Z6148,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3291 127),Z7050,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4857 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1860,(R Z5600 u96 96),Z1860,Z1860⟩,⟨(R u22 Z2768 22),Z6472,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3617,Z7239,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4006 u96 96),Z7732,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5015 u36 36),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u42 Z2153 42),(R Z5795 u102 102),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6746,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4406 u90 90),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1394,(R (R Z5147 u78 78) u96 96),Z1394,Z1394⟩,⟨Z2377,(R Z6054 u6 6),Z2377,Z2377⟩,⟨Z3214,(R Z6970 u6 6),Z3214,Z3214⟩⟩,⟨⟨(R Z617 u108 108),Z4730,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5511 u36 36) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z6190,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,Z7112,Z3352,Z3352⟩⟩,⟨⟨(R u22 Z881 22),Z4892,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R Z1922 u102 102),(R (R Z5653 u36 36) u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),Z6530,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3668,Z7292,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4072,Z7849,(R u84 Z183 84)⟩,⟨(R Z1282 u90 90),Z5043,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 (R u42 Z2243 42) 44),Z5853,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3063 127),(R Z6886 u6 6),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4519 u96 96) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,(R Z5166 u78 78),Z1447,Z1447⟩,⟨Z2454,(R Z6086 u6 6),Z2454,Z2454⟩,⟨(R u63 Z3232 63),(R Z6990 u6 6),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4760 u78 78),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5539 u90 90) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6246,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3460,Z7144,Z3460,Z3460⟩⟩,⟨⟨(R u84 Z1000 84),(R Z4920 u78 78),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u104 Z2009 104),(R (R Z5715 u36 36) u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2880 u40 40),Z6578,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3756,Z7451,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32174 ok32174)
