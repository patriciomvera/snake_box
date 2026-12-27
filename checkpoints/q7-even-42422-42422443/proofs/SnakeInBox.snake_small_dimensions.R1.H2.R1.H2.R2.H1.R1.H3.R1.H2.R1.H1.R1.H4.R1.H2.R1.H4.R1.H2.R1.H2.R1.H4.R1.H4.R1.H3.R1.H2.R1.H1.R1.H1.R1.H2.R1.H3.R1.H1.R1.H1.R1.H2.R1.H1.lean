import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s34860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 882786898610257940) (lf 57349)) (node (lf 6509830161) (lf 756683904919994384) (lf 6509830161) (lf 6509830161)) (node (lf 516155) (lf 954855486422417448) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 120959097602084) (lf 7047258149) (lf 7047258149))) (node (node (lf 11342520455) (lf 3162451) (lf 909830483788398628) (lf 11342520455)) (node (lf 3288686629) (lf 116557896908816) (lf 3288686629) (lf 3288686629)) (node (lf 12175256455500754599946) (lf 12885426228) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943791) (lf 945863686705791044) (lf 16040943791) (lf 16040943791))) (node (node (lf 7674566190327676371080) (lf 3506559) (lf 6979715114) (lf 7674566190327676371080)) (node (lf 8929061901273685835922) (lf 12214255640) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241820755) (lf 9150539929242110165056) (lf 6241820755) (lf 6241820755)) (node (lf 8121032761) (lf 801715503818473480) (lf 8121032761) (lf 8121032761))) (node (node (lf 14698111123) (lf 1134999476013858856) (lf 936859778536783920) (lf 14698111123)) (node (lf 66524279119897) (lf 864776896805077020) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003542139091) (lf 1062924286098661384) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023647) (lf 7231952416195958210572) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335435) (lf 3391797) (lf 909818389160312868) (lf 1335435)) (node (lf 1368103) (lf 6420169578360718196752) (lf 1368103) (lf 1368103)) (node (lf 869299194305118368) (lf 864786790262145070) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911047) (lf 12818186282) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3277149) (lf 1062960569982205988) (lf 1155085)) (node (lf 4093943821) (lf 981863890047156240) (lf 4093943821) (lf 4093943821)) (node (lf 114912858300615) (lf 116554675683380) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225898279994892218925104) (lf 1062960569982378058) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14161240211) (lf 981874338628845584) (lf 1062952873400696874) (lf 14161240211)) (node (lf 64325255864341) (lf 13825064984) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672045637) (lf 14227865684) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599003) (lf 8117504215927661133832) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230797) (lf 1116992774085738550) (lf 129750157590576) (lf 121506572230797)) (node (lf 33539064487979) (lf 9150566931048665137180) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 990868890211549196) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657838145) (lf 81366679322644) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 6979665956) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 6862972500923845558288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1459221259480481796) (lf 9150449847353957941294) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7181262891) (lf 105015977410608) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301985295) (lf 3309929) (lf 91266444771366) (lf 5301985295)) (node (lf 4362477615) (lf 85768349646872) (lf 4362477615) (lf 4362477615)) (node (lf 62128917192721) (lf 9150666024534118629430) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315699) (lf 5460866824533992112136) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848892909928580) (lf 117658683621400) (lf 97864319909936) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 981902372551442456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7986667591) (lf 138555109113976) (lf 7986667591) (lf 7986667591)) (node (lf 114852675792889672658288700) (lf 936825693676011532) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414155484147122316) (lf 105564055797824) (lf 8707746009480191049784) (lf 8117414155484147122316)) (node (lf 1548349) (lf 837761893560385576) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 891794096455729172) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 7748380189865518874644) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 846774590507466788) (lf 13355786375)) (node (lf 57728185999397) (lf 7822239221555506102288) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430036103) (lf 8855401021365870575662) (lf 14430036103) (lf 14430036103)) (node (lf 1135039063399416036) (lf 860290894866645042) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 44531361882121) (lf 3375481) (lf 846767996390572070) (lf 44531361882121)) (node (lf 62126769446953) (lf 927837185984806936) (lf 62126769446953) (lf 62126769446953)) (node (lf 102158438002440724053245970) (lf 1116994970223116346) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147447) (lf 846751500763168776) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677893641) (lf 1080953531236483100) (lf 990895278289027120) (lf 1677893641)) (node (lf 1515577) (lf 7822203199355556839452) (lf 1515577) (lf 1515577)) (node (lf 8120967253) (lf 1080981565830070358) (lf 8120967253) (lf 8120967253)) (node (lf 1056891) (lf 76972793610252) (lf 1056891) (lf 1056891))) (node (node (lf 1269911) (lf 116559172075604) (lf 936856481612562500) (lf 1269911)) (node (lf 68723839311901) (lf 864783493874843688) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 6375735332) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 1062930883168043028) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155655) (lf 3457325) (lf 936830094138802196) (lf 155655)) (node (lf 12953329809) (lf 837748699420622864) (lf 12953329809) (lf 12953329809)) (node (lf 1564859) (lf 963862685677174824) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 129749620351012) (lf 7852564549) (lf 7852564549))) (node (node (lf 11342585993) (lf 3293523) (lf 103361072824356) (lf 11342585993)) (node (lf 4093992997) (lf 136349106503696) (lf 4093992997) (lf 4093992997)) (node (lf 129207314800843) (lf 1116998268757737524) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 107759119622212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 936836693155217544) (lf 107212047581200) (lf 846774590507466794) (lf 936836693155217544)) (node (lf 64325255864371) (lf 1116992771199516696) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995625029) (lf 9150548936441364922432) (lf 51132995625029) (lf 51132995625029)) (node (lf 140754200477880) (lf 936823494652854280) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 8043618171440365453450) (lf 1335348) (lf 990906273405468720) (lf 8043618171440365453450)) (node (lf 66524279021593) (lf 117658213859356) (lf 66524279021593) (lf 66524279021593)) (node (lf 120410684874907) (lf 76972189581324) (lf 120410684874907) (lf 120410684874907)) (node (lf 1827007) (lf 7674692288364302270476) (lf 1827007) (lf 1827007)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 1062940778772611108) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 6420223621556246741008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153027620231119008) (lf 1080959575597154350) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15503777959) (lf 107764957872170) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720901) (lf 3440993) (lf 1062963868517138468) (lf 86321394720901)) (node (lf 11068532865974057385996) (lf 1134986279256850448) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 114912858267791) (lf 1080981565829988404) (lf 114912858267791) (lf 114912858267791)) (node (lf 140753663541484) (lf 114356189388880) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 29139004465171) (lf 1116999919636250640) (lf 107759924707370) (lf 29139004465171)) (node (lf 64324987297813) (lf 786456) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330785989) (lf 119861129461846) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846250203) (lf 74774576168968) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682645) (lf 927843788759089210) (lf 8117414167024857743410) (lf 121506840682645)) (node (lf 94902964506261946789871642) (lf 9298275991627431346204) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 105181121531399715726983196) (lf 105013292859412) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249018097) (lf 846758097832935444) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 101158828245028) (lf 13221601413)) (node (lf 22542605918217) (lf 7895990169053459496976) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295801989) (lf 11677728814) (lf 14295801989) (lf 14295801989)) (node (lf 16040943819) (lf 111057050353712) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892722831) (lf 3285391) (lf 846767993437683750) (lf 13892722831)) (node (lf 26941189333009) (lf 92362466721816) (lf 26941189333009) (lf 26941189333009)) (node (lf 12396716473473078771728) (lf 8043645209526441345082) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 64329148440629) (lf 6567671468958578475016) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 116558702747780) (lf 131954482479128) (lf 909828284765110320) (lf 116558702747780)) (node (lf 101717107859607) (lf 1080983764853276696) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 9298113889528636407886) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067180253) (lf 1062926485121433612) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270351) (lf 14227767331) (lf 936849885348102200) (lf 270351)) (node (lf 68723839311931) (lf 963862685005807656) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 945837291984273428) (lf 1827035) (lf 1827035)) (node (lf 3375377) (lf 846758097832984596) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355901063) (lf 3342667) (lf 990889780730806308) (lf 13355901063)) (node (lf 57727649128457) (lf 7822257235954015617040) (lf 57727649128457) (lf 57727649128457)) (node (lf 13356277897) (lf 9150666020136072118318) (lf 13356277897) (lf 13356277897)) (node (lf 138554573168868) (lf 105015709335608) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 82209907429028706310520840) (lf 3219847) (lf 909818391173873702) (lf 82209907429028706310520840)) (node (lf 1466419) (lf 95663954444312) (lf 1466419) (lf 1466419)) (node (lf 118211795902611) (lf 116561118134336) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130775) (lf 74773770305544) (lf 16712130775) (lf 16712130775))) (node (node (lf 84626873552489231146975240) (lf 92369915904040) (lf 891820483057057840) (lf 84626873552489231146975240)) (node (lf 66524279136309) (lf 10469408796) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248956272724) (lf 1117024657037197408) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1007727) (lf 828739301008605196) (lf 1007727) (lf 1007727))) (node (node (lf 1564823) (lf 1117010366271782998) (lf 1062957271447568452) (lf 1564823)) (node (lf 8389107741) (lf 113260972589096) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 105015977410596) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 7231925398996240449556) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 1062930883168501780) (lf 1204357)) (node (lf 319523) (lf 954842291477086224) (lf 319523) (lf 319523)) (node (lf 35738222010417) (lf 1080956277062631464) (lf 35738222010417) (lf 35738222010417)) (node (lf 15839568068) (lf 7785406500) (lf 15839568068) (lf 15839568068))) (node (node (lf 5033271307) (lf 3277145) (lf 990899676335603748) (lf 5033271307)) (node (lf 7315365931) (lf 9150512881256066826256) (lf 7315365931) (lf 7315365931)) (node (lf 981897982089117834) (lf 14362001460) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722695761) (lf 909835982755938374) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570453523) (lf 819744752043212816) (lf 1062950674377408554) (lf 5570453523)) (node (lf 29140480991253) (lf 12885426200) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 1135012667535917120) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 74774575710216) (lf 2056315) (lf 2056315))) (node (node (lf 85835946946058649289785356) (lf 10939531316) (lf 990907372917112880) (lf 85835946946058649289785356)) (node (lf 136902151184553) (lf 136349911810076) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956933029609626) (lf 801717705861644300) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067569) (lf 8707745985290935238668) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 101158828195876) (lf 2483101701)) (node (lf 127005338443943) (lf 7600815242275805528080) (lf 127005338443943) (lf 127005338443943)) (node (lf 680003) (lf 7822257252446690033710) (lf 680003) (lf 680003)) (node (lf 13282196226605860044900) (lf 115461539381290) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 85771571798154) (lf 3539297) (lf 120953259130916) (lf 85771571798154)) (node (lf 91277957943850287122169870) (lf 756690501989793816) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8191291231262545068174) (lf 864791190456238134) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753663525072) (lf 115455701016658) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 29139004465157) (lf 92369915805720) (lf 129750157590570) (lf 29139004465157)) (node (lf 1499191) (lf 954876376337989656) (lf 1499191) (lf 1499191)) (node (lf 120960574963908) (lf 138552827412566) (lf 120960574963908) (lf 120960574963908)) (node (lf 2072701) (lf 747674506507878412) (lf 2072701) (lf 2072701))) (node (node (lf 103914386137229) (lf 102265520914490) (lf 8707800049377184710706) (lf 103914386137229)) (node (lf 103916399648923) (lf 7600842277067709333544) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733455517) (lf 81370236141588) (lf 121510733455517) (lf 121510733455517)) (node (lf 3187075) (lf 945837291111481364) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 111055640854564) (lf 1543577607)) (node (lf 57727649128487) (lf 9297942718657935556624) (lf 57727649128487) (lf 57727649128487)) (node (lf 12027736550504854511682) (lf 8855364992568851546158) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8389501035) (lf 120959097602096) (lf 8389501035) (lf 8389501035))) (node (node (lf 13892706439) (lf 3506545) (lf 1062940778772693030) (lf 13892706439)) (node (lf 62125695688721) (lf 954855485616750616) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178595473) (lf 116560715481146) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727329300533) (lf 666607514862911496) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5838921751) (lf 89620667072540) (lf 101162049536048) (lf 5838921751)) (node (lf 135801968418983) (lf 1117024657037197336) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 9150666037728258162766) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224653501) (lf 747674510937079820) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 778267) (lf 1597536) (lf 7748515319844572790844) (lf 778267)) (node (lf 4094124061) (lf 1134999473396023336) (lf 4094124061) (lf 4094124061)) (node (lf 6510321697) (lf 1062930883168428052) (lf 6510321697) (lf 6510321697)) (node (lf 3522833) (lf 828743699055116308) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13745036271621) (lf 3490127) (lf 846777889042399268) (lf 13745036271621)) (node (lf 11342758024) (lf 105562780467216) (lf 11342758024) (lf 11342758024)) (node (lf 114362498449544) (lf 100062001020980) (lf 114362498449544) (lf 114362498449544)) (node (lf 7584211023) (lf 882808887433527356) (lf 7584211023) (lf 7584211023))) (node (node (lf 79724190736521) (lf 3441021) (lf 91267250585638) (lf 79724190736521)) (node (lf 102816619585683) (lf 105557411659800) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605361377491) (lf 131954281152576) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 6567788562548890320904) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959644179) (lf 11274616867) (lf 107759119401008) (lf 3959644179)) (node (lf 31339772715033) (lf 819740900531290140) (lf 31339772715033) (lf 31339772715033)) (node (lf 1794139) (lf 666607518017028104) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 909804095509233676) (lf 2105591) (lf 2105591))) (node (node (lf 2214830105) (lf 131952334995552) (lf 990907374527807570) (lf 2214830105)) (node (lf 139101174472861) (lf 11275075624) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925283) (lf 122608700391460) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 801722105317441556) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3326257) (lf 801731996492808228) (lf 1204359)) (node (lf 1466531) (lf 1080943082922508304) (lf 1466531) (lf 1466531)) (node (lf 96718788228421268288176160) (lf 9298239969427482083368) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047274567) (lf 945860936248999974) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 3391835) (lf 990900775847247908) (lf 13624254603)) (node (lf 7315267621) (lf 9298113855443775946768) (lf 7315267621) (lf 7315267621)) (node (lf 44535523139655) (lf 16643981364) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991999184944) (lf 1062958370959122502) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14161191059) (lf 927831143100301328) (lf 909830483788398634) (lf 14161191059)) (node (lf 33538930286613) (lf 105559559241752) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241820693) (lf 131955220676686) (lf 6241820693) (lf 6241820693)) (node (lf 8255266875) (lf 828737105206640648) (lf 8255266875) (lf 8255266875))) (node (node (lf 86322065875085) (lf 864791194952532022) (lf 1062970465587003440) (lf 86322065875085)) (node (lf 136351858475176) (lf 9150539909450900865052) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057755) (lf 882782499154460684) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034785) (lf 1062926485121990668) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 111055640805412) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 9150341744470226436112) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728707) (lf 7822284274044454305838) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860028456) (lf 12818743338) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1140973579) (lf 3178857) (lf 7785480228) (lf 1140973579)) (node (lf 130854635823270) (lf 10469212184) (lf 130854635823270) (lf 130854635823270)) (node (lf 1712209) (lf 12214599734) (lf 1712209) (lf 1712209)) (node (lf 7718199347) (lf 1062970465587028060) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980840616371454885892) (lf 102265520603160) (lf 936846584397054000) (lf 83418980840616371454885892)) (node (lf 65424633159703) (lf 1117005965339246616) (lf 65424633159703) (lf 65424633159703)) (node (lf 990909030104334484) (lf 16107044960) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329366077) (lf 828739301008506892) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6936696433977169445004) (lf 12886237248) (lf 7674692312553558081592) (lf 6936696433977169445004)) (node (lf 1126004373065261234) (lf 8855220874082240544808) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 121510666338460) (lf 860288693830090772) (lf 121510666338460) (lf 121510666338460)) (node (lf 3293443) (lf 81371645378580) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3227975) (lf 6979715108) (lf 4765048839)) (node (lf 31339370061861) (lf 954842291477315600) (lf 31339370061861) (lf 31339370061861)) (node (lf 14430101703) (lf 8855392014166615818286) (lf 14430101703) (lf 14430101703)) (node (lf 13429788193594314408036) (lf 129755190755376) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 26939175854093) (lf 3277173) (lf 6936804525309719674918) (lf 26939175854093)) (node (lf 4362477585) (lf 1116985074618007576) (lf 4362477585) (lf 4362477585)) (node (lf 47834460741651) (lf 9298086856935755857978) (lf 47834460741651) (lf 47834460741651)) (node (lf 112434676543674628493180980) (lf 74769609555976) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429642887) (lf 10940022812) (lf 891816085010481200) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 756690505747988508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167513) (lf 1080980466318442580) (lf 5839167513) (lf 5839167513)) (node (lf 1153060609606779068) (lf 828739301008556044) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319067) (lf 981897979403911246) (lf 936852084371357756) (lf 1319067)) (node (lf 35738221977629) (lf 7084387486198430908456) (lf 35738221977629) (lf 35738221977629)) (node (lf 876647) (lf 91265840758820) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 936830091722620948) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740061028098481635332) (lf 3244369) (lf 1062950674377408548) (lf 9740061028098481635332)) (node (lf 3959808043) (lf 8855301925681393827856) (lf 3959808043) (lf 3959808043)) (node (lf 13960249480) (lf 12482723892) (lf 13960249480) (lf 13960249480)) (node (lf 16175194343) (lf 891820484734795844) (lf 16175194343) (lf 16175194343))) (node (node (lf 114908697043081) (lf 3383707) (lf 107756703318058) (lf 114908697043081)) (node (lf 837769598262853778) (lf 6442876952) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929188018558074372242) (lf 9298086860234290741312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2039929) (lf 74770012258312) (lf 2039929) (lf 2039929))) (node (node (lf 10537361547) (lf 1080956280485314600) (lf 945864778902454320) (lf 10537361547)) (node (lf 35737953542169) (lf 837755299040804892) (lf 35737953542169) (lf 35737953542169)) (node (lf 67626206978075) (lf 891787499385962504) (lf 67626206978075) (lf 67626206978075)) (node (lf 2056439) (lf 1062926485121531916) (lf 2056439) (lf 2056439))) (node (node (lf 2214797329) (lf 1117024659922944112) (lf 2214797329) (lf 2214797329)) (node (lf 1135012671898730652) (lf 927833888658145320) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876069) (lf 114355585286180) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 7674692292762348781588) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 891794097865015316) (lf 90117)) (node (lf 6510092321) (lf 783705503086870544) (lf 6510092321) (lf 6510092321)) (node (lf 516151) (lf 8855392010868080934952) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 120952655151140) (lf 7852630117) (lf 7852630117))) (node (node (lf 92918464454789) (lf 3195219) (lf 936852081955274788) (lf 92918464454789)) (node (lf 4094042155) (lf 119856431841296) (lf 4094042155) (lf 4094042155)) (node (lf 12175328513094792527882) (lf 954868679756480564) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911055) (lf 945863680263340100) (lf 16040911055) (lf 16040911055))) (node (node (lf 936828446616682632) (lf 3539327) (lf 129749620228138) (lf 936828446616682632)) (node (lf 33538930286643) (lf 963870381587218456) (lf 33538930286643) (lf 33538930286643)) (node (lf 5704933445) (lf 8043744292016778559552) (lf 5704933445) (lf 5704933445)) (node (lf 113643749955258445950943288) (lf 828737101985349640) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550627467) (lf 11678277678) (lf 111057654333488) (lf 12550627467)) (node (lf 35737953443865) (lf 9298023790048298139676) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733439131) (lf 860268902083624972) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023615) (lf 828739304229896204) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597579) (lf 3359031) (lf 936839987327189028) (lf 1597579)) (node (lf 30239724216359) (lf 702640713149677584) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231151800) (lf 11677368366) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 105015306240042) (lf 16040911015) (lf 16040911015))) (node (node (lf 1946296333) (lf 3318163) (lf 945870276460675108) (lf 1946296333)) (node (lf 7315365925) (lf 9150566924451595370512) (lf 7315365925) (lf 7315365925)) (node (lf 131405666967755) (lf 1080980466318344244) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192107217) (lf 111063493148746) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161436819) (lf 89619862126608) (lf 103361878130730) (lf 14161436819)) (node (lf 33538661720085) (lf 14227767320) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995510293) (lf 131955623329876) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980598971) (lf 936823496263729160) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730843) (lf 1135007172595253302) (lf 6936804531906789441586) (lf 121508719730843)) (node (lf 32439015923739) (lf 1116978477548699676) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555767837) (lf 76972794044428) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050873) (lf 81367081975828) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 129749620178980) (lf 10000343173)) (node (lf 1384489) (lf 7084333429808762830864) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 9298023799943902789678) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 103360468844592) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956875) (lf 3342697) (lf 1062940778772643878) (lf 9731956875)) (node (lf 3288719377) (lf 1116978477548142616) (lf 3288719377) (lf 3288719377)) (node (lf 1513271053890756686) (lf 105565599039546) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16309182643) (lf 630578717038575624) (lf 16309182643) (lf 16309182643))) (node (node (lf 116558702747794) (lf 117660831105048) (lf 846777889042399280) (lf 116558702747794)) (node (lf 101717107957927) (lf 117654187327512) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839052823) (lf 954876377143345230) (lf 5839052823) (lf 5839052823)) (node (lf 114852675792889672121417788) (lf 945832893064970252) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615890572) (lf 1080969474624847936) (lf 882806689819557944) (lf 8117414157133615890572)) (node (lf 35738222026805) (lf 864783491727261736) (lf 35738222026805) (lf 35738222026805)) (node (lf 778331) (lf 909808494965243924) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 747678909788897300) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3195211) (lf 882803388063301668) (lf 11208351879)) (node (lf 57727112224777) (lf 819734303461523472) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023109831) (lf 9150548926545760272430) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957302051044) (lf 846774592856358962) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 44533509398541) (lf 3424633) (lf 7748515307749944885286) (lf 44533509398541)) (node (lf 62125695639569) (lf 954858784151683096) (lf 62125695639569) (lf 62125695639569)) (node (lf 102158438020455122562727954) (lf 1135009369001033786) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 882780298319003656) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410069) (lf 1116982328255512604) (lf 103361072824368) (lf 3825410069)) (node (lf 35737953558581) (lf 8855220867485170778140) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510256153) (lf 1117010363385905238) (lf 6510256153) (lf 6510256153)) (node (lf 1056879) (lf 1062926485121482764) (lf 1056879) (lf 1056879))) (node (node (lf 1269903) (lf 117658683703382) (lf 8117513256112264724548) (lf 1269903)) (node (lf 4094074909) (lf 8855301938875533361192) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 105015306240036) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 81371645476884) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 8117513229723985657876) (lf 77978150488493595035746308)) (node (lf 105563922071696) (lf 864770297587499024) (lf 105563922071696) (lf 105563922071696)) (node (lf 1564855) (lf 8855401018067335692328) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 129749620613156) (lf 7852564517) (lf 7852564517))) (node (node (lf 756683911430455428) (lf 3178841) (lf 1062952873400696868) (lf 756683911430455428)) (node (lf 2885984269) (lf 138548129792016) (lf 2885984269) (lf 2885984269)) (node (lf 120410416439435) (lf 1135012667535654964) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 1062957277017636932) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 734172510832263184) (lf 936846584397053994) (lf 1204243)) (node (lf 33538661834789) (lf 1135007169977434136) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327672045651) (lf 9298122889031309770816) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712122552) (lf 990866690986606600) (lf 16712122552) (lf 16712122552))) (node (node (lf 1286173) (lf 113260637044788) (lf 114356189265968) (lf 1286173)) (node (lf 106115288719529) (lf 119857237147676) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675210) (lf 105012756086796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445859000902036996286) (lf 8707709956493916209164) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1089541) (lf 3522871) (lf 91267250044964) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 756683905725431824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 1135002771930906670) (lf 565315) (lf 565315)) (node (lf 1108016365720617126) (lf 107758515421226) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 702640716170477700) (lf 3473761) (lf 114356994572324) (lf 702640716170477700)) (node (lf 1433647) (lf 9150666003643397701648) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 131948912312372) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507124990160) (lf 1062963868517261392) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 29139004497941) (lf 1134996725959720976) (lf 1062963868517138474) (lf 29139004497941)) (node (lf 93089501971846011145191444) (lf 16107044888) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330785941) (lf 14362083414) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846250171) (lf 666609713080860684) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638221) (lf 954865386523361338) (lf 846774594265645106) (lf 103914654638221)) (node (lf 94905178124558541550665770) (lf 783718697629237288) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12839492374438441861148) (lf 81370236092436) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249018049) (lf 882786895388770324) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 103358119936036) (lf 13221666949)) (node (lf 57727112241189) (lf 783705506442493968) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369543813) (lf 131953073193006) (lf 15369543813) (lf 15369543813)) (node (lf 16846250187) (lf 114354578513968) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222795) (lf 3375473) (lf 882796790993518630) (lf 11745222795)) (node (lf 62125695688745) (lf 819747494782369816) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513271053890756624) (lf 864793389479493690) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 68727597867093) (lf 8117197971152999383048) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 136350381572120) (lf 936849882931986480) (lf 1237015)) (node (lf 135802102669479) (lf 1135026961187029016) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 963883576398102606) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067180221) (lf 76973598867468) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778273) (lf 14227767363) (lf 945857084602859576) (lf 778273)) (node (lf 4094124085) (lf 981877083783725096) (lf 4094124085) (lf 4094124085)) (node (lf 1827031) (lf 990873288258060308) (lf 1827031) (lf 1827031)) (node (lf 3408145) (lf 1062930883167993876) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 97863514603556) (lf 13356032135)) (node (lf 57728185999369) (lf 837748701971038224) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027382921) (lf 9298239972726016966702) (lf 14027382921) (lf 14027382921)) (node (lf 1957999) (lf 101162049855544) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849072140) (lf 3375485) (lf 936839988938145830) (lf 82209907429036952849072140)) (node (lf 32439284441139) (lf 1080959575597105176) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361361107) (lf 117660629778496) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130743) (lf 1062924286098178056) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 819747502097350696) (lf 936856480001851440) (lf 1269787)) (node (lf 35737953558569) (lf 85768349843484) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549291054145634328) (lf 1135043453861691488) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 909407) (lf 846753699786522636) (lf 909407) (lf 909407))) (node (node (lf 1564815) (lf 119857706958938) (lf 107759925002308) (lf 1564815)) (node (lf 106115557187741) (lf 116559507521576) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 103360468844580) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 7305712375291212873748) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3506479) (lf 81371645935636) (lf 1335429)) (node (lf 352291) (lf 963849490866044944) (lf 352291) (lf 352291)) (node (lf 96716463925156082222497824) (lf 1116985074618466344) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892455) (lf 105014500917286) (lf 1892455) (lf 1892455))) (node (node (lf 5033517067) (lf 3293529) (lf 107759119400996) (lf 5033517067)) (node (lf 7315218445) (lf 954842292282884112) (lf 7315218445) (lf 7315218445)) (node (lf 1053955576127045770) (lf 14630469684) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722695729) (lf 945864779774967878) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 837759150552727568) (lf 101162854842410) (lf 10134659219)) (node (lf 64324987412517) (lf 954868679756480536) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 9150666030031676768320) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 7674647250169005228040) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280084) (lf 131952334995508) (lf 115455700910128) (lf 85837127663781805736280084)) (node (lf 105565532897448) (lf 138548935098396) (lf 105565532897448) (lf 105565532897448)) (node (lf 9224371956382669815962) (lf 860288693293219852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 8117504218126684389388) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630585349) (lf 3473723) (lf 103358119886884) (lf 4630585349)) (node (lf 100616656707719) (lf 7895963147455695224848) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 8855274920576303972398) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040680) (lf 6980100138) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 85771370446980) (lf 3162467) (lf 1062970465587003428) (lf 85771370446980)) (node (lf 91277957943850287122137102) (lf 85765396856856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125297806) (lf 8855301946572114755638) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 1062964968028889170) (lf 1990771) (lf 1990771))) (node (node (lf 46732801187861) (lf 107213658325016) (lf 828760191729549360) (lf 46732801187861)) (node (lf 31339772796967) (lf 981897974504865816) (lf 31339772796967) (lf 31339772796967)) (node (lf 990909030104334484) (lf 14630518874) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727732084829) (lf 76968632811532) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121506572181645) (lf 1080966176089964602) (lf 936846586813218866) (lf 121506572181645)) (node (lf 138001394393267) (lf 7822203205952626606120) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766813) (lf 105013292957716) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195139) (lf 990873288056274964) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 114354578391076) (lf 2617319431)) (node (lf 31338833174537) (lf 819734300642934800) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027664488512300269574) (lf 7896161322331974303790) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584194661) (lf 120952655151152) (lf 7584194661) (lf 7584194661))) (node (node (lf 13892968591) (lf 3539313) (lf 91267250126886) (lf 13892968591)) (node (lf 4362477609) (lf 963862685005709336) (lf 4362477609) (lf 4362477609)) (node (lf 16174948497) (lf 12483035194) (lf 16174948497) (lf 16174948497)) (node (lf 68727329169461) (lf 6567707497755597504520) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159251) (lf 819744752848519196) (lf 1062950674377408560) (lf 12282159251)) (node (lf 135801968418967) (lf 756690502795198492) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 963886874932985940) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104127525053) (lf 8707610877302113878028) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 778263) (lf 16107462768) (lf 7674737350748855124028) (lf 778263)) (node (lf 8389107771) (lf 7084369471799921393704) (lf 8389107771) (lf 8389107771)) (node (lf 8657838161) (lf 105013293514772) (lf 8657838161) (lf 8657838161)) (node (lf 3178773) (lf 846758097833033748) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541129293829) (lf 3539279) (lf 882806686598234148) (lf 22541129293829)) (node (lf 101166412513416) (lf 7822284257551779889168) (lf 101166412513416) (lf 101166412513416)) (node (lf 114362498449544) (lf 1080963973643681844) (lf 114362498449544) (lf 114362498449544)) (node (lf 7584210991) (lf 945859282216828988) (lf 7584210991) (lf 7584210991))) (node (node (lf 114908697059469) (lf 3506557) (lf 97859890708522) (lf 114908697059469)) (node (lf 133603213631667) (lf 426008) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410953375891) (lf 136352327729216) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 6789149491433807593480) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107127827) (lf 11274838056) (lf 1062957271447273520) (lf 6107127827)) (node (lf 66524279136297) (lf 9150404801462079504412) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398278219) (lf 74773166325768) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105583) (lf 936825693676109836) (lf 2105583) (lf 2105583))) (node (node (lf 2214830097) (lf 136350381572192) (lf 129750157590632) (lf 2214830097)) (node (lf 105565801365660) (lf 131952670539816) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990851) (lf 108858027065380) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 6936804515414115024916) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 828753594659684388) (lf 1335431)) (node (lf 3557105701) (lf 1116971880478343184) (lf 3557105701) (lf 3557105701)) (node (lf 96718788228421268019740704) (lf 9298275998224501112872) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047274535) (lf 105014501376038) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 3539291) (lf 108859436351524) (lf 13624270987)) (node (lf 4094042125) (lf 963849491537641488) (lf 4094042125) (lf 4094042125)) (node (lf 100949364644900102929465414) (lf 16912449588) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225344864161882050265136) (lf 936859779543466058) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12013723795) (lf 954852740864573456) (lf 936852081955274794) (lf 12013723795)) (node (lf 64325524332597) (lf 1080969471201902616) (lf 64325524332597) (lf 64325524332597)) (node (lf 7852433477) (lf 136353267253326) (lf 7852433477) (lf 7852433477)) (node (lf 8255135803) (lf 7674692286165279014920) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186389) (lf 927841589735833654) (lf 120954064437296) (lf 103914386186389)) (node (lf 1116998273120780456) (lf 963856088607408156) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 53332555816989) (lf 891789698409218060) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034753) (lf 76973599424524) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 114354578341924) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 9297915697060171284496) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 7896071250339426730030) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 7785406506) (lf 1925227) (lf 1925227))) (node (node (lf 1140973575) (lf 3211625) (lf 129750157590564) (lf 1140973575)) (node (lf 130854635823246) (lf 954848888546885656) (lf 130854635823246) (lf 130854635823246)) (node (lf 62128917192783) (lf 136351656640566) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 129749620686943) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670547) (lf 105564055535640) (lf 990889780730806320) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 116554675683352) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 120960574849172) (lf 16643981408) (lf 120960574849172) (lf 120960574849172)) (node (lf 68727329235005) (lf 846753699786424332) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117288054694580748428) (lf 927847087293972544) (lf 846777891995222072) (lf 8117288054694580748428)) (node (lf 9224227824150620029082) (lf 9150368779262130241576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553297944732) (lf 860290892853379092) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326211) (lf 747678905225494548) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3260743) (lf 129749620228132) (lf 9597689991)) (node (lf 26940786647049) (lf 963849490866274320) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503843527) (lf 9150539919346505515054) (lf 15503843527) (lf 15503843527)) (node (lf 139104396091627) (lf 129749620613168) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 26939175854089) (lf 3309941) (lf 7305739406784581795878) (lf 26939175854089)) (node (lf 7583834161) (lf 1134999473395925016) (lf 7583834161) (lf 7583834161)) (node (lf 63227757748243) (lf 8043735281518988918842) (lf 63227757748243) (lf 63227757748243)) (node (lf 112434676557187076642734132) (lf 74770012209160) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14429905047) (lf 927831143905607708) (lf 909830483788398640) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 8855193845887406506012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967255) (lf 1117009263874277460) (lf 8120967255) (lf 8120967255)) (node (lf 9445872513899808129212) (lf 846753699786473484) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319063) (lf 113260637192270) (lf 990895279899902012) (lf 1319063)) (node (lf 68723839311925) (lf 105564391079976) (lf 68723839311925) (lf 68723839311925)) (node (lf 942183) (lf 12818137124) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 945837291111579668) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740061028098951421956) (lf 3260753) (lf 101162854842404) (lf 9740061028098951421956)) (node (lf 3959775243) (lf 9150449830861283524624) (lf 3959775243) (lf 3959775243)) (node (lf 1663051) (lf 954865381221548084) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 909834889686761540) (lf 16175194319) (lf 16175194319))) (node (node (lf 114909770817677) (lf 3408255) (lf 108856349163562) (lf 114909770817677)) (node (lf 1089973376620322978) (lf 131948911951896) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929206032956583854226) (lf 7896161332227578953792) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121131113) (lf 846751500763217928) (lf 8121131113) (lf 8121131113))) (node (node (lf 12550643867) (lf 1080956277062393896) (lf 990900775847247920) (lf 12550643867)) (node (lf 66524816023605) (lf 9150422815860589019164) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608357357961242) (lf 945830694914506760) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 76973598965772) (lf 2056431) (lf 2056431))) (node (node (lf 4362346521) (lf 1117024662070427760) (lf 4362346521) (lf 4362346521)) (node (lf 138551150198940) (lf 8855364989270316662824) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315726437) (lf 122609505796132) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 846758101591228436) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 936830093333495828) (lf 286725)) (node (lf 10805813393) (lf 79168327057424) (lf 10805813393) (lf 10805813393)) (node (lf 516143) (lf 9150539916047970631720) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 12818645028) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731907717) (lf 3227987) (lf 945859281344233508) (lf 9731907717)) (node (lf 3288686605) (lf 9664462864) (lf 3288686605) (lf 3288686605)) (node (lf 12175328519691862294538) (lf 105559559241780) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911023) (lf 990899676537126980) (lf 16040911023) (lf 16040911023))) (node (node (lf 936836693155233932) (lf 89619861889040) (lf 7785021482) (lf 936836693155233932)) (node (lf 31339638579237) (lf 100062001020952) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852433491) (lf 963875879816708160) (lf 7852433491) (lf 7852433491)) (node (lf 17181909238) (lf 846751500763267080) (lf 17181909238) (lf 17181909238))) (node (node (lf 14698111115) (lf 102265520603188) (lf 1062960569982206000) (lf 14698111115)) (node (lf 66524816023593) (lf 113260167282716) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003542139083) (lf 666609717040283660) (lf 138003542139083) (lf 138003542139083)) (node (lf 1958111) (lf 8707691942095406694412) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335443) (lf 3408183) (lf 990883183660941348) (lf 1335443)) (node (lf 30239321546759) (lf 8855139796094808195088) (lf 30239321546759) (lf 30239321546759)) (node (lf 9445602264933595545760) (lf 954858784151732270) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781959) (lf 105015708942378) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887580933094851559428) (lf 3375457) (lf 990906273405468708) (lf 9887580933094851559428)) (node (lf 7315169293) (lf 1080943082923098128) (lf 7315169293) (lf 7315169293)) (node (lf 114912858300559) (lf 1135023662652096564) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419347153) (lf 945870277333106768) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7748434236364146507923) (lf 1080953530431176720) (lf 990899676335603754) (lf 7748434236364146507923)) (node (lf 64325524299813) (lf 14362001432) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327672045589) (lf 136353669906516) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315739) (lf 990866692597579784) (lf 16846315739) (lf 16846315739))) (node (node (lf 88521223348365) (lf 864793393975787578) (lf 828760195756130354) (lf 88521223348365)) (node (lf 67623924949035) (lf 1134992876326617116) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057693) (lf 1062926485121916940) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050865) (lf 801722100888141844) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 7784972324) (lf 13221568645)) (node (lf 26940786663461) (lf 95667175669776) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953940565910645915652) (lf 113261375242286) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 107764957872176) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956871) (lf 3195245) (lf 801731996492890150) (lf 9731956871)) (node (lf 7583703087) (lf 1134992876326060056) (lf 7583703087) (lf 7583703087)) (node (lf 1513262256791076880) (lf 7600923351756606799930) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1126035163082014898) (lf 630578717441228808) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 116558232961156) (lf 10939531288) (lf 882806686598234160) (lf 116558232961156)) (node (lf 101717107957911) (lf 1080981565829988376) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 8855392031758801862734) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852565098911132447113276) (lf 990868890009763852) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 270363) (lf 1135012670153392192) (lf 936849884542795832) (lf 270363)) (node (lf 4362575931) (lf 11274715176) (lf 4362575931) (lf 4362575931)) (node (lf 778327) (lf 936830092729516052) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 81367082024980) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 891810587452260388) (lf 13355835527)) (node (lf 31339370061833) (lf 8855256889685120040976) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486466157489704943750) (lf 1080959575597514798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554573168874) (lf 882810542271004722) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 44533509398537) (lf 3449251) (lf 882796793409601574) (lf 44533509398537)) (node (lf 62126769446929) (lf 963865983540641816) (lf 62126769446929) (lf 62126769446929)) (node (lf 120410953392339) (lf 9150666026733141884986) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130803) (lf 936823494652755976) (lf 16712130803) (lf 16712130803))) (node (node (lf 2214797321) (lf 1134996726765027356) (lf 1062952873400696880) (lf 2214797321)) (node (lf 31339772813353) (lf 837755296490618908) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120868889) (lf 1135024762163822678) (lf 8120868889) (lf 8120868889)) (node (lf 1056863) (lf 76973598916620) (lf 1056863) (lf 1056863))) (node (node (lf 1564827) (lf 1080981569252753494) (lf 945863681672626244) (lf 1564827)) (node (lf 8389107765) (lf 9150449844055423057960) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 105015708942372) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 6789203541226405904404) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1106053) (lf 3408175) (lf 945837293393559572) (lf 1106053)) (node (lf 1335331) (lf 9663873040) (lf 1335331) (lf 1335331)) (node (lf 1564847) (lf 9150548923247225389096) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 129757338239012) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 3211609) (lf 103361878130724) (lf 1138699)) (node (lf 7315218469) (lf 7822347307946563190800) (lf 7315218469) (lf 7315218469)) (node (lf 129206509461643) (lf 13825065012) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129856946281) (lf 1062957271447494724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 756694357259911184) (lf 1062947375842476074) (lf 3422724115)) (node (lf 33538661834773) (lf 12482723864) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995624981) (lf 1080969471202164800) (lf 51132995624981) (lf 51132995624981)) (node (lf 140754200477880) (lf 74773770403848) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 15944730714125) (lf 116559171977268) (lf 1062963868517138480) (lf 15944730714125)) (node (lf 136902151184567) (lf 10469769244) (lf 136902151184567) (lf 136902151184567)) (node (lf 8191345281055680184474) (lf 76972189679628) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105473) (lf 846753703544717324) (lf 2105473) (lf 2105473)))) (node (node (node (lf 872488965) (lf 3359035) (lf 3221569572) (lf 872488965)) (node (lf 100617059377319) (lf 7084306408210998558736) (lf 100617059377319) (lf 100617059377319)) (node (lf 581699) (lf 7822239238048180518958) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 108858027065386) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 702640716170477700) (lf 3490145) (lf 990907372917112868) (lf 702640716170477700)) (node (lf 26941189349415) (lf 9298239956233342550032) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532684431) (lf 7822257256844736544822) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731837136) (lf 990907373118521426) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 46731190542357) (lf 85764256006168) (lf 120954064437290) (lf 46731190542357)) (node (lf 93091568025198314593337380) (lf 16643981336) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117112149942421) (lf 131955757547606) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846119099) (lf 666609713483513868) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682637) (lf 963872585778118714) (lf 882803391284674610) (lf 121506840682637)) (node (lf 94905178124558541550665754) (lf 7084333443002902364200) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441811996) (lf 860278798225293332) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17248952513) (lf 891794094777729044) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 882786900221427845) (lf 3227973) (lf 107756703318052) (lf 882786900221427845)) (node (lf 31339370061863) (lf 8855220860888101011472) (lf 31339370061863) (lf 31339370061863)) (node (lf 1026937276495052932) (lf 136351119769646) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 114355585286192) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 3457393) (lf 936839987327270950) (lf 13892706443)) (node (lf 35737416622097) (lf 864783491727163416) (lf 35737416622097) (lf 35737416622097)) (node (lf 16174948559) (lf 9298023806540972556346) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 630578722407284744) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3691192343) (lf 138549404860440) (lf 945857082320945200) (lf 3691192343)) (node (lf 135802102669463) (lf 131948912312344) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917328870719638) (lf 981897974907617358) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105067049149) (lf 747674506776330252) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 221207) (lf 14362894422) (lf 1062950674377801784) (lf 221207)) (node (lf 33539064504349) (lf 92365419610152) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 105013293416468) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 81371645427732) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3408207) (lf 1062947375842476068) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 8855274904083629555728) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027366537) (lf 864791188308672564) (lf 14027366537) (lf 14027366537)) (node (lf 7584211051) (lf 105015709433912) (lf 7584211051) (lf 7584211051))) (node (node (lf 82209907429036952849072136) (lf 3391869) (lf 945847188998209574) (lf 82209907429036952849072136)) (node (lf 92487031301390908245950482) (lf 1116988373152940056) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410819158163) (lf 119859653066816) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880279) (lf 74774575611912) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 837761900606865448) (lf 945863679390810160) (lf 3959660571)) (node (lf 35737953558553) (lf 1080949679992504348) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549304248285167640) (lf 9298276037806919712880) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 115457138689183988937637950) (lf 882782497342357516) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8191210140627507527822) (lf 1080983768276009050) (lf 1062963868517335120) (lf 8191210140627507527822)) (node (lf 139101174472891) (lf 117659019165736) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892515) (lf 107764957872164) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 7674647256766074994708) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 91262283989028) (lf 1597573)) (node (lf 417827) (lf 981863889643962384) (lf 417827) (lf 417827)) (node (lf 96718788228421268288241712) (lf 1134999473396383784) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449944167) (lf 860285396503117862) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3342681) (lf 1062957271447273508) (lf 9597722763)) (node (lf 4094042149) (lf 8855391997673941401616) (lf 4094042149) (lf 4094042149)) (node (lf 1053962173196812426) (lf 786484) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722499121) (lf 990900776048754758) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10403094675) (lf 864780748316999696) (lf 882808885621522474) (lf 10403094675)) (node (lf 64324987412501) (lf 963875879145439256) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241820741) (lf 116562057658446) (lf 6241820741) (lf 6241820741)) (node (lf 8389615675) (lf 8707664918298619166728) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280076) (lf 138549404860468) (lf 115456506216496) (lf 85837127663781805736280076)) (node (lf 1116998273120780456) (lf 927827291588378652) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1810525) (lf 846753702135431180) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 8707800028486463782924) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 107756703268900) (lf 1409392645)) (node (lf 127005875314855) (lf 756683908678221840) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 105564793733166) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004648) (lf 129755190755370) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 85771571798148) (lf 3195235) (lf 120954064437284) (lf 85771571798148)) (node (lf 131403384938639) (lf 819740897712504856) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 9150449851752004452406) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679251) (lf 115461539659858) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980732527781374738436) (lf 10939170840) (lf 846774590507466800) (lf 83418980732527781374738436)) (node (lf 30239992635415) (lf 113256140750872) (lf 30239992635415) (lf 30239992635415)) (node (lf 120960574963860) (lf 136354072559706) (lf 120960574963860) (lf 120960574963860)) (node (lf 70926889558109) (lf 76969035464716) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 121508719730837) (lf 1116994973108994106) (lf 990889782341763122) (lf 121508719730837)) (node (lf 138001394393243) (lf 7895990182247599030312) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053717661) (lf 81370236190740) (lf 139103053717661) (lf 139103053717661)) (node (lf 3219847) (lf 81370840072212) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 115454224236580) (lf 4764803079)) (node (lf 57728185999399) (lf 864770297587728400) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736546106338197510) (lf 8043735274921919152174) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389533805) (lf 12818645040) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600842263877932630150) (lf 3178869) (lf 6789203551122010554406) (lf 7600842263877932630150)) (node (lf 3288670225) (lf 92365419511832) (lf 3288670225) (lf 3288670225)) (node (lf 131955422773392) (lf 136351925076026) (lf 131955422773392) (lf 131955422773392)) (node (lf 112434676557187077582389332) (lf 666607519426314248) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642899) (lf 837759151358033948) (lf 101162854842416) (lf 14429642899)) (node (lf 135801968320663) (lf 92369446043676) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272597) (lf 8855401042256591503444) (lf 6510272597) (lf 6510272597)) (node (lf 1153060609606910172) (lf 76969035513868) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 778255) (lf 16644595832) (lf 936852083566051388) (lf 778255)) (node (lf 68723570860061) (lf 100066832859176) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095471648) (lf 91263693275172) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3277077) (lf 882786895388868628) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541666230281) (lf 3178833) (lf 936849882931986468) (lf 22541666230281)) (node (lf 101166412513416) (lf 7896071233846752313360) (lf 101166412513416) (lf 101166412513416)) (node (lf 13289160840) (lf 1116992771199516724) (lf 13289160840) (lf 13289160840)) (node (lf 7449731119) (lf 990895278490615868) (lf 7449731119) (lf 7449731119))) (node (node (lf 114908697059465) (lf 3539325) (lf 101158828245034) (lf 114908697059465)) (node (lf 133602945163411) (lf 116553870114840) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605092909203) (lf 138551351017536) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 6936723444023752441864) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 963862690173468712) (lf 107759924707376) (lf 6107389979)) (node (lf 66524279136281) (lf 7084387479601361141788) (lf 66524279136281) (lf 66524279136281)) (node (lf 67626206978123) (lf 74773166424072) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105567) (lf 990868890009862156) (lf 2105567) (lf 2105567))) (node (node (lf 4362346525) (lf 136352529055840) (lf 4362346525) (lf 4362346525)) (node (lf 138551351550138) (lf 136350717116456) (lf 138551351550138) (lf 138551351550138)) (node (lf 1990819) (lf 111063492804644) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 8707691946493453205524) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3309875) (lf 846767993437601828) (lf 1597575)) (node (lf 3557072901) (lf 1134986279256260624) (lf 3557072901) (lf 3557072901)) (node (lf 106115557171361) (lf 819750793317351470) (lf 106115557171361) (lf 106115557171361)) (node (lf 7986798663) (lf 91266445205542) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624369291) (lf 3178845) (lf 936859778536783908) (lf 13624369291)) (node (lf 7315365937) (lf 8855401004873196158992) (lf 7315365937) (lf 7315365937)) (node (lf 100949364644900102929465358) (lf 963886874261880884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279995991998988336) (lf 990902975072010314) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161207443) (lf 963859940119330832) (lf 945859281344233514) (lf 14161207443)) (node (lf 31339638464533) (lf 1116998268757737496) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704818709) (lf 117661971955796) (lf 5704818709) (lf 5704818709)) (node (lf 16980599027) (lf 846751503716155400) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230805) (lf 100066497658934) (lf 129749620686896) (lf 121506572230805)) (node (lf 136352328261800) (lf 9150548916650155622428) (lf 136352328261800) (lf 136352328261800)) (node (lf 51133398294557) (lf 909804096918732812) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969249) (lf 1062926485658894348) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 115454224187428) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 783705503489703952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1459221260487139394) (lf 864786792409727022) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7315742795) (lf 105015306240048) (lf 7315742795) (lf 7315742795))) (node (node (lf 3154255887) (lf 3228009) (lf 91262686674982) (lf 3154255887)) (node (lf 1071961176664227982) (lf 963856087935844376) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412305) (lf 954863183003811894) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 12818743400) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670533) (lf 1335320) (lf 97863514603568) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 1080980466318344216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 16912449632) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 882782497342259212) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117414157133615939732) (lf 963875884313002048) (lf 846777892800528440) (lf 8117414157133615939732)) (node (lf 1126004373065261210) (lf 9297942731852075089960) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138553297895580) (lf 882810540257738772) (lf 138553297895580) (lf 138553297895580)) (node (lf 3350935) (lf 6936723450620822208532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3293511) (lf 7785021476) (lf 10134560903)) (node (lf 57727649128485) (lf 79171280076816) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165191) (lf 9298113871936450363438) (lf 13893165191) (lf 13893165191)) (node (lf 139104396091621) (lf 12818743344) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44531361898505) (lf 3342709) (lf 828753597881057318) (lf 44531361898505)) (node (lf 7583703057) (lf 864786790262095896) (lf 7583703057) (lf 7583703057)) (node (lf 102158438020456222141603906) (lf 954865382027067450) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 801715503818375176) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 981874339434151964) (lf 936852081955274800) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 9150341751067296202780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272537) (lf 9150666041026793046100) (lf 6510272537) (lf 6510272537)) (node (lf 1139548160517701820) (lf 882782497342308364) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1319055) (lf 1080977171206242382) (lf 1062952873401057340) (lf 1319055)) (node (lf 4362575901) (lf 7600923341861002149928) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 4228251684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 990873288056373268) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92918464454791) (lf 3293521) (lf 882808885621522468) (lf 92918464454791)) (node (lf 7181131819) (lf 9298023783451228373008) (lf 7181131819) (lf 7181131819)) (node (lf 50033081278475) (lf 102261024309300) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194287) (lf 909834883244310596) (lf 16175194287) (lf 16175194287))) (node (node (lf 114909770817673) (lf 3441023) (lf 114354578391082) (lf 114909770817673)) (node (lf 1089971177395601554) (lf 136347495333912) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8929206034056095482002) (lf 954868680561950784) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 990866690986557448) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698127515) (lf 1116985077504344104) (lf 108858631045168) (lf 14698127515)) (node (lf 31339638497305) (lf 9297996768450533867548) (lf 31339638497305) (lf 31339638497305)) (node (lf 104576584825608357357895706) (lf 990866691188293640) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056383) (lf 6936777489418304241676) (lf 2056383) (lf 2056383))) (node (node (lf 6509830169) (lf 1135043456478969976) (lf 6509830169) (lf 6509830169)) (node (lf 138551351550108) (lf 9150512894450206359592) (lf 138551351550108) (lf 138551351550108)) (node (lf 7852597349) (lf 115461539381284) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 7748515297854340235284) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 548869) (lf 3375405) (lf 8707800032884510294036) (lf 548869)) (node (lf 12953329821) (lf 819734300642705424) (lf 12953329821) (lf 12953329821)) (node (lf 1581247) (lf 9298113868637915480104) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 6980100132) (lf 7315693605) (lf 7315693605))) (node (node (lf 11342520453) (lf 3277139) (lf 990895278289027108) (lf 11342520453)) (node (lf 7315267627) (lf 131951059927056) (lf 7315267627) (lf 7315267627)) (node (lf 99740291233317385788735498) (lf 1080969471201902644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 107764958167108) (lf 16040714415) (lf 16040714415))) (node (node (lf 936836693155233928) (lf 89619861536784) (lf 828760191729549354) (lf 936836693155233928)) (node (lf 31339638579221) (lf 1080963973643681816) (lf 31339638579221) (lf 31339638579221)) (node (lf 5704933397) (lf 8855401031261475225664) (lf 5704933397) (lf 5704933397)) (node (lf 140754200477880) (lf 882780298319101960) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14698373275) (lf 105564055535668) (lf 945870276460675120) (lf 14698373275)) (node (lf 66524816023577) (lf 116558702215196) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407855819) (lf 105012755988492) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958079) (lf 828739305035202572) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3424567) (lf 91266444738596) (lf 1597587)) (node (lf 56628540153895) (lf 9150287701274697891856) (lf 56628540153895) (lf 56628540153895)) (node (lf 1153027620231151776) (lf 95663954493486) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781927) (lf 105015977410602) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720907) (lf 3408225) (lf 114356189265956) (lf 86321394720907)) (node (lf 7315365901) (lf 1116971880478933008) (lf 7315365901) (lf 7315365901)) (node (lf 131405666967751) (lf 117654187327540) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731837136) (lf 990906273606893648) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1220629) (lf 1116982327450206224) (lf 1062957271447273514) (lf 1220629)) (node (lf 64325524299797) (lf 14630469656) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135043605) (lf 138552693194836) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315707) (lf 1062924286098735112) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638229) (lf 12483584058) (lf 7674692309255023198258) (lf 103914654638229)) (node (lf 67623924883483) (lf 9150666010240467468316) (lf 67623924883483) (lf 67623924883483)) (node (lf 12839492374438441861204) (lf 105012756643852) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249050817) (lf 828743699055018004) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 97859890708516) (lf 10000375941)) (node (lf 31338833174565) (lf 7822203192758487072784) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369674949) (lf 116559910174766) (lf 15369674949) (lf 15369674949)) (node (lf 15906726091) (lf 107758515421232) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745239183) (lf 3244397) (lf 828753594659766310) (lf 11745239183)) (node (lf 35737416622121) (lf 783718697226534936) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513271052884099088) (lf 7822284280641524072506) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 68727329415221) (lf 630578717843881992) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 954848892909928580) (lf 131952334995480) (lf 891813885987192880) (lf 954848892909928580)) (node (lf 135802102669491) (lf 1117010363385823256) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 9150539936938691559502) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792886373586534460) (lf 76972793561100) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270359) (lf 13825761358) (lf 8707800052675719594040) (lf 270359)) (node (lf 35738222026781) (lf 954855485616848936) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 945860935041040404) (lf 778319) (lf 778319)) (node (lf 3326221) (lf 828743699055067156) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3260747) (lf 936846584397053988) (lf 11208417415)) (node (lf 57728186064937) (lf 9150404794865009737744) (lf 57728186064937) (lf 57728186064937)) (node (lf 14027382981) (lf 1116988373153349678) (lf 14027382981) (lf 14027382981)) (node (lf 138554371817700) (lf 105015306780722) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 82208726765350394861289480) (lf 3187075) (lf 882796794214907942) (lf 82208726765350394861289480)) (node (lf 91882494649641645491159056) (lf 981880382318559256) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 133605092925651) (lf 113262583201856) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130791) (lf 990866690986508296) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825410057) (lf 783718705078321192) (lf 103361878130736) (lf 3825410057)) (node (lf 31339772813337) (lf 864776894657495068) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120967193) (lf 9150666042126304673878) (lf 8120967193) (lf 8120967193)) (node (lf 1007735) (lf 801717702841729036) (lf 1007735) (lf 1007735))) (node (node (lf 1237135) (lf 1080981571400237142) (lf 990899677946413124) (lf 1237135)) (node (lf 68723570810909) (lf 9298023796645367906344) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876131) (lf 101161445556260) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 6936777493816350752788) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3440943) (lf 990873289667346452) (lf 1138821)) (node (lf 303139) (lf 927820693310210064) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 981877084186689576) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 12818743332) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885787659) (lf 3227993) (lf 945863679390810148) (lf 2885787659)) (node (lf 4093992973) (lf 927820694518611984) (lf 4093992973) (lf 4093992973)) (node (lf 1053962173398212802) (lf 14227767348) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856716849) (lf 107764958265412) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5570207763) (lf 89619861766160) (lf 846777889042399274) (lf 5570207763)) (node (lf 64325524299827) (lf 963872580610506776) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158341) (lf 1116998268757999680) (lf 64327135158341) (lf 64327135158341)) (node (lf 17181909176) (lf 1062924286098276360) (lf 17181909176) (lf 17181909176))) (node (node (lf 51129237020685) (lf 119857706909748) (lf 114356994572336) (lf 51129237020685)) (node (lf 136901614297257) (lf 131951865233436) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029675162) (lf 860285394758287372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067577) (lf 8117450174931155845132) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 97859890659364) (lf 1409359877)) (node (lf 96218610196615) (lf 92368640737296) (lf 96218610196615) (lf 96218610196615)) (node (lf 614467) (lf 8855256906177794457646) (lf 614467) (lf 614467)) (node (lf 66528037642281) (lf 114355585286186) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 79174300680324) (lf 3514795) (lf 1062964968028782628) (lf 79174300680324)) (node (lf 25841409253391) (lf 9298275985030361579536) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297862) (lf 105565330604086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753663541456) (lf 115461539561554) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 46732801155093) (lf 85766403489816) (lf 129749620686890) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 16912449560) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 136353804124246) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298289549712696230074) (lf 666609713886167052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719763613) (lf 981886984287633466) (lf 891810590539431986) (lf 121508719763613)) (node (lf 94905178124558541550600218) (lf 95668786282536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766869) (lf 105013292908564) (lf 139103053766869) (lf 139103053766869)) (node (lf 3162371) (lf 936830091722522644) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3260741) (lf 108856349163556) (lf 1006706695)) (node (lf 26940786663433) (lf 9150368766067990708240) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 7822347324439237607470) (lf 1630279) (lf 1630279)) (node (lf 7584194667) (lf 115461539381296) (lf 7584194667) (lf 7584194667))) (node (node (lf 11745222791) (lf 3482023) (lf 91266444820518) (lf 11745222791)) (node (lf 62126769446959) (lf 11274616856) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027448465) (lf 113262180548666) (lf 14027448465) (lf 14027448465)) (node (lf 66528305913909) (lf 666607514057605128) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3691175955) (lf 756694358065217564) (lf 990893079265738800) (lf 3691175955)) (node (lf 100617327796375) (lf 136347495694360) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 1117005965339394126) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224653533) (lf 747674507178983436) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 221199) (lf 1335392) (lf 1062950674914705464) (lf 221199)) (node (lf 68723570860085) (lf 1080956277062271016) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321745) (lf 81370840555540) (lf 6510321745) (lf 6510321745)) (node (lf 3490065) (lf 801722100888240148) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3457359) (lf 97864319909924) (lf 1122313)) (node (lf 12349415590) (lf 9150422809263519252496) (lf 12349415590) (lf 12349415590)) (node (lf 13960265924) (lf 12214255668) (lf 13960265924) (lf 13960265924)) (node (lf 7584211047) (lf 882810542942093372) (lf 7584211047) (lf 7584211047))) (node (node (lf 82209907429036952849055752) (lf 3416479) (lf 1062940778773151782) (lf 82209907429036952849055752)) (node (lf 92487031319405306755432466) (lf 100059182432280) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133604958691475) (lf 12885688384) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880247) (lf 747672308155727880) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107144219) (lf 864783498371137576) (lf 990899676335603760) (lf 6107144219)) (node (lf 66524816023607) (lf 1134992876326256668) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248956272664) (lf 630578720997998600) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2105595) (lf 891789696731316236) (lf 2105595) (lf 2105595))) (node (node (lf 1318945) (lf 1135026963804553306) (lf 114356994768976) (lf 1318945)) (node (lf 139100906021021) (lf 119858042454056) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 107758515421220) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 801722104512135188) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 91262686642212) (lf 1138823)) (node (lf 1368227) (lf 79171279847440) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268288241696) (lf 9150666016837537234984) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986815079) (lf 860288695038050342) (lf 7986815079) (lf 7986815079))) (node (node (lf 10403029131) (lf 3359067) (lf 107759924707364) (lf 10403029131)) (node (lf 3288637453) (lf 9150539902853831098384) (lf 3288637453) (lf 3288637453)) (node (lf 1695823) (lf 16107044916) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 108858631249990) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 10939924496) (lf 891816085010481194) (lf 12013707411)) (node (lf 33538930286629) (lf 981890277923356696) (lf 33538930286629) (lf 33538930286629)) (node (lf 7852499029) (lf 13825212494) (lf 7852499029) (lf 7852499029)) (node (lf 8255332411) (lf 801715508247674888) (lf 8255332411) (lf 8255332411))) (node (node (lf 85837127663781805736230924) (lf 837769597188259894) (lf 120953259130928) (lf 85837127663781805736230924)) (node (lf 136352328261814) (lf 954848889352650780) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555817045) (lf 882810539720867852) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034801) (lf 990868891620835340) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 108856349114404) (lf 2483134469)) (node (lf 127005875364007) (lf 8855193839290336739344) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 7600923345159537033262) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044840) (lf 129749620613162) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1171471) (lf 3309923) (lf 129749620686884) (lf 1171471)) (node (lf 104465350049934) (lf 837755296490422296) (lf 104465350049934) (lf 104465350049934)) (node (lf 8781650092016033906830) (lf 116560447045686) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 120953259155548) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840614172431630340) (lf 100066497314840) (lf 882803388063301680) (lf 83418980840614172431630340)) (node (lf 65424633258023) (lf 1080977167783411736) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112082825364) (lf 138553095848026) (lf 117112082825364) (lf 117112082825364)) (node (lf 68727329366109) (lf 801717702841630732) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730829) (lf 1135009371618508858) (lf 97864320352306) (lf 121508719730829)) (node (lf 855787295844221082) (lf 783718700582027304) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138553297944788) (lf 860285395295158292) (lf 138553297944788) (lf 138553297944788)) (node (lf 3285391) (lf 1062930883167944724) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764852231) (lf 3211591) (lf 120952453464100) (lf 4764852231)) (node (lf 57727112241161) (lf 9664102416) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736550504384708614) (lf 954858784957300782) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8389501029) (lf 6980100144) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187857) (lf 3195253) (lf 801732000922091558) (lf 1187857)) (node (lf 7583703081) (lf 1080956277062172696) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 138550948364346) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 747672307484622856) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159239) (lf 864780749122306076) (lf 882808885621522480) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 8043537106642709839900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120885333) (lf 981901273442500692) (lf 8120885333) (lf 8120885333)) (node (lf 1153060609606910140) (lf 801717702841679884) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 86441664369572614215221262) (lf 16912769148) (lf 8707800054874742849596) (lf 86441664369572614215221262)) (node (lf 4362575925) (lf 9150404808059149271080) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 105014500835364) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 909808493555744788) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740061023700435124228) (lf 3211601) (lf 101162049536036) (lf 9740061023700435124228)) (node (lf 12349415560) (lf 864770299735310352) (lf 12349415560) (lf 12349415560)) (node (lf 13960265864) (lf 864793387331960884) (lf 13960265864) (lf 13960265864)) (node (lf 16175194347) (lf 103361073111100) (lf 16175194347) (lf 16175194347))) (node (node (lf 88520417976457) (lf 3359103) (lf 103358119936042) (lf 88520417976457)) (node (lf 133603213598867) (lf 117653515960344) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206034056162730178) (lf 8855365002464456196160) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9150697582724241866934) (lf 747672311913824264) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361555) (lf 92369916264488) (lf 936857579513495600) (lf 10537361555)) (node (lf 35737953542185) (lf 102265050841116) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398212635) (lf 882780300131205128) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105535) (lf 76972793659404) (lf 2105535) (lf 2105535))) (node (node (lf 6509830173) (lf 138549404860512) (lf 6509830173) (lf 6509830173)) (node (lf 1135012671898730652) (lf 138549740404776) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8929278100447367282850) (lf 111057050353700) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 828743703081713684) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204363) (lf 3375413) (lf 882796790993436708) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 6198808649475800924176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197728441) (lf 837765192095268910) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 105014501474342) (lf 6912794663) (lf 6912794663))) (node (node (lf 909811796654784651) (lf 3244381) (lf 111057654333476) (lf 909811796654784651)) (node (lf 7315267597) (lf 9150548910053085855760) (lf 7315267597) (lf 7315267597)) (node (lf 100949364644900102929432590) (lf 981901273039798324) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991730552880) (lf 111057654505546) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12013756563) (lf 963877532305375248) (lf 103361072824362) (lf 12013756563)) (node (lf 64325255864357) (lf 1135012667535654936) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852433429) (lf 119860995244116) (lf 7852433429) (lf 7852433429)) (node (lf 16980599019) (lf 882780300735184904) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186381) (lf 1080963977066709046) (lf 7785480240) (lf 103914386186381)) (node (lf 1531963) (lf 981870487116922908) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 936825694683004940) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969217) (lf 747678904554389524) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 120952453414948) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 6715398548333900709904) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1459212463387459588) (lf 8855301942174068244526) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315742763) (lf 105015708942384) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301739535) (lf 3260777) (lf 846767993437634598) (lf 5301739535)) (node (lf 3288719401) (lf 981870486713761816) (lf 3288719401) (lf 3288719401)) (node (lf 62127843434513) (lf 1116992771199860790) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 129755190820972) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771907383428) (lf 1597464) (lf 1062947375842476080) (lf 85771907383428)) (node (lf 93696104730989123407855638) (lf 1135023662652096536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839151175) (lf 136355548954736) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792889672658419772) (lf 891789696731217932) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414157133615939724) (lf 981890282822516800) (lf 7748515317645549535288) (lf 8117414157133615939724)) (node (lf 1126004372998078618) (lf 819747494782468136) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 882786897200971796) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 7231871355800711905300) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3342663) (lf 828760191729549348) (lf 11208302727)) (node (lf 31338833158153) (lf 1080943082922737680) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503909063) (lf 963865984212058158) (lf 15503909063) (lf 15503909063)) (node (lf 1135039063399416036) (lf 7785406512) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 26939175837705) (lf 3252619) (lf 828753598686363686) (lf 26939175837705)) (node (lf 35737416572945) (lf 11677319192) (lf 35737416572945) (lf 35737416572945)) (node (lf 102157552558725185994768402) (lf 963872581281824826) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 828737101985251336) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910025) (lf 89620667432988) (lf 945859281344233520) (lf 1677910025)) (node (lf 9076653868811560468630) (lf 783712100559470620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120885273) (lf 981902372954128470) (lf 8120885273) (lf 8120885273)) (node (lf 1153060608667254972) (lf 936825693676060684) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1564833) (lf 1135020366734786638) (lf 103361878491196) (lf 1564833)) (node (lf 8389140541) (lf 8043645199630836695080) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 12818186276) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 81370840170516) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9731907719) (lf 3342673) (lf 891816085010481188) (lf 9731907719)) (node (lf 90068884532267569981440010) (lf 113259361976336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175328519692063694914) (lf 1135009369000722484) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943823) (lf 936856481008582724) (lf 16040943823) (lf 16040943823))) (node (node (lf 720655664502898824) (lf 3473791) (lf 120952453464106) (lf 720655664502898824)) (node (lf 1089973376418857106) (lf 864791188308672536) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1744981) (lf 8855392024062220468288) (lf 1744981) (lf 1744981)) (node (lf 8121131065) (lf 1062924286098227208) (lf 8121131065) (lf 8121131065))) (node (node (lf 12550627475) (lf 1116999921246863400) (lf 1062958370958917680) (lf 12550627475)) (node (lf 66524279119913) (lf 105563585773596) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439179) (lf 74773770788872) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023663) (lf 8117369110137863028748) (lf 2023663) (lf 2023663))) (node (node (lf 4362346513) (lf 702640708586242064) (lf 4362346513) (lf 4362346513)) (node (lf 532543) (lf 7896161319033439420456) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 115455096930340) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 8117450179329202356244) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p34860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbb2963c2d118814b1621c811909f14b0e39183baa58333cc5c883c719a9494e3d29252a57f1e9c21252bd887213e295dc61900aa18d403c92b991821f0e45187c2a56f02f415943bd88120ef295ac4090e460ef2959c17b037d4ac63c786cd0e810af620682bca55f101c1038420a55b17fc31a52ab8d0a1a042fb443f885610fa954c47908ea129c2324c8986d22cb263ac5ff08852bf690c8afd191231b41c38c7499130db41ba8c8895fb486457e8aef06de2bc2953c779254b1dbc38644458c0a1112428c8a310a11f5e45187d6a54710ac0c78ae124824a8642987d990721f6294fc5e90bd61cba94ec5e10bc61cba910c62924414a6e0998192a53319cc20282d1017a0ac294bc0c702094a561f892938f4e109a20cc79307fe080c1ef8418a52319cc32a869ca51f1e5420b528d8b821e7426085d4a517082421347d38d6e147c086813705da206c3e95289a4da1e8c3c55287886a17342e584649037239c40d41098caa34f2081c10903ba040a942c2cb05c2290a941d0950c06425a940c12309f90cfe201833ea4ff1f04425527d8aaa49ee2ae8b22a4b30ffc92c52798066110293bc43500ca034c232527586864882939c5cb0cd200a40bb81ec94ff130425d8a7ea4e320ec405c8f9101549be45387e191de1f82925d24b10d549b638f871d0bed49ae1049269818e041a05ad053219a092478440b18162003c05a423d842e08f2933c0990925488610b92208853101c3d5838d0851499620384288ebf1734069875ea4c7026424a44b3886a0af4259806b08c9498639284eb0b1d497e2e0820324b2175492ec843115b22bc456525b8412041a92cc2030835495e38d817507594956204872b24a719dc3c552518b921024396878aa4871b0c09182fc8387031c10480fe838307040ec81c2a4830c54293810d027148e61c18371195d48de300821ea46b187c02c8456a46701dc3fb87c191d21f02859c047027d42be08b90a5808e06c409f470f8e461e2a385c70f0ee21c2a851c7a50ea942769238848a1331d4c3324e0d9bf606c400280f10155231e46f88c69bf706ac07b80aa9697067c0f64b338dea056c1ad486190c2239c4244ae783660502570c609007a149c22248878a26043c09c48578dea056c2a7485582721f563fc88c90fa91ac633d86ac8d5719f415e41498e42163a0a1c1490022050a06ec005027d01ce35587730d6101c639583b8800b045408981ec800702dc06b80bf00e201cc06e80bd01b6000c0029237006210cc017802b016a02bc04b809910aa113442b8fa3086611340578099012e02d40d881b30a5a221c6fd909d214a428c2c6857316661d7c573488788ce221c35184cd1bbe0aec57048878cca198c32286430eb21dd425b84d490af38347db90a1036206cc29690bb2116001c85990af0b1a1cec2b98b4a90ab00c4307905a8fff206c47388d48f6b490c3ff4005806600c401692331e7a3d042338f4b1e7e17f4002400381b6037403980bf01ae00c401788871f4648d491b803100051d7e34384b2800b1864920800510a91d7620682ba800700ac05a80af036606c404c800320760a44841400388ce1d7c001875c8f63173434384b68ebf17ec43088630f621ed445c88d510ae490484c909b0a2e1cdc37d923e8ebb40e41489080800f1d743b7875e8007001c0019238a49f19a40f648038b9a12ca3dec7bd10054936400885d91462172443c0dd00e602fc018802d1e96221c919524b91f2232a924c8e710c1491e3d88854800b1ec445c86fb0c69000600280010c3608a2922c8552487239c45c480591ce2012918d23d10c5221e018802d1e8217ec018802d00663cf4003800108ce3cfc30c84550df6215447388b90c6a186491847b78f6e221a920c0070002186422a48bb8f6a22ea91fc6350bb61b5291ec7b510ad48ee37d8f7aa47318f42415237806600c4826523580624162919c031005a3d1a15bc40d056d48c62338f3ea45f239c3ff522d8c3618d2915c8ab0f9b233c3e6466982aa056401446658cd21784332522982ae054c01452278b920324062802909da163c2c6864b0925109e2038426a44b1c840be858ea44702f416680eca44301ac11f521f87d6081c213521d905a23e4475521b87fe10621bfc11705f9020e03e808300510d961b2837b06c60ddc5eb436586fe32d41b28be486ff0da41bf8bd2a433486490d838106d22bfa90dd219196a0d9c58e521986f60d8c1bc8b08a42f3d8c7aa82a522053d8e14c829705023d8a90acf3520b60a4c8165213a176417414f8f4aa4230a9414c8f7a968f158c2b08555168d33261eb8cc70796332c2cb8cc8998f0f2c663520f8d2e1a548e6520b83b607840df5207965a34ec2ae8d2ea40707740f181be9f1b0d0c1cb43038606481c9014f7d9efa3cec1898f8ca40f482c846830523550c0e903831b06060c5c8375205a40a0c6c18b905ca41b1ddc3b7817b0775482e184831f20c1482682583132269480e9019207a40e0c3c192905ea40f41ec18591a4a40b41241929154a40741c48d18313237947768ee86950d22458a8eed1650d2e4772900c06300ce07b28ffc2cf05ca293a8fec049089947ee02381469d8347ec760802d00623caa760d1fb1d9e00dc76051fb805e00d401d8ec2a3f30a9c14e82911ea947de148829d054640b28fac203082d) (ReplayFast.packedGroup 6 0x486c92ed25d0ba94cd605f849ca667016c0455331813202ca997c7210b21234e42288d2a65b073c1d7532b8baa22b446853298cfa1d72993c6870eb94b6e33a82b28fa33ff496d469f8fa21a7a3f2c7cd0fc94c963db884e8af71c4c2bd532391b223da990c743263f2364453531d84ae4162977c05b00ba07b23dcc7b90fe14ba60eb88b6a5bf03ac34e87d18fa2234a96cc67b09694b5e00b808aa5a7182497f52b788b21542951c0bf01d94a4633d86aea51f4134942c60920b949e67638f0f05263be292fc65501463de2929c4d300e54906466869ca47f19f415c523782461b0c17f5227842e4b62259c40d0965488e0619226a3eb10349774437886e4b5a706c0471c19439e2fe923e8577085c15d47d3842e4b4a10ac2150fa5438e10b90e69bf73ff496f4c758f224a42584c3ff24bd2bfe16990e2920717249744901806631d238fc71f24a5113621b844c91ff101495b48fd95fe2c2247cc2e3250923be1ff928e888b10ac22248ed885649e2474c03d2545239e107923691bf01046fd48cf807a4902457c6e70e09228e3d1875888370ffc20d42b1880a0ac213fc21304fd121e217848690e307fc91145d58b821752228c42d08a1115e21684568683100c1a0422b842208aa114c21104510ace20282b2890710bc241433d88060cf219dc40306750eae20083aa843f083c10f42ef842a0bba423c3ff23e9105e1ff8416882b0ffc20a441387fe104a220c42b088110f6215843c89c310c42704453885a114a22ac42d08a9137621884dc89bf10c426f457d8b8615f224ec5c709391fbe42387ee908b211c4224837908e20da415c8471055205642388148fa3211c3e841d7915e075a3f3c8af0fcd20e645788708f9f22bc3e747dd915e1f72005c8390015206641c88188ffb20e43fe47c790721f1a3e2c8390f891ee645187b89127228c449487d914621f2444c8a31111233646788cc90df233c4374811919e2042404c8cf1011236647788ec913323bc44c482f91de20ba410c8ef104122ce47c88b28f7723e43dd489791f2225a435c8f910d520b647c882c904723e441148c991922362450c8c9114122464648890913f237c44f487991be21e2432c8df10c92236474888c90ef23a443b47f391ce1fca3d7c8e70f5d220647388808edb23fc3b648fb92061db247bc8fb0ed922de480876c916b23f43b648b391ee1db22eec8b50bb91fce45985dc8fe322dc2ee41d78fe2075a3f7c7f303ad1fae3f781d68f771fac0eb400b8f76002a3dcc7b900151ece3d9800a8f5f1ebc005531b809614bc98a43a988020ea21d6c40107590ebe20083ae8af7170c2bd449b8b8e126a24fc5c7093d12062178480890b10bc242447f885e11fa271c43109c54bde21992f6a5e7172497952e588124b920a4c5c902914afe20392bea597085c96551fd886647f2961c40925854b5621c92d4a4eb18a493a528d84024a3298cc7a124b14c5e1049296a5031b0c9405263886e498a570c42b15c1495e2009256a4cf10dc9335235885a48d2930c5c924c101c62048070a44b16cc91242b9881a0ae225bc5cd096d162e2e4858aa62b10cc2264491886e1242247c437091d0dfe10c837e8963173425844af8b9a12ba25ac5cd09690d66205835886bb102c1ae435f88160d7a27bc43909ed0efe20483be877310241dc43b788120eda11fc217047d08ee10b823a8483085c12042f984320be217ec21905f913f621c84fc8473085c11c45538b96154a2a8c5cb0aa1153e2e5854e86af102c1ab435b88160d6a90fc409243d0c0610c830085f7086417d42ff84320bfa232c43508c9124e21b8492892b10dc24a44fb887213ea2a5c5cb0a9515362e5854c8847101c2114425880e1092210c4070841164e2e485928b1f17242c7458d8b9216322c8c5c90b214bb621a92eca52b081c94a48578b96215a921c21924852cce2058b32a62719f43575311820e018c11e530f9f46058476d48e58082022a3edc8e50fb50aee11c823f0c460aea986d22108e94c2e08c8146a6130adc06780c701151fb63f681d69f7f4af47df530782724a84221482791ca209a982c06303d94c0e3ff82eca60319f435452ff8dae4bf62218fc390a2236a5ebc10d17ad3efe7df8fc2a5f7081c21352f98fae236a97bc60f08994bd632d865d0bed4bce0c28148a5e3017c0358474a5df1e2c15a81eca5db01ac3148464a5d7033c0658028888710ac22150e385aa0b5c53c4ffd8a0a147c28d8ffc9f831c842d9875889f310e427c4fbf9f7e3f0429390e29f7f144c2878fbe8d57103406386aaa5d3061406181eca5cf07dc45881930fd3211c3f452e58e460ee25a1c5650ac2155c5a14bd38cf219dc2fb48e391ca238a57fcaff17a62b341b78aca97a70e1c1ba8bd295ff0e241b9838515fd4b8e02f92e18086022a96fd0010a0e479296ec7710ef21d525ebc42b007a04dc950844289f31b0c27c4b0997ae2c22876c5cb0de2117c2a850e78b96488496586f10aa13f0e7e190ed0a22439a96dd1751fc614448ca44f9824613e296cc7a524a64b242fb52d788ea11e42508464877710241dd4cb580be022a5ebccb507060db45eb4cb597ca0dc465a4b0996122b641b58b1ca5ab046427d52d3a5924b2a968c04302824b3e00c808aa59b140428a908ea597017c11f52c98c4e188c3c542ed842a)) (q (ReplayFast.packedGroup 6 0x144c194803b0c16087c3fc88c928a61be41cb8afd1c2d0dc660e8e15289e0dc2636c8c90ff130766eb840b080e51441b8c40b06e2101c6368bbf081a30721fbc73103160fda60ece1318390dc6205840707260dc2a2dc0452629516635b86d6a8a7102420582fb0d661b5c70f4371a8a6101c70b945906d60dc4578545995920db45e154578816101c1c954558eee1e0c38254539bae513c70a840b080e514618283931c2d384e1638e12a89f102420593d11b5a387c1948dd6a89b102c206944b80be08e29eec67327b94b6626892d8a893100438a88b2a88f208c41d54458f3e07fc172935ca887085c15c54418f521aa235ec6c10d7950fe37082eb06d20cf2a1ec7150e854e460609390a877135423c54398ee21dfc3545437899a1d7a9e5c5990e261e4c0fb938307ce4f2aa1ac1870e5a163aa19c7a30e1150c606180c500514d069a0841aa85f05b438a83aca85b1bcc1af542b8f2616642ea542990e621140b39318a743080425e93a0a84f1b8c0a88340a84b0824a0ec391283923de41788f69e4f4674793825b216d508e12f9058a8431834221541fa63e1d1aa0ec7ab24c9506ea0d826704b242daa0dd05b04c2467278ccf19283641dc12d9150a83709a413190489e333c0c78c825d1dbd22c641588b0a83319a42a8541786ea05343708340a82b5054152829f20b150567bb82991e8d504ea098f6905323ce2a09c2a5053e41227c2cf85052e41e28f9d0b7233a0a5c7cc4109821234e28e7d1cf239a1bfc8f951cf8df61c048e754118abe15946a9540f8caa1d1aa06c15b0aa5502e389934ea813159c9034121824204740f654078ab62af2a02c4e50a95500e59785a515715006006801701654ffe0fd83db0f2a0de420b53fd881205ec0f653a781a219ec9d353fb82f60ef29fcc76f0d5d4fde6a384bd152d33563ce86550e2616643a142b1856234ec66a84bb1a35335666a8d3e9aa34fdc6b48aab097a35429fbd3f7098212fc6a753f7954e12ec54853f58d0e034c25a53678516377a9aad04b1ed60a2c87b533d88d209c2989c3c5101309e49aa480782ba07b21d7c279078a1c6c0ba933d075e20bc41e42b199aa12e49ed820526cd0aa633983c504f20aa440388091016210415881c92685335625c87a525224a543d284b926264e5c66a8d3b1a36313467982030cea030413c83c505824cf49f9d27105614e5e1f79396a7e3080c99e476384f20f1415488071012202c42082b10ec6486a9edd3db15114fbe0bd92c2a7b734ec2608d3ea51b1c6c94648cb9166232a915c0bf03e612f49c1922b01d54b7e3ce820125bd1f7e02080aa81b713942a740d982da10040f980db0322036406f87eb0fb605a206dc7e30fbe1f6c3dd80db02d14f569ea818105f1497e92f8d3f27b633ca9f6c34304e14fa6029822aa78b1a1c9e253e5856e079c1af53d5a4864f5417d53dba7d20fac69d93db0b2a16642d08d3527ca34929f5c21b20b54fa666a87311a76130416e86650caa31d48c68c4d27cf4c9c26a53e582fa109c3b7858f09ca481a92fd25f15114f8e0c981cd02d14f8609581f10325497e69f87310162199416e925ea7bf1c4c3a1525fa4be2e429eec2d10d394f6e9208d3a906b20d40c953d986263c429ebcd3b0b4a2e429eac6c10b1d4f4e43788aaa4af0bac92b53c982a24f229e8c11705f14f3e0ad8550a79b168492053cba63e1d029e4c5c508021b8c175833f105623ea9a7c793269d4f1e1759134a78b034c15e528d84f24a6494683aea787006409f53c18fde21ca9dfc1e310051fa63f48194906b1f9c41a528d905e2032920c65505ba13043c9928d264222ac3b49240a77b078c2c845dd917617729ddc22d05720adc3bf81e706b94ee62728856a64f034c99347c78f8e214a9dbc8bb10954ed602492f6a767010c9778028a763010c9d7d2ef01154eb60f18106a7470f749d153ab88ba12c299bc203266d4ea608b8144a74f117425a53a5a4520e6244cc899114d4e8e90d81950fce210a9d0c0bf01d54e7e33e939d8f4a1aba9bad37508854b7e33880bf25bd4a2e3d6928a810705dc0bc8082a73702a4939538182da4e029ccc17702f200a29c0c3d527014a4e10492929197232c34e539782f64ad29cac27921ed4e4e376878aa72319d424e46bd8d7a1e2a9c7c207271b1eb4213538b8cea0ac29c4c635270f22ec3fb5385817a19cc96f53838b4a1e4c2ea53818e2a0eba7afc2971ebd4dfe3d686aea6fb486c3a1937b91b220f29bcc279075d4c863ce932125194dde1108270a6eb1ff4429537390161f229b8d22906b94dbe060849ea6db1694996536b8e5a164a9b4c22106814d9e0449356a65b07dc26082dd01464a3499688ab039e1f3407553658b26164427285bca66b19c499a53639e823d7c1408f72a6c30b3405e935ca6bf011c056535da4364d0407542f78e4e05fc17b83bea6b7234c34e48f58fc21fb23f4c7e911e94d660448102a6af0324083535582ea1c6c1d7535380be08f29a8c28d21794d3e99085d4a69b07141d7534ba682486a99dc17d0b214cb60fb933a98eb1c5463a867304f2232c405882d265a0ac29a4c1870e5a16429a3c45909611a8622c84b50efe154234dc6a10ec61a6a9a2c1f526871e7c90d53418f9e210a99fc0c70eb94cf63d0921aa6774a349378194a673031c99453378f42) (q (ReplayFast.packedGroup 6 0x16dc2de8dbb82fa164a6dbc0910c7a120a6d7c61900aa11526d4c6192969369e1a1823e9b1f1c8c3ab4d878c364fa26c1c6190c6932b61a182fc98571bd4a064ae788ca018423c44e3808e051c1fbc01f016509ee2bf92d4844f00fca10422589c20f24112822704f6138c1fb830b062236ea1fbc60d007e13fc1fb937518550fde306803f09fe0fda271c60d007e13fc6db8e6106460fde9ba8ae684f7138411284ff07920fdc6c78d831b4e1adc188810d06e239b413d43f789c208941fb853b0812101ca3443f7a976138c71a4227844a13fc27083c91cca36f4113810d06220dc474786b71d7e09ea113ce6f051238a2112c4e1044a089a13ec60b0d6e087c176881b0fe9089e1e48e651b7a0c442068227184a38a4a61837084f700ec305827b043d089e6de851f1d1d089627083c9044a147428d8dd2844b08946d78e230622089a13dc409080e1fec3fc87d7119204e41fb86d8844f10342038c83184a0b047104225844a36dc73383291c7a0dc420682ad184908967188d871d160434306803f08560dc41088409081a1adc9ba821f195a08941138223186209ec13e87b89b0f0c4c1888dd2995b1024205840d195a09e461644e385023962088c1110d72138a615c371043e09147204b5f8c8e199a573c371043e09141448e2089c30f246f18c2b09c236a46f4830d06e210242068ddb07422d7a270cd8709c237946f68ae71bda0dc4205840707260e5c12186f91d0e381430d8cdba55a307e460885108792b9e02384ff0a0614546fe8e0102322b9a5afcb5f183d31563cd841a98570f246f18ded1b0e10242038c2b1c3e36a2615cd871856043466d88db1c1e1adc18a8c5499b71f5c7078409080e233c0c583f298ab182401e8409080e1b6439883f903164c1a615c409080e145470081b707e51e2640d82ec89c30d843bb840b0f06101c3848afc879313846c394650812102c20393d11bb60f241fa8dfd1bda36a4288877d08121e243bb840d080e0fcc0db92251c0214e43aa92631bea15cc66d827918a90f266ed8e0f1bfa37b46d4851106e237a419383c916bf0ab46ef43c9881210342038c25183e308429c83c9078e30ac2da8b5e89c31384306860b1d1d39b61228d8a9b9b004400f80ae9b8f005c0574db9802215c600f80ac89c33a0401f8e7b28ca0dc42708361048e37346e38dd31b72143c35a821f0ff223242b84dcd89c23a0428e8371007e091c18e94988ae339b436b44e19d0239ec2b88eb51b9a00fca328eaf1d7a0ca4270821e9d6b0dc412282430816101c1c98e3e9d0339eca3283711d0236f401d8eb51d1e138410f8ebf848a3912270c6b50a26043c3fa87fb0ff222043eb88c909c204dc2af86d69d6b0ca47474ea38abe138273dc40908164f4271cc245048e38fa2b8c40908164f442b88daf1c630a046d945719cf600fc1b8824b1c72239c3fd88512956369c01f83710496239c3fd88510ae251947188511088515c601f83710496239ca328eb506e2186c204840b021e144417d86b30ae138e61948e391d170a0472e457188560dc410887f511021fcc271863f0c8215c475f92631d4539ee204840b1cf64f4474783291b7939eea328e810862365c1b8861b04960844204840b05f24f4417d8e8f021636f4359803b0a26239c71487f511021fcc271863f0c8215c474592631cf5530e1568e44a96b0154a5a54c18c3252fe3488632a97b1864a5b54bb85320a3471054b980ee4ae431954b78d2e18caa5ac49908a90ebe16083ae917b219445e54b385860b6461f54b18c3218ca918d231090552be16882e515b936e618f83291b7152b60d880b2a957149c22154a9863e087aa53c033088649fc03b54a5807e52623f8c85d0fe1528e2f486669d0f3a1c30085ff1bd93a1e743860d1c091fae41387eaa94317a432f549f85ca0b4461c549d8c8e499a5ebc52717ad526e02a8078a9334dd410f544f807e513c10f549785f60be42f5949580320902a49c00d015d524667882c11895523e018831311cd17762ee8634a9131e0ca3a81e90aa25224a46c6f92917520c695940916495226a3a878303d215443bb92078e0a481aa43c64109050dc61b887770f061c14a415485a8aa0e5aa41c53d240e156c2af8b2886e31e0c1b8947503d21544592877729061c1469754838f060dc4a3a81e90aa252062b38d2aa8ef17f418a9476a8ff1edc42d53898c024e24473547d8c160c4c10f4a9b8abe159c54d4a9f953e286c2ae8aa6a57717f437d92baa8f7171c06081d6a8f3058403c47d5821a0c443ea54778d6e519aa3ac40b081a51ce314806b048139a67348e6d8e021bfc75e4e699cd21bec73652638c8e498aa38c017015951be30c8450a8db15fc931546b8126190424254698ea606dc1fc54678df6147c36b54658812102c09186c30601518e323865ea8c31cc432f545f902a23eaa2ec4d1020d514e53d82c31881387e0d883f29baf321c1668c2886e30dc46eb4c7f878e31fa70dc1b30285385600f814486e30dc470a8e1b0626387aa28c40b080e0e5aa27c7fb10a211025b7c1b323f52d965b38b6507922dba70dce1b0eee1e0c70f87050df632623eac1370faa239a70cc61900aa115a70bc03b026e1f5410f4e138d7204442704dad8232051260ec7770f061c221b8c37104861024205840724864f4470c8dad1c3e) (ReplayFast.packedGroup 6 0x2ee2ac8ca1905862baa614ca5f058630a2ac7c3b105fd563668682c118c9562e1618c6915d6159c63254b3a96629e41608a4cab13159c50c558785a60afc61f5545aa8a2bfc51b5585949e280cac1c567149556065028a5d2aff159c64c50119416401e2b38a76a00b401434b8695202140168038693200955f63b9877f0e194e963c3877f274a00a41af811f0b9955ee2358550aaf31b840a692e8aaeb090400680672ae951c60069470aaef4bc411f5575aad61732ab9c315203155c60cf80aa8ae3011c2b855598bc2177caac556f869208faab4d56f0d2a55a2ab7d0b70d2e42a2ab6c7730efe1c141cb556b812e067c05955698d26429aa23c055294d105ea0b9447082d559e3c3878505fa0bec1d8811b03d955960da8142aac70fb417f55618c3618caaafc207016155763c3878503620372aa3d5472ab7079c07f5559a4d6041caa9c0c90d114ae695c8076aa9f1dec3b9822d2a9e1d540db83f32aa602caaabc20924c9555634384d4aaa7007c04b93b6aa9f1dec3c287730efe0fd41fe817b0356553c8fa51b189aa0bac8d855518bc2177ca9f86890192133c0834571836215c409f554faa660efaaa6c1b70161552e09084fcaa931dcc3bf8704aa8f17842ef87872a6a03fc2e680c70d11550e0199542aa8b0b6416a8be2aa8701dc93f88ecaa83195467a553f818e0adaa9ecc1705b62f92a97d52f053a54ee1439032aa73031ca9bc205020d54d60ec81e301fd54ce08d82fcaa630ef49fd8183016554be84582832085534601980532902534403b552d81f254ae02080aeaa5308140dc44a38946499aa93c8bb2a4b1bec31c40018c3618cc45c88c1245e21440008440aa47206c17755219cc21102a8fd51f053a0a6c7a4551f9e760a7c845551d840a03fa176c10d05d912ce93b84b2a447078c911476385821d8a9fcc77b27f14e161689384a6bb07fc9ae4e0d803e38328d7c1ff235d52fe2fd94bea82b00e4220427d862609f2a05c59928151f5601d87d4a3e750548f9540f8f22503a96fc4bf25bd0aa616782a898eb0f4c63a536183fe4d823e9d44d0fa5085618a8214aa2f0b0ca8b4b4f8a3654125a1cb43169d538e2cd94e2a9af1804a6b5303862a4c0a387c4090e1d53062fd94c0a8f71014a3d536d87d24db2a17c60d2a394e9e3d69264a68b0f749a24d8784ae361a736c67b1cd94e0e1ea942e920307dc9c1442b88562402423c7a1108d4b6606492d8a44b13349d345c98b924892a8ec03f0881546e0ec81e30209446e14a82812235546616082bf12dd545e15f890caa2b0864a89c3f52a230ff40bd83beaa1f17fc476550d80924cc23c0c5130f01542e78c825904ce3ba2a84cbe9097a2fc2a83c51d088554163048442aa0715fc24a53cf8dea4f3aa7ec5b129f95406370833ea9ff02543ae53d38baa4f4c24f54fd89ca53ea056c01f002203ec0d680aca9f705f42c754f98efe1dec3628bd2a9ef1e1c3bf85cb02b21544a7ac06503d9508e132826b284546be166841324e223fa809c205018a07b2801c10d10a908a630d82289fdb3fb4188832923653fb680483131fd93fae7f583130622400a7f5cfeb065246ba7f7d013236e0ca47f7501386260c448094e399c720dc2a79c6bd05fd17362e680c903d9250e10b84350c5249b24a0c941128617da4f4c9e90aba27caa78cac3025e2e621e3c3c3078e2daa5a7cb47169e2d1c2ac8d62865f0bac19754ef8d5e09c433c8240a9db19fc2fb53a383ee1e849d14b098f422c22a75c6550f221a729a2c2db268953a605f84bf0ce2127aa73c7730ef61d52a72c7a30e09538e0b794dea9c3080425e942aa9bf07dc0ca478180760ca43c042ed8d6e0bb242ac03b10aa087aa6ed2a1027135166a28d59097a2a52981c10d0d6e4c0ca3b54db83624d7aa6cc5130dad4e1e300825d296e4e1c10f54d784c6087a636cc6d043d5356650855d1939231e42688c70cb14bfe01f92fea91f098ca4754d384da4b2aa68d22f0f7d533e2f785e30ccd53360d891faa9971f1442f4dfd8a1237f275ad4c91d6a2be2a64c55b0ace2bdaa63c34305f552de300825d296d5316a5580b2a98722e431854bb917252d69239234a76f0bf41df52ada76e4ab2a55c01f027d528e08b813e910f12644435411a822212aa4cc043259e0512a40c61b00a6095c11454699722166c69d45778aee15d49745467a5da11d297bc04b25ed04462b98110a82322ec3185207822e0bfa75fc5672821221e02c861f08a91e0635a92f9110d1dd63ba8ebf0b96519a3bac7750b961e0490354678abe5202a30c5df2945503664a8b690b36324a9f9c60f26354fa62f784fca71712ec5954ebf8eea1e0438294831d7d4be697c86d8a6fb03049c55375a54204d2983c88d109549663d092592503030433a93f29da706cc05848f78e3623dc92b4ecf8f3e105275fc5cb16493a1e1ef8e869d7b232445f4eb58abe329a757c43925013a8e194821e9d1f191c2474e8b8e5a061c1de4e878f2a1c4c9be4e81842e09ba736c4cd0969399e3d4870c8e1f1e943874e65887a39869db86329cb32a6c54f47d78bfa519a09bc7d711123a8c09b4e3580b208a2718c68b28c1388e41783ac9c1f383c18983151d9d383e76983291db9380637d85689bfb15cc68f4df58c8e124a6f6c5671a41378e134905c9ba716dc0be85bc9b7b)))) (q (q (ReplayFast.packedGroup 6 0xa6414084d52bb12d2e3c387850ee6003400b806300ce02ac97d82071695576e188910cabb344ac34b912eabaf07e4a054cf7abae55c4343804f05020a6426a8cf72255575e16e95a785b629c2aa8c1611f9538d630f8e34a7c706dca734ed5809e3b547b1526f823e563a76ad26f009e177c14c82811daa4f8c122825b1dfe23cc2ef935321854f8e9f18bf28fc71dcc1048427033e1f8a9f1ced5009e0a0414c926f058a2ebc2ef88f30ee60824aab95510ee6109c2ef95d91dfe55ac00680471b4e3f2c886831102c22b223f4c16f0fd24f7a76ac04f2b4e3b54169821b190d3b56ad38bf29c1f383c76a83111e2d23ce3b98209084e555c020956b2bb24c22471d5950b211f8e10487732aae031caec82b68ecf1b343c887e30fce238c47992b10e8e1d9caeb526f809e49bc7b148b1916217523edc1f30b4a24040cb88a9114e037c3ed87e127c55736ae68bcea4df49bc02755d98ef61e143b9877f2ade47d2937d26f2bb2086caea55d985ae49baae2c8eb0e7d4c7e2d28901263e503a937d5c50ae249bcaec8bcea4df576c05841978b4a24049378196abb75734ae281b12bb30a641408fcb065244c2aebc6930e05575616a8a5eab9b0b7451555c595fe1dcc97d80b0aa5f0b5c16e8a1ea52f4bb493b82b6809f013ca979297095956166b48b511acf15746b3555fab8a0b74ad252978ee6557a832d29720c954bea9795850112013cae655d385b60b7453955cd8ee61dfcada95cd0e1a1c04ae8d5ab2a7b0b6c16e8a7aa0db0104836552f895a5614027952f0ee654f402092652aae4b5c46f553d809e561457f80f92a7a5732ae7c267049a409aa9ed5692b6a099ca9e55cda0f2572e1439030ab0b561425655c998d20b0c55555c78702280aae2d5c52b8e28141b48a06ab8f0dd41c08a52ab8b299c64c83671435570e51c82dd182d56ee60b8381179d561602787732b0a557e93295572abd28865108a03025628f2ad2d5a5193231cc1ba8afaab4b56941c08369160d5696660836716a128c651b8a312b4712ec51a5585809e09dcaa95571a9660b6c16e82c51485483e90791c70d264712aa9d5a72b7554f656b8be306f22f3a92fd25f05a60e2458d525f95ae0e1c5f150a180ce08fa76bc265049a3b5a7a4d53d05a60b5c68944adab463d22027c04f21420224256509b8bc2177c98b9065aaa604127d6d09b1f5a0c548324817902e4252256c04f2b0a12b26aecb431ab931ae63582c31559382692f8aaa900f025cab844ad809e428413685f92ad256941c8959f095a47cc4038e0905560b0cac88aab2b83159c55244adaa5e013cad2959f21420e441c58087010255a4136906d095a201e223959b27b512b62f085df0d1210743c3878508de116425680af003e025c40355ad813202ba836d06d056d56ae55582d91a255696ab494b30d0e33dcacf559da46e0d7aac9d3cf29153576acd8d5cab0f07f4a0550a1809e4284ac2c46d0c21551656b8c170abe302a9e0cad71806158c60850bbab260b7416282d714512bfeaa28aff05b60b7451650a1aa5e013c2f285e10bbe1e1c85090bb083a4f04344935301920414020807f2a920e649d280970b9a543e0ad948aa78310743c38785018e55241cc93c103da0d24a9f53c1a62e49fe020956aa17755241ce50a1aad25674543506d819602ba704d06d053e3cf47048f30a0db42548148e0984a200025a3d0a9053e3d0240bc2872069201669186551a4d120e274802880a3561c16d82c505ae2eb2027d5852a5e1dcc3bf927f00a2120c02791f32a8e076c30887052426111c23386fb0aa235745a38d68809f09c42f085df00a2120c2678689045a031c15584b90486035c2f180fb24ce5704207839105ce559c40b8851009e111c13f404fab4a17e4027828711da40d2241c7730efe11e4223870504ff566c5a881659aba158c6b4405184e2035c2f185e10bbe0b14ab484b9099e1a24063822d2b4a56b4ad580fb24ce42dcae083912ace41b4027844b2176557437d95b3062a3262027d06d2142410c7058e09216e090c2fc866b08ea4254227803301261904a8795431092214c0278051100a49243e2827f090601ec1d1849f02ca4f02ae0c4cf0bc209c42ef86892a9f178c308844b2a9d340658e8d0f0ac63402abad5752a8d56fe0c383beab6f0124ab5527fa4fe56dc5f955bd8ace305aaddcbf32b730b4c67855b7ab4a09a4adad5a9216d561eac38be305822ee2ad8c06b047956be76b82511dd149feac280d72a5e17842ef9569099e1a2406395a7083a070caa882d70bf2177c3c387852ade5694ad581ed2ad600ac0248047212a56cc0b0950724fe01eaad3c2d705b62f6aab7c0672add562e32a8bf6ab0b562cac28a86ab175614ad795b10722569cacf95552b1556c616c958519e156be16a8bf32b0b55a4ad795b107220b1416e95552b0956ce7da86931f6d56c616282dd05b6555452155af85ae0b7451755ada3e61a4c7a4d043050a3d22ad5c6932b530a1c820548181960ada3dac61b29021ed431955a781ca569677582871db1568e14f82871e6556867078eec882f1e6c0fd841699ef2a1c16c8cf7097a3432acfd0a9050e40eaacec2d517e5566eacc8b4d0ac22cf2accc5670aca3562acbccab0ace2bea92fd25f1ad956560c3817d07f5564eac98a37057e2932ac9c2c305aa) (ReplayFast.packedGroup 6 0x37426a8ebea4bb059492e804e83df2d2c40c95c102ca07bc16e8a8f154e171c3cb81651696570455388f314c61b841038a2307c6076c0ec877b0cd61dfc54d85650a9e2a4c92184e5154223dc1df8a6a91ef100c47b41ef9696081c0ed81ef103257040b282dd14fe4b9e3ce877f0ace289c09583e3153e158c2a78a9709ca2a8c2cd816f1dd34b9c2ea48198ee61dfc382881891e705945a58ee911e63fb67f6909babee159cae44fedab1a159ca784fb5858a0b7451e48f396963ba40b28f2310323574aea81650ace23ca791c38b277520660b288189dd31dcc3bf838d0e0d3576ade8c10980741141428f4a944b0b5451248f385aa2a9240cc5e505ae159c16e8a348bcb0b5cae1416591e62d2c0b28cab0bca57c4ae0957e8bcb1dccaab838d05cf565c64c416591e61dcc5a58209084e555c06b840f009e183c2f185f902ca090c1c5808904e2551caba82b52aba1994155956707e21d4c173881911863fbc31c853b1f6905965a587732aae1dfcaf788f30ee62d2c10484272aae013c30785e70bca178c2f085df0f0e1dec3c2838d0cca1d4c0b286890192133caac909b00fe02149a9955d274a55ac00f809903da16440ad84fd0a7235720b2c0c7009e1dcc5a58209084e19943a983f12aae0e34479860f02ca551caae853b2a7e0d0c7078ee9182e159460141658f0e1e1404280dd0a7656640b24ee984d2096c7f648f38ee62d2c10484272aae013c30785e311e657041c5808904e2551caba82b52aba1994ab383f107da1d4c7918ee919313c8e29d8fb51e463f34ad085631a49568665f8ce11ab60bac28d8fe89f6b15945cb812b2b423ed25cbc567172d23ce3b9877f0e0a23caaedcebf0d2e3fbe7f78fed9f6a576c85c4ebf9fda42ac7d7831520cd23ce3b98b4b0412109caab804f0c1e17842ef87870f0a0e6433283f10ea623cc34480c9099e556484d80852aba55ac0f6815b068a14ecafd8ebf1e463ed434b8fed1f5d3afe29d8ebeabf70b5c1628baa9dd315942b3853b194123ce4798c9905ae159c5e648f3818e2d2c3b995570732082421395fb11e6070caae953f06863ba4707826917e923ceafd80c70ee62d2c10495570732177c479810508d64f3c16b8c132bfb157460655fb818e1dcc5a58209084e555c1cc95fb03865574a9f83431dd2383c0b095a18df63f32a65c0551c32532c03b4e0f9c1e5682774cfef1f6a058477455fb818e1dcc5a582092aae0e642ef88f3020a11ac9e782d70abe159c60455f9982e575616a8aaa9eb35754ae64f39abf23ce41408f58abf30a5c1429030abef2a941618c6496c728941618b62abeb0a1479e55f3857e312aaf8c77f0ee62d2caab95ef8e0a0e62af6c0610961576e18a832920d557063b9877f07221c1aac6c2c505ba293a51fc2c505ba28faa78c2dd058a292a7a4d2950cc93c8e09594f0969756345a58f491e460b4c56b558d9e923c8c58d4f498ee61dfc382958d16963c8c1698f490ace3042ac6cb4b1e461dcc3bf87051a1a159c7a44b4b9e462d2c04495510ee61dfc3828b4b01123c8cad5958d01120b64ae0558d9e462d2c04495ab0ace3432aa8cb1b05b22862791c2db1e461dcc3bf870505ae553c5f0501182aa13ea791c7730efe3c8c80887052a79404616e82db2021497e2b38a0a9e4702245a5cb4b0ee61dfcac68f23169655441698c110ace2b5a78fd09304b63c7a791d5492aa22d2c5f18f4924be0e7478c4ee59e4609a412e8ee4aaa30b6caa855d983c20d7a3e0c14d2a011ece3e087b2ab1b1c147a4555185ae2d2c3b9877f17c21c14aa7cbe50ace2b32791d0a704b63c8a92ec60f28752db61ee8b6c9fd71e8492e88469f6b3fbc7da4fad9fd63eb27e6cfcd05023ee2898c271045a3b525a5cb4b04e208b43b9877f0e0a3b52886c82706813b561cb8276969755c42f085df0d12013c30784cf08f1013e2f38ed5169602240274effaaa20b1416d8adc809f553c2f3804f05020a6414a8b4b01ae3b5412185e304e25634063822d1dfe3d8c890912f006201ec3e287c111861fdca6b910d0412559caae95daa21b0a6413882811dfe44bc14a91211ec608b40638277048617e488680fb072e576437c8638a21b178cab3910d291e44c2ac6c5e7009e3b5413882772a9e0a0414c8b4b0bc2177c3449575099e44bc89586972aa32c6c1608aeaaa9f179c027828105320a545a58ed5011256340638eff1ec64484aa782092aba5542aa7c5e7009e0a6476a8b4b011209c4140958d052a4484aa78f62abd718649c4558d8bce013c76a8b4b011209c413b8281053217842ef86892aea133c897912b0d2e11e423b958d0ac6111c22c8d558aba3552af0d5e1296157a602a92b92961579e002815caabb011caae55758bc2177c34487730412109c1c5878704da55d2af2c4590d11578e08f81ec9697013c5a58f62abc322e49178e34abbf056c1ae55dd88b2522a7cccf990d2e3e5267bc8510886156491a4b4b9daa013c2f1877319ee57745a58041052a0a6414095df224202c4057921f0362007c17f8c292bb7576c7e54b4b8bc6177c13b827107162d2c1208687056a0a5414c828122423bfc20e85712ace3f2c886831114be039426a912aabbb3b540278cf72bba0b1416e8a452bbf1dcc02080b1015e081ca40826d24c957762ef827704e20e2c5a582410d0e)) (q (ReplayFast.packedGroup 6 0x22a441382e92a0124a6494867d1e4657444948f230cfa25242b3955092930b6c16e925e925319f448f89291267286416a8ad6925319f42b385e4923f19f42f285671449242648f8909009e57149558433086a022423a49098cfa013c49992ab125219f4484492993f60b7449449099212159c4a4490985ba159c4844933926627e416e8926926724cc2b3894692670b742b38906923f19f4027891f2b8a4aac49989fb05ae25fa499c67d1265247e027867d0bca247ca9792ab1267159c499552f8cfa2bfc3b98217056e07744f3c39924c9247e33e877f2c664f9495589330aba247c16e89e6a7cb085c10c93e49267252416b89329eb3573416b8f588ecf54bc3b345e58bca57e2b19c77f02b658cc61584352556085c10c835eac671a04342877f087257fc955821706bd07be0f782d705ba28eab14c4d3011258a4039563189e21b122dcce8b0b7158be2f585ef0d1158962699624ac5b076c2a7562b8b5e4982b14c103276a11e2b13c35b06b2055c11e56258cce01cab11c1e7020d58860f38104ac371dec3bf82f32c360d7ab0fc4e70a9d58760f08148a53705b41e6929aa49f1e1c3c280ff0152067c053924eac3707841df56198c861982b0bc08904e9585610b821906b1584e3bd87732c254e0e21d8474906b4e0c1ea816d1069584e3ab96118c86198ab07c38b2aad53b634194ecac1b005401180b2ac1713aca7d560988d609dab00c22d2c01581e9768476ac0b10e421a854aac07022413b560182b60d7c42b95ff843210e436185f6abf7068405955f790ae0e6aaf8c3930e1157be232806906bd57562328474ab8b085ca9f42e985d21b12ae1c4e70a9557060278662ab3f17dca85c4e710ad0996a8582651e3142a6854959ea4bb49741618c3cab7b03540f64c07980e0b5415f8a4e980f2eec1618a388d9f1b3c3668c06ab4356542c9501186f23262621c5512022152a5decbbd05820afc5f34bbd98860b4c5de55999a821b3c64d53df8ace306a991c5671a8142a614c90a8a2571b4c64c50a9a2560a0485450eb8d9a1b2c5e34b4b8e264c8c9ef471995be0b04588404fa1d6013c33e8b4b2b3250fc039860f263e1c62accc7730e32555c875804f0cfa56641c5808929dd56660278b4b175655d615f8ace96971dcc3bf8705169553be08194ef2ace55660068017040a02ca5a5cb4b21d61c64027867d2ab255d4a0fd599057e507aacccc3d05a62edaaaccb4b21d61c6402795592aeb01cc307931eaab3013c33e8567274953c638a83aa96971dcc3bf8705009e1c6487594f116960afc3b99557041219f4aba8bf0a9e343aca7887730e32555c02782090cfa5564abac38b0112559e08380c529dd556615f95478ace2fd2a78c04f0cfa159c626543fa87e0b4c15f8adca87f2b1c1608acca83f0b045f053a5a74a0b4c15f8c40a74b2eec1608be4a14f0e041c38bc29def09741228ef6a047408c853531f811211e2875c71909a6013a853d0a7048a43aa988d3532621408e12e825120453e26134824f04b6409a7b1d52d095b3d8c25647199f121c64027867d25cf29c41608a44a4bb29dc7f6c2c114953e6e50182c114153e2638c804f0cfa3afe16c82c3186938262d9933a957f2a142b38a0c8e331c64ae08abf15122afc5068abf0ace2a12622c5c311ed306662484bd18892afe161804f157e2eae33e8ade957f2afc161804f169719f46244abf8e32013c2b382c30cfa5704626492f825624ba55bc01f00320352521cab7157e0b4c15f8a42957f2adc51482c114592ade16a82d905862eb2556c15b06bd1c66027867d0e320b5415f8a448e3319f438c492f87ce065a496c92d05aa0afc51e492d94560b0c5d54719945e0b0c5d74717977a0b0c51d462d8ace28020b2c7990d9a2d6a027c165009e2caa15ac2d700f70b14563404f809e2d2c55695c10ee6090c0b2860f0bc617842fc8c192aae0824044838b084e09c4aa39559044255d415a955d09461994ab3929507da1d4c5968af30f2e0f0416e877b0cd63fbc707862d1c122b044978ab5125a2adc2e084030dc223dca1f8abf104e164445a956b0e321c5c01587f30f7e01ea704c6fb1f9a04c4099807b0f8a214c2219097050244a260cc2dd02ca2832511c3e314452d6e2d2890107ce507a556c16505ae2b3a512c2d705ba2802511c6cd263d1d9e5128b5a83df306416a8aac82cb05945a581ef217657047f641ef82ca2d2c0f787671eb25704173476783de34e43b9877f0e0a1d9a479c4bd17f51d9e5a5816511e61a1c0f7840f0ee656942b38cc1029a1d9c40cd2fb252a081c1e08e088ecf354455585c1174e04ac1f180d901461f6c6728d6d07da02c426a8f8883df05945a588192b8207bc16e958083df013c5a586871032570447981650c9a1dcc0f7842707823afc16e8a8f154e298c2e387970dc2288c3b34a9b852e3e6a511c7730cd6487c94a8a6b15521c54a2486cd2b891d9e75f8165009e2d2c40c95c105ba2a9c54785c711e6298c3b981ef24ca0d84213860f0f0e1e14335877f144607c40958a9b0aca2a4c3b38aa109ca036c29b81e701ba010c92e47678dc21e5c1e0816f11ee29ac1f68aa90b3e1d9c0c94ebf96962064ae081651d7e159c6a84ebf809e2d2c7a488f302ca2d2c40c95c10ee607bc16e842703fa178c3c3878525ce079cab3925d010e) (q (ReplayFast.packedGroup 6 0x9c413b931f0152078c0f382171f1a10cca188bd3027613bc0924a1da52a0b0415f8bda890710e42414a1591e225fc45880d9009e27ec504c4d30cf61dcc044810304e253bcb06821717a6542cb0349ffa236420c141903a93f7159ca0f497f916225fa4fac1e3077d25fe43782c10fdf159c3f74949843226fcadf89a490df03644378c4c925f076cb10491f8cee23c4027962491e323c448f82c31419247e06c88f114060b745d58aea92133e6c16182d915b923c606c8909116223c448f4929a43a50f248fc0d9121222c406c8c4c921323dc48488f72b060b6461e856711ed242616182c1200d23de47b8a4f05b2310247bc2c3058229ea478c2c3151122d6b0788f68297052c1af48b1916203644378567116a1dccaab820911e20e6447bc08909a6559a478c773057e583c5f848b585862a12458c56710da34e2454c599192521ce7d082871f6d21be06c87e290db03641628c4d01b20b143f1c5671891036606c87e290d70b64543433b809e584206cc0d906760b6c67747ef8aca33f219dc0d91652036433e833b0fde35a240cc05d02b91fbe06c833b0fde2064ae280c70ee64bec64c820724ca0d8490f929505ae19ac60989f51ad6338479187910e2a32fc9e48d630112493a40cc2dd154d1fbe40c833b19320b5c06c8c13174604ac33e804f2c221dcc1048427018e02240e1955d0fdd206616e8a8906770cec3f1c0d90cfa34e224dc65519350cee3cb82d701b219f4340804f0ef61e143b9877f0676031c1049557084e126c94a921f2c321f8c1cc808924d6070c25180a92aba029c0db819f021254fc47191f50fde08bc65c8c950782571406386870cd604bc40c886b0be6493c014811b0abe058466f82eb1e2921ae9558439086614e240cccbd1a8633746ab86e10b8e23da3f1c6850ee6583c3f181c3262e11ac2af93cf1811126e3b9833b0412109c1e09557018e1e5c06c867d0d0e013c24d83990112070c050955d2c2220641f6953f04421fbc4358c7116d631f4a0b81f102da20a4a7387e70b2a0652435c66b025604bc5bc8b71172a2e5c37085c711ee539c2d78b9e9033013c044867d2c22042464a81c30d0249ac25187730412109c1e087970d0e1dec335827104421fbc0958ba516e22e5436684030dc2505c2e38825104e236445a87470e2616544718b9e89370cec06c87732c1e0b5c5f8433b81b20b7454240d981b20cec24d45d18ab62d1224dc67d16550d06a098f848677159c06c867d1a7d03661a08b2d05b603641a08cf281b30d0416b80d90d0e0cec25c84bb24d602245fe433b8ee60364aab83610412109c1a08c9903fa1e7406389090cfa013c24d83990112070caae96110ba24a541f6953f04421fbc0958b7316f6053417594e70676165445847efab661f6e14c82811f95174634080d90ee6555c484834109360e64044926b0386128c0508209084e326406385f50be617443ed924f28111f6e1e081fd0ef62ea42b1865528162e645d084eb2b4117460fe892f2645126e3b982d72c1e158c2ae8c052a1630321a0c2db0ace2c442b3849b01b2242433e804f0ee60824aab8399084e0d8404483c124d6070c25c80a12c22174494a953f04422c0455c86e10f3a0d042ca94e6868307dc2ea88a9114e209c3f08341039a537a2e8c681011249ac0e184a3014212e43b98209084e0f04aab83610f3a031c2fa85f30b821dec335877f0ba21b843ed85610ab61fbc90f924f036e2c3ca6488e311ee2d023f7c6e101121e74a018ab3158a2aec55e86cd0caa1d1c27388f10a9e09c4413814b26d11f6e37083c10f3a062c0fb94030baa22a445388270fc206540e69377068117465778b0b14462ad4927855b160515e62d8960a89370b6c16b80d912121a04342804f0efe159c24d8acd2c02156c58a449b8ee6583c2b0855b15a2542c56940d98cfa1a1c3b9849b0af21744ad595f91aa249942118f23040e2e9c55580a316a233040a683c1040256ac2e0955f193204ac49780d91ada0fb467245d18af2126c484867d0ee61dfc2b38a1905b22c6c93281db0ab6566cb0f8b448af3126c48487730efe0b742bc953d24ca076c50d8563152e587c54f457985ba0b6c24d89090d0e1dec3b9866b0af2159c5058a07141e499421184bb03b2081c4ff8a0507821b843ce85c1144628741f68a0911ee158450a8a1109d616bc2c7457992923c8c48f449b8b8219f4343804f0ee60d84494849b0af256ac6a88aab19822d440a68c990ba22e9c1f1812b01b21f6c6728d6d07da584a2e8c40f103115e624d867d2b121e6424d89291212170433e86870cd61dfc1008567160e2cdc20186e1097a02fc2ad959b168a570c273844f0a9e127c9e9814b03c221cc43785950fde1db493085791691126e49489090cfa1a1c3bd87730cd61dfc16e879d0ba254f46a88a1b1522299cac081fd153e158c54b84e72b86153c22781e103b6109c24d85d50b2a4984551942b0b362abc94a8a2689370f0445288a7105a21ac46c849b08f6164c551925719aa29bc1f68aae8ba30b7416d925f0f3a0b74494836112121a1c3b9866b0efe159c5028a07141e12ec2b0855b1422284c27395c30a9e113c0a581e103b6109c1e0897f13f607240fb85d1093e27fc436929511b22874366940e93f717542ca9261142a50ac2cd8a1d252a27fa4bfc77b0efe) (ReplayFast.packedGroup 6 0xe141c48b1097fb2ff469c542ba8d234d290bc6ff0e02467a683c383165927a607c8072916322c44f4894a916322c44a2855f13c522c62b388b085270a4c6835215a42a4b1c90b828b1ef1506612590d0a1f743ec28d851d1fc54d0e7f0919d227e4c0c8d04293a3f20a4a806c649091d0a4e1498f3b051a3d6a149c2a505253ff681193429813304c604855f15a937ee6fd8ffd0a3a140c8064b3d967a3562a0bd197233644ec9818fdca827017c8e2540983c2163a9ebc89f10994f4e306944ea79333a41ee8b86a75b3cc414790148db7182401e852725fa1b6a9c0cf7704963d3a995d32b22c54aa69548bf2a6d34da47f185211fa94da6292852322e94d0e829918b04964332995d04b04964322991c4d30205355606380fe99d72c442ae8cea967b355459e8b458aaa2d126aac5631aa93ede3ce932b0d393bde77b8fb695b34c8c56c855b15a54c8e2b395fc91a7234c66e4c0b8aba302a98fc55918114c76602856718014c1630080551c454bce5678bdb06da2f52963d215051a485a149c293054e40ca95dcf0f04c6416a954cbf109762fa2947c621094e1a22930d34311a7234c660525f8126521a92bc5070a3247c2805c51f0a2e14148054f4d85420a247a6524fa5e637d20c7cf351f46063c82b52338c1e58423dcc0590f7148766918d21097634528ffc2ad22353bde7c48ef72b5d47de30490b8a3eb2fb42ae8acea3af24c44ba855d12ed3bbe56790a717e9097e12f8eeea39b00bc0b092ba8c0b18142ff90b68c0f1804303860d23d14716311823ca367092c9c451a7a51e182c3069174a237095ca684f1584923c52881c6b70db143ee8ba851f1fa94386023852b26153ede8048f0d1f6e3b6a804d009263a405a804c2630492433a803cf0d04c23b6a7ebd04f288e41327e5cfd71fba3f546fe8fda87ef00441fb4fb784c6092c7774f1d8d6a1b6277acfb71e3a3b841258ef49f6f3edc844825720393ede124826321c12ec61608bb09f373c3c76d828d1df13e568c6828d21f93e2e8809163051241627c2c09701653c560298e23806248cc10f4abd84322af26ebc03d0a4e4b4a5bcc6c316f135ae303821e968f2d1c14c8f95052e2d1a687d053054a3dca686cd0f1a19359e82c9101051a46726abd0f9051a4132689d04f051a43ea687d1f722060a2482d4d0da1ee4594146904a9a130e1c5944d018b36347a589d1cd054a41da419c83310224df23f7cd010fde2c4a683cf8b22420a2c8454ce587a2330a671c013004202ca670c1fb128933763cf841a96272c4c58c4ccb9eee1bf47bd427d821a09f2660c79f0d392c4e2b08b12997f076c0f38100997b10d4219847498fb048c29b4c6981b616ea576c18115d9319e31095e4981b3034a80440188021b841b482eb11f620ac41b8c63aa0207360e683ac98c316bc3aa4c5f8ace33ba620c563152d30ee25e8b20845701641154c0d9c462092494c92927012ff62b38b2a879b0f341e78b828fb31f644614bab84ee0d241384ba9864640225d2d49f19fe0b3462c4ba1974229ca5d1d1c50df647225d0ca95059e291a5cfc56716411cf646c873c957b2af401447858f0e1e14574930504812e562b38a04970336e48594b7d88b24f3a5bdc55f14912de609184fa96e72dcc5bc8a7b0702282a5bcc37906f6286a5b9cc9914aa0e1c5024a758f264f4a51eca7514792a766eb82e505a2308253aca5f059e2952524ca9d14ea2922525cb7314952a7654e82d1059a341a5b9cb7905ca2dca54ecc3b05ca3182525ca4b154929d653a82cf15392de668682cd18c92d265a48b791a260b346344b79a3fe4b1a5a4cb4915552dc65b894af14160b3c5014b7385a230f25b8cb1b14320b345754b6b89fa14da525ca4b059e29da5a4d1ff14f52d069e78396966f159c2af8c5e963b0464298406d88ba01b2587d26503b60d72585c58b03112b963c387850efe0d7c0f6958f157b1e1c3c2811b2bc50f565c08ccb07aa344255dd3d71a812ace8d9830b2155289684191a7062647622e8d585144a17445a64a258ace157c6b04a239566289451185d1157528965598a251ace2af2559cab314462aec2ad8b15059e2b92511c5670abe288a559ca25157a15745594b038c421192349d1d70d264752576caed0b251e6e06484b08f331e643cd8d0c95db164427685bc95d3019c4364add89d2153a562c1db2ab52af65a88b1d059e2bb255dcb4d16320b3c57443d9ac0a50621e1c3c307b20f6c5be4ab583b6588a1e3c3c719c62de41f38c7c9567318c1678d089447288c62f4aa3a552188423a4a9f99e233bc25d8ce6952307dc0cb45f38c0a550a277c77b0efe17cc36284ef005121b63c3877b0f0a1dcc4364a6f8c92124a512cd691a1e0b3c6334a239ac20b3c6824a158f0e1e14504c097012a07b24bfd509145d250694a80b0923f003400780d491e3047c1d882f8916b025cafd486da592090238cc1990165036643680d90e322b7c1628b2a8e33036443687192aea2b7a458c55b12811c6606c886d0e321dcc06c88f1041222d2437c1d9275921b648f886f058221b4678891f10da22c469f491f941225fc43782c1123e4a546794a0992fe21bc15f8bf5142a23c406c804f1411287633b8666942b25fc43782bf11e258a45fa497f90de247c50a88f112fe287494a8205009e134c0448103020e))))) (q (q (q (ReplayFast.packedGroup 6 0x75643b8862828f075430784b900e6051a2d5c67b0f521a9a2b7c7a92b09051e7198e110df607540a386910b8e171425c8d2d1a3234fc225d5492b05051e0a3860f0bf2382c72d869704ba1bec225863908ff224445f444b854e145c282851f1d723acc8708dd0854f17142e08e00828f183c0a386910d2e396a0a3c1470c1e17e42e385c1098621d443e9247118251bc1538e0b1d3211a46c082632a490a9e2e385c1098621d4923946f10f62284448818b054e112c23f42a78b8a17042d582a51be611a46b986fb0ade0a9c0b08deb036a36aa2d5cd891ad60c941948d95036a3612225c5c30b820a942258da088ff170c2e08e0b1c06112e39b85aa828f183c2e385c1028e382c34884c310ea21ec923889128de37cc22585c50b82111c2348d730df615bc2b481610a0a36ac9858dfe828f183c2fc95271b4a1a442238147009601146c28d6f0652098c23f9468a98717142e0888b1c01051e6d28691028e35aea618d6f0062098c23f8d6a828f0ca40a38d84a98711a46cd8d918c3251bc37d92472985051e1898147022e3642a93c60f052e0a9472d54a989fe14a426e8eb29c6707543078ebb0b8212e472b80730d2a34e2262c2a31ce111fea9387f684f738cc26441d5ab860754708827b08fe39c46f782951c8d11fe3a98def0b8e170423f8e7d0cca1a2c2618875110213146cc82971c8d13162f084c488ff37bc23f8e8884c30984a54427bab86075470885c70b823a3413d960b10ea58a4261560b8bc249244408e5f1cfa1316a3696331d0509ee0ea8d9903aa3a3470885c10b8e582c26288752492397c73e887b1122570c2f18e890b8a170437d856909fe147c2828dbf04f63a0ab05c1d52c6d570e0ea8e8903aa384474285c70b8a170437d85170ad2223c43c84c31c671a5c723447f9c8e171c2e185c10d2e130c43a887d2492230423f85d9296d23b60c580b091a30ca4a34484d909e10f20eace1103aa17e43b5c5c50b82146c37d843d260e15a2240c5c70b86584a0eace1103aa17e46bf84811d6e148442680e51cad12062fc8033264a3ac42f185c50b82120434c8dcf0a4e110c3b2c84f112238ea240c5c70b8617042bf8e9f11da2124425924910ee397c24084c509863aec04880d70d16368c05885b30cc9075670885f903aa146c2e385c1087a212c43b84c30d2a395a34cc52b25a915ae2e185c10ad50756703960b2b86381c037876b039607543b282dd0d3223443e780e7051638ca992c50f08864c9426ec5c30b8a1ad426e484d8b8e1704262884d087958ce35a85c30b8a58cab1bc0e31c8d58d604c8028ac67141426e56298d2a391a2b5c7370b4d137e2e285c102c2141c2b584df2c4b220444556239122216ab10c0950132200a72fc5c70b8618f423f4e3b82c215aa708ce5f1c220a0471d546f8b8e1714a37561f912215aab09c0910901137e2e185c5021e137ab07d2491139583608c80289c63170c2e08d32913f015422948858b8e170c2e08883110a21dc44f84c31c62169ab05c5c70b8250bc42684c4ab87171c2e095c2ac0f1e9c2114feb84063faab00d56301b21af2afec40b0dd61e2aafdc67d07a957e602786ae9807300c14b82811ec948060098021015d418e90082409fd3418c19483131fd13dfe7a283131efd57963788550abc710e427492eaa0c73eac18a9062a2571af417d40cf85721d74067823e8d971b2c89555dfab9a124a35dc6bf0d761e2aae9cd27191e1b3469255d19bea5736065875cab8750bc261884d90f221320cac1f307d2028c0ca55b38e460efaad8c3df243556be09d813d25d54b6e06092daab5719d411188feab431b9c37285f6ab3b1da439f559b8f524bd4372870681db07fc076558f8dea5422ac2c6e90e09560e374958188b24adc0f384b481db4d0407655758f56555aab3c77929c9513e82b95651f453cde3d18754983711649fa4be39e560c5479b4bb98cf613449ce4bad837602841124ba58dd21542514ca29177228dc1668be29743466c28a9174953b2e945d047e98fd2513c1308255202d28f6312878a8d9f1b3c60d4a2d953a28f2514ca2d05ca0b3c5144a2d975a0b44516555da88600a4975805f0579306e64c8c050da6306a86ec24504b24372aadc217057955460ff9260aa870c447fb54a183fe486aa2fc5c7080a19d4a2f82b299ff528416c8cfea94352845394cc7998e0f5c1e28c7a998f331c64154a185b62a5267fd5d319fd4d2e9a580eea88f4da48b7919b0a4e3f72a22c5df2941303625f94448fd34544a239048867f07cc1f480a30fd1071e0e381c51819073641f883b104e20b40e6833eaa7b16d4003552f8ef61dbc354550982b64f3c42b86492b39541e3b794ef8ef21c12a6fc39d06b14d6e9be93911072204a940d28127e110563cf935b08290f563d486ae878f0f1c1ea54d79eee0a2c88054d1805e541a3c0c60b0f010ebe10183ae98eb0b1463a5215895a4852a57c6a3246518163068604a1c306cc870549f8dda587a3ccc7970f311f061ba87c0a90f1bb4ae1536f8cea4dba5a7c033169d51a601894d68af31c942bc4e098e4238229f7c6f52bbd192631495b0894719242514cbd87de4fba2bbc5c30aed04de0878136954732f4551544fa19e091c82c54478496431aa1ecbfd1a7d3bbe8a98d079ed20a9482443859dde0e146838cf2870b) (ReplayFast.packedGroup 6 0x1d740f68685214122fe1f29240911b0f3c09a4247848e0924781425f84be431a442c38d0dd61c32365d5d30d965662441c93f127a00a243fc87f20222cb243fc37b070e2bca43ec647092920d65888caf06ce3202418d5e703d91f1e2f885e70ccd02963e380a4905b0f7c1e28cd690473fa48d683112001207e2ff91f68fb32d0c5918d1d0abe34923dcc5f10bce197a3a0c85724411c0e9e7864927dd1b163d4838f0e191a365e986a88b1f39142c782831c51163e737858f1c8a0a14714458f8812101c6cb8e1f04490eae0fd81ff142d0cf6109808f0f5d0cbe10887b8865b14fc70c41d38c1631b478e41cd808e52b20e3c79505b61954ace8414829f183ca31413586d20bac38a878f0d9a163c40f88eb065a1cfc09a8831051a0eaa09ac6cd0e2a1e3c17583690b1e23ac39f864d0e821b8447087030bf6207c197832d007607340e388ef104e0cf43e095010496186c0e9814f080219ac3468135163216fc5a641358a32169409a87d90c6516fe3d686a8838f0da417581c68b1f208c4168c628b1332f40bd92b3037a011c9d444f18dd2152a275cec91d9a0c4c76144df97a61aba0c0c18503011226020963488b72f4c1ea4451a48e114221cc209084110de2728d20886707749d342e98dd24ada13dc46f28b611da0e5c7730ee256020a3c27b1c2210cc45f84331abe38c40a38e110b8a170425c843909be10d422c845d08b6278c6a987250a6214dc46285950b5e16c40938d651736072c244848b0bee0ba436295a10b1e358a174c5c10b8a278c08b8029008610da0e5c5c50b82278c0e587291006337c3bf94ed05d220d226fc4b9086611ba21cc4331abe38c40a385bf0b8a170425c84391b2a11c427889e31aa613b427594ed095e12d424585890afe07740f593b30a7510ce6af8e31028e17142e084b90866364426f887d08b211744f18d5309da13ac224802929da122c066880290fb10cc2e285c109e2278c6a984ed09d6112429494ed10fe12d4245888489e313c427289e11a59137e25c8d5f028e09ec7188d911c22220c26f458f8d9a329a26fc4330b8a170423b8d7f1d62137c22c845d08b6373c4f18d530e4a14bc025887d0b1e122c0c048838b8e17142e0846927ea3a5c75884dd110648f44468451246a15a43098e1d0dfe4d4c1368e6a9b2338440a3827b1b2138ae28f8dce9b3b012c98a4d918a2e147c75b931b1b9d06060c0802891b7145c46d4d6b801e52aa6afc5c70b82345a696d4ed095e12d424481e72bca17da462c1e30956164a45fc51b1d1121fe25784b10ef64ef243ec58b0b1a1dec9df4729830e4daa392c7250e5217da43dc67b100521e606484b48cb3182499244c9813a1252261c013004a0502226c7a50d5909ee708827b09921a442fe8147097219646968879098621f46c88e791d2214a4226804508ed130e34885c70b82130c43d88a10a2e15aa43ec5fd1b223a5243cc6591c221324462887910fe21f243cc5171cb51966708827b09921a442e385c50b82196446288bf10fa1bec28b84c310f215a2462c5c50b823a0c37d85051c0215a245fc65910ff051c708887f0a3e141498d8dc890ff384437d827b0d2217f40a382a7111622444468881117e235c26e86310bb64c6c36b8dc9065237fa43ecead0a0a21fa32cce1104f6132434885fd0b8e170437d84c310f621dc43e8891118a230415386310a2e176432c87391c5611a46af8d7d1ad6380a6afce110bfa09ec34885c70b82130c43b88c50df621f446086310bb21324696887b1122196439c8e2b054e13fc0a391fd1abe37dc1528d9c9abf170c2e2857f1abe34a2715c2a70a3e145c27f8e851b7e55947384d4b8a2e3a12444d46f1af1221606880288ed7171c2e285c11a9509ee13d876b1112051c7088045262a11a427f88851c5638cc2948e5ba986491c440946f09ba3a4a719c88f1d2938ae2e185c10b2a14d469985c50b8213946954885828e011498a84ff08d2384498d852d10fe38c4715888509ba3a4c447d46f2c460a9a43cc879111d38ae32286470b1521fe43f8eac9c03589426e48899b2a22226f5c51f1ae136562e285c11a56357e2e385c108b2345a46dc51f1b95222625c84768ed7222475c827b1c2217142e086fb0a2e15a4445924728de3a643b584691b011dae70885c50b82222475c85170df615a413d888b110213747598147112a1ff4923946f1d321dac2968dd111a2382a3b5d31508d200ac0258e0b1b021dac6e8488984f6051c70885c50b824c6c6e886fb0a3e15a44458895248e22043fe946f29523a6498a84690056382c6c0876b84c60ca4473427b8ed609ea43fc4dd11062234153448180721204430844090eb222446d476b9c2213262fe876a84f73a3413d8d991c8e0a5c6f7427b828e384425c827b0cc6199c3d284c92522171c2e185c124ce38246a644c98d16171c2e080b101ae132443a887f24921ff471584871cfa4cc402080471aee37bc4688dbe890f171c2e180930c82121a13dc5c70b86170431d86471cfa38ac049848710c648f443b946f1cf2357c05880d704f5357e6af8e091b29357e2e385c30b8a17046af84591a9936562e385c10cca1a2c2614d858bd2198a6b9ce5f2c1e15aa6b5c2630d22171c2e084c310fe21dc43e87fd118a2304a3486390c661b342ec86589a5b171c2e08e5f0986)) (q (ReplayFast.packedGroup 6 0xd9c6434b518ac63582575c31d0a3a3fc2555c4e90c0d1a5610b802516dd181e0aa8e6e8c0b1ba456e448d819a1232173c6070c0a4a0a0cbc70b05ce2d9423580730d2a581c9578aeb16a22aac64c8d6d07ca065a5a8cc5116a12baeab482950d251a56173826f16ca11ac039846915d655a49078cb30e021a5416282dd0532557c8f6822d2b8e3c7234ad1e10d2a47a2659cd5f0ae22e9e14c82971f312bae1738b6508d601cc57595c91e464c9cad28d5120ea0a648e34aeb80c20b9c1378629250e3a040438b6508d6101c0398469086a2d446288aeb040e09fc2e883410ae206dc299854709d23f9a5a8c0731549065e1738b6508d601cc6288b5119322e9c6b48d6d03f204ac05181971aa211642e84c5181b209bc0398aeb06821f7c04a809929fe31448544aebab4a08b461482c307022baa639d4ff0fbd0b9e5b280611966488417389338f562212173c46b00e62d9463980411c1a24cc17395bb06810b9e1a0837d05cd3836021846b2ad2483c8028259063a058c5644b658112555c3b887730f562d9499f864896cb022406b846b00e609345b78df12ad2483c56c81550a9e0464802831d02c62d926f8c089179f35747064b7b96922dec5b84b1b95f60d8c58d42df85be2f3a6afd005241e058c6af4693a3ba1a4a604cc0b18212b6656c8c089bab2fc4aa38ace9b1f1ba437a839899672dbc008808a98e701840454c658f4e363a583d1bf0a0a470a40bcc73160e0de46594507a002145c7ff429f96de09342348817053e141c6ea94148a0f0a7c6328441007a141c01e84ff0a06146c6f881191f7138360448ad69be33ec470d8f428a0f140c28a90ad02323eca14fd095053e3cf428390910a324b3408c8faa8a0f37c42c7801f053a41f446f8e0d036e3eac3ef850701e204848474dd5853e212c81488bb2ac1205e126846918ca10f440b4c65909622ec31986390c361bec8154b6f849a31946ea85ff203e1a5c8108299204610f41268c651baa407c81085ff05321a5c28a8b6f204a0004156903e96df375428d902105320a7c7a58dd50a3a13fc8108299050e2dbc7d05023909622ec14386330c364052810cc65203e1a5c6ea85ff049a40848149043055a0002810cc65203e1a5c6ea85ff049a50bc42588bb050218cc30d90c2a03f11ac8544f478c4a1ba42324dd588d2375489384691baa0a0484a4dd588d20a6440b4c65ab6a0a64140912e98a30b0c63284bd1696200c6284b4baafa0362126c24d1baa3d1c12295a916953e7e73783989e8f37541268b4b0532409a6eac24d1696094412e828720292d2e5a5825104ba40a25a5d0b7048a43ba576d2fd0db121de375835e849b11a4126901f0a3621dc1288245217121de815825d21e11cee3d48631aa921aba242caed0b750936121846b00c210d4811909f090a093412890770c62010482082ad0e760b4c984808b10ee1d4c0db86652662260cab59461186a1344232841f0b7657e4392936490ef42c42e78c488e77121484f825120820a0c8444631890a094484f85d39e8e0a1482044cb809e5862242d09f08d2407c23590230486018421a90270bfe1a5c21e884f1096232445d8485203a40ac37d86310bb61b5c36a830f064e1cec80c8f9f204a086402181170116528ca18820503660412242d09f202a0f04234901f204e17fc21e884b10ee22ec42788c91092492423590230d2e37540a3864d20561bec318861505aa0a1426384cb1e62125c2e985cf293a408404986fb0c6217642ed8617090a2d2c36a509f84ba091414090c0a03f427c80f82512125427e12e824521c94086810825d048a43a2810d09f04a2408261fc2511e8d29e621a845f2b3d23e647c8c3f05920b1c53c4c3f949a0b7c61f5325a9fe02ba552d589154913d621a845f02aa13d2959c5ff000113d62a784f50bed4a4601c85ff0c365482920c62d146941de86e901b04a241da8fcc07301b24e7433350dd84ba43728fbd4ff016546b683b86fb20f546ae3b8877f0d5d04de2838136891b12344014ff18c1a529278ec6952ad2506c9e94b959e3a2e540308629250e48843248217080e11ac21a808504124c5c06391ab25da3fc43a051ab88b253227f8c15b02423f9e50480289e3b565c171856715913b3692191389d9319ec581470d8dd21c32756c7a32ace1d5a741d18f0a3645aa738c0c705791346064867b09a2200a737c6e90a9d39ae0fb859b0ba9396e1e08e5b052a547a72dd1f920b60a847bc4aad8dea2ab2722d14106223f8a411c823212d38ce22c84cf10f1136e02a8431248e1ebc26d8e188e831d049764e29801e022a2c2c64b0b0a1252248d3270921387eb0f885a9c3b026c25284909b2f15fc27d4d9186260c941948fe69acb35941888323235535967fd830b1fe12dd60ff83dd01464d2a3f5c14d0fd61f02167c36d059e234a5b2ca0501122b221e6cb6507860f345ba4d638812101c70f4d5f85ba286a2e5c5cb2725354e35e83009a5b13fc0a1944699bf0b9425f926099af14eca81853687630ec41804cafa1ea44cc1d09142839308140de40ef80865832074c0e9039203ba636c5190a2e3f8a631cb29181b4e2c5904899817e30321aec39d06b915f62ea88990af92e6e16180bd01d52d0e3d6842293c30c5482e493f8f5a555a477c7a704120fb421348e18cfa4dfa462c0c72a7e) (q (ReplayFast.packedGroup 6 0x466c189905698ff1eb49804c699f2e3c9406f919a98a307840ed81bc98831ba4b024c3f8cf612ba60bd3a126e64df23d8c0d30f61304690692fa9817177c2f5868c981348849e2496792ce28d25fdc2d505a629c25efc3e107990f0e1e683c318fd2ed68e490ab062e4762186c30d064a3592186c30d1f720c3c7d2430d861a0c9c8374ba7a6063ea22c3c78b0b0e2afa5cac74f0e921e2a5bdcc690b792dc6104842896934224128901c959b12846fa4abf8d7613ea555c7a528c12a961cc955694bf1d2ca304a2d83ee166c77449fba6ca16ea4b7c5a503ee4d3a470d0dd2b9e41da411c5810e5d18c63188245187d18c67a8825d1e6101ee7f48822800301ec00087a908d618c2000c00100a2000452f807b08d6018494a90bb010a0824a72877f1e8e032440193310209000603d8a5f000201849e286819e8e539215ac5631469093632186450f1501ee03d82b5000209346f888e080f7238400086ab08d61a044b7807b009e4dfc4fd943e8d030004126843592fa25dc2b3893080f7238400086ab08d601ec497824d12de1a0456a843515b21594600949f17a64dfca0f468192de238400086ab08d601ec497824d086a28b456c8681293e2f4c9bf943e945b159c4b7c001049a2fd2470c2b500020934235874101b24dfc470924112de159c4b3496f85b22b324b3c2d917c1238651c8c0711c22aaa27ac96f121a0b344b344b3941256f203dc07b000203c427a84b30c4b507c9d28567287d12ce06c82b500020934235937f0e810b7e949928b0cc90ad600084b305be0ad227ac0d905790ad6000824d056a0b145168567177512ce000824d17ea000412682dd24810b7e06c8e70800311ac312864909664e7c57f82df08d61924259939f00c21894045801125c600043149287244251d423487a7110a2a94aed84f4954b1e9c1a1960108451d066ae8ad689eb09fc50a85d10dea13d43c542df88d61924259939f2442189416f87a7110a32645d38b948967018431292e300022d2431492870c921934235846914be238433e86af0f521dc45528adb0ebe12cc3a0854701b62afc16c82d516e22f0a55fcabf14f52dc616c82d517ce0f945b84aa588d6192452f867d0d5e1ea434586251549297e332800085bf2dec64382df14bd2e565ca8caa974f2e5452e82e317992dee5bd8a5505c62f0a5bdc2e105ca28aa5b8cbdd17be2b345f38be1097a575a5b7c2d917b52d2603086251c512c7e955875c95b7191c66b4aa5954a1922555c2d505b22f92552c27f11c21fbc5558aa505a61a0451a4aab85b21fba53dca7b05a628e2552cb2d18822a9a340c5610d012a766888b1f0aba342a525d55714931dcc99f4a37a73208140f68105014e48a250ac7490a75239637594328c4b022431288e491e7174416b8ad891cb19243858b1a91bf5394332486b8c864cfa34acad51826159460046938d02158c2b08b2c8d032b442b38c048c4b0224910834b0c924cfc27ac7730e0a036214fd3df15b5065e3af874080f70184472400188d642a403d932700f60a7c06384f50c52065c000956f010a1a5403084350c4a00a499f84ad01ee2852312c00100f60a7c06384f50e824bb40308629250e1034235807309d2048410480f723e61a5cadc93c089eb01ec34a806116de4f1415e877f16061a0402784f4853f000403088e508d601cc0008aff032e47cc34b829f0c52534c1c685e50ba22a9422c82d50c0b2fec25e8c10853f01ec2358073049a4f1460888f3146d00060cb846b011209b45b78dcd168e01ec0cb826d278a18941c8846b00e602246a8846916de181412182ab05ce47cc552829f01c60002312c46b032e02241368b6f0c0a01cc312400185323e440008f528c4b21ac6784605aad237345d3407b832e1a54235807300c218941268b6f0022007c3029569058a0b745d382950d26237c03d80892ae2280c3ef84070722292c72c407b80f628b61628bb680f701ec16282b5177615742b18bb515562eca03dc56700f518160cb8625049a11ac0398a49182211ac03981970c4a09345248ad71816065c312824d08d601cc5248a2d16de055454e8c170c0a4f0254ec6f9073129260cb846b00e602245248b71072250f2525c43508b203549394a49832e29241c8846b00e6022484d4a4988d601cc0448b7b032e18945b78a49149605542b385631692181454e4b7b8112065c235807316f60e44a594b7b8a7a11ac6594a2d832e18945b7846b00e62f3c516808907160e3c5bd4a2d832e18945b7824d08d601cc5164bcf955a2d960918856945b2b5c0a98a2d0246215c6044a2d86be2ab437595448c4b09b4324419788d601cc0cb870b0c4a02245b28b71169228b41c0920f29652d96312826f045a1c2c0cb8afd16ca18940448dcd06812d96312826f045a021c38581970d2a018421a802901b253fc57e83408c4b11ac31286490e16065c0398aff1637036499f46258c4a1c2c0cb846b00c209345b793ef0022022c03988fd241e2f3a312c70b032e1a54235807300c210d458d824d16de09bc008801f16ca4dc43128465278a01425b2c07311fa483caa24b1b96361c2c235807316ca3144385825908d655a4659c0730ba12d963858ad896371c2c2358073163608b45b28c51a41e17425b2c70b032e2bf258dc0890e16065c235807316f5205e40b8b1b06da) (ReplayFast.packedGroup 6 0x7461ac938f093a254a09ac13503a204d410c830283a3264421187ab074d04d62128401016a10141c887eb0ce61e4409a890f193224d405e86e103f20f3c2bb89850e2a0b440e8876d11f62044415929907461f02168c0b50ce602f40fc82d1080a390cabc4577816a101410c818707720edc423898e879f109434f83e912a104d610c8025002604d41868577027d04d6200842507221fac05a813505a208641e78c1111ea1b348b348f584324f1c4da43cf84320094009813f14521b346c88963129604ac7d441358432009400983cf124e04d436689131452304409f47eb920e1fac47a8924920f264c9c78951093b0fa424e48f5816a02f410c87eb128e27e40fc888d1366061c60883b713da25840b585c30b3e0f9c47a47eb84320094009938f027e0c3424e44258fd610021acc219042e0e2c1ac83570ee2076c21247eb929a1fac4fe856713ed211e388816b0b8655e23f5c3911c51100605a85e70be2545c20086611a19127e1c68f1c8803127420080b50432008410b801318220ee41db80ab0ef20784620835f093e260411189a2893f02d424f83e90446254a34fc2190aef3044200449f84320fa41e9896d1822253a1e7c219121e0f3c1f389131822242a24ec02100264e3c0559026816b260c10b953f0169100e20183cb07c62552201c98507a22542200c401130a0f4c4ca440187ca0f2c4db43a5842e3bda148c79d0ce21a7c9d040b78a82247205ac0b5130641bc77884d4816b260c1d280b52b8a427c20084bd1de2249205ac3a5016a260c05b8219042e5714a21923f056e2434335877b124a078c0ee83bf052250741ffc9070ace249a148c913122a080c16d83c521fa414c1469260816f02d44c18219042e510c91f82b70efe1dec0f193e5077e02dc4bc896d12d60a444b443378cc2485205bc983074a02dca21877f27ca085c15b81dd066e2664a0e89370ace268219bc983074a02dc10c94430ef6085c15b81e3077e48fc19b89c3134a0a444c343378432510c3bd8217056e078c1df81dd247e507419b83a7aafe24d219bc219066e27e414889b4866f08642b3894712720a4617582dd227102de1d282010b82260c837821705220ffc172840327e20e9ca2182b70efe19ac05b93e5066e266a201c983074a0a441ff82e504320e8689c83a121f90ffe1cf840f08023bc484380bf0402085ca2182b70efe19ac3bd81e303ce4f944cf83ff06da251a1ffc7a107fe211c7f588430b2a20e424f849d089e11ec2a8859113ca27b437181510aed0a464c183a50522086410b9443247e0adc3bd89f5136510068378217247e2772148c20120de08641728291266e4fc41d389a9030e27642cd859912b632f44ef43a7908620e43e782e5254653a4037844f08ed0a4683783c120ee26a41d392df05220a8c81d43a7851e0a8481d43a5930641bc4ed80b512ee3bc44f886710b8e086410b95c528860adc491909f0efe1dcc3bd80b703c607749f283bf133a26c420183371382109ca0e83c1128a27cc4c881f90f2e1004175910b074e1faa19bc4030432085c172879f03fe44e487e90cd07460e9419a833725d13bc610b923e816b260c10b923f016926f6ad983f2816b260c83795c5137a02d484f8925097a277205ac2191306510c3bd8217056e078c1df877f27ca57141218013261202d478982e31226244448782eb1de2419a789c219124a26cc4cf89471e26264a4dec9832b8a090c10b801313e2248c171909f261202d249dc9c1127615744de40ed817e03b2789c2eb00ea3c4a84fc98320de42b484f8922a15b260c83784c1097e276a84fc4bb1231426e10184bb1f6d42564e283d31349421e4e183c5136541de10c83b70772078c3bd955a910707fc441506f81a61a1caad503f8bce17c433150298be2179c33192012429330633884bb1981409e9aa8f5b1e773cec14290329eb70a0414b8f5aa04b476c84383132351359610b90c8945308646b2908c830f061c51450239ea21c2c3a3c6eb07251d163a387610e8940861f58e8aa03f0bc41df50059a76346c25d8d3e946728e4519855b14694006064945c918f02649af45d98bb2231a7ffc61b0c02092c31a4fe98c1a4a127d5c03d1f553f9e65084c114b13ece6368fdc9f631b9c315410f807a043c7d5d37508853e6690491669f2f146c28291e28a03145c28a850123c928a610c872d077d23e647c8a289f23072c3584f53840213049c24f518f521c127a6c0a304f23d5212fc24704bd3ce6924925e9e631dec3ac4cdf8ef21d623d9c7b300f131067a693ac8d3b130416e869c960f04ac7d149d58b6a14e24e8c7a72aad229e79c88a6939b43d4824828d22a5229e87a904905163da239ec73d114d220e3388cde804f2c1c28d85032395008e983843e803b0e4413740159e622734013801d004600544418c4113a2159c4ea4f3d8e5216ea798c027003a008c00a89d10aba220a792c6731f6d3bc612d82451de1064e0fa816f03251ffe3ff86d69e3b1bac1ac4e718e1632625efc17b076d0f0e5ef83c29c531eac21146c58dd61b12115c61f045538363bc875696eb0b645ba48e18c9a4b1a3f4c8e10fd137c60da85369adb08042608fb698230fac6084d619b2235926afc1dd0eb935761a5823e9a23081ca0e48f5829a100c47a93e08fcb1f94a714d0b840e0fc495f4cb3a276)))) (q (q (ReplayFast.packedGroup 6 0x39495c94bc9b23152c9e786ed05f92ee604c8049015e183c32386671772198a22ac7f108a91c6604b87189acb499c39446398a564b1231bc04b023214b40a245d78c72175c31b4a3d805e51e2310c621147933869268e3488b70f949584015802a116a58fc015163d28de00a8a369817005460540ef802a03ba244c01509111c9600a87248d1b00543464181802a060226fc01509bd318600a955c98830054ad74c11802a4e6a5f1c01527312f7e00a959a97a70054ad04abd802a2af2041c01501052d6e00a94ec94530054a7c49fd802a50c24fcc015255527d600a93b293db005497a49e5802a2f4a4f0c015244d277e00a928893b3005493649b3802a48a24d1c015244519a600a86688053005401445f7802a17da4c7d58d2b91235646a82811ebd235681d82851e810a4e14992128923124480695cc90bb3ad464c481d9e5a0ca47b242af97c63d2a149c29705323e7210ac08f09fe04d482e851f0a2e513a047c2171dee090c09a80250036004c10a82af0ffe41648168fa320ba17f4045813f01ae062c0d882931e6a023c42e904d0486085c77b80130036022c2f885ed026a009409f81b1034e11b4832846910f23ff440e898e90bb00e40528442903b085c10c8aad026a3bdc0098025027e06c4121801b011611b4497887711611ffe09a8025002627643ff89a3049604fc0d8828b1eed1ffe4ec8217026a009400989b2855f085c3f48243016a086401280130662088c80b90c5217a3eec8698313072604fc60882ae842b268410b8ef7016a086446a82230ffe00ec1258215227a467c176860b103a21744289235088645f423491708fff086482c90472606417210ac03b049644f48cf86b7042a0bb4305855f0ffd235605a8219042e433c86290bd21a61adc086947711aa09e4a9149a1824e08644d08fef049627764f0904693b3085c4e1d101049642f24dbcaad116317d42f385f10bda22c24d9cfbb027e06c41458f4e866f179c2f8833693473e8c1258fde9343086410b899f20560c4486b499f8432085c1949572933719d48d74357816a0aac10c82170bda0d5a4cacfa1260641124c7c99d133612ec4cf435786ae589c0f08779077d262e1cd88fd114d10fe01c843e930f00e47a2425586e2381412a8de4879f1ba47334293879e12e414987c700e521de10c821710ed0f0e28b8f96861b103c1e1424787820c32122c245048d260e3908c6084c318041304963859256aa4b0d5150269255e0bf901e8763047c1d8481f8c1a207a1d5c2030755254e37294e492a3545c05a494faa3202d2246c67f0919051e0a38dc4929b051c726494b828e39fa4a3c1471d5124d60a38ea6924f051c7174925828e37e2483c1471b3d23d60a38eaa908f051c74d482b828e3a923f5c015055602d4975478583ee3ba2277c5f509dd1a7e3c98b5a8c47098c98245778a3e495a24fcf8920111276311878480db0344036441786da105a212d327252d0f3e14984d3079d100e12f90172092094c76d43cf8f8e0cce7ca9052852702d410c8cbd052609e44d342af816a09e44c242938486006c10b8013052640b485e824901163be2149c13507e2086465e8bb9055e0ccc09a83c1016a26c44e089db06ee4df4406880b105e20ec14984130ec24d32199cbb9026a0fc44dc8135078202d49f8883b10164df44e342af826a0f0405a8991130e4a044c54135816a0ccc1e7827921ee02d4157813505824a544dc440182ea4a321e7c219026a4b944d343a78192200a19acf5505123cd2199c2af026a4a541998219026a4b9419a83d713090cd61e28333843204d497289a50796261a159c79d1ea5075e9f892710565052e2e080b5080a086410b87a127e2210c41d81d7029622ca157c219026a4b942018ce3204d05ae05a82c10586245209ac0b5026a09e40b587c70666448209ac2af026a02d44d282c10f8e3432199c16b016a09e4819829906690b4619985a505a10cd63268d0c866725742cc895e85a3167c4f542af855e08641db817b19c50abe813816b82d604d410c83df07d242545ef895682d704d410c89c502d60f141ee89b717be25920b5c0b5026a2714160816b13020abc11189a305a24e544db42af816a04d44e282c11ac905ae05a8219132a05ac4db8279221240cc0fac313224505ae05a8135138a0b0487b833306c204d44e280b5058208641db817b12ca07d42098843030e27bc2e182d1134605ac09a89c512ca07d44ca80b5080a009410b8013129a04fc0a6812b03ae0abc7de4333816a04d44e282c104320ccc13c89b7030e0edc168817b13de05ac4d189650b8607d44ca8363066a210c2094333826a271410c8217217e4424887833313460d644fe838712990cd605a84050432085c1b191a321b2443c19a82af03ad0e8e38887130e2a53f44d743399076202c4218405017a07fc47f833903ad0d6610c8217071e3c720a5c6dd02950a4e90d93f119c1074610c8217093d04d614985e70be204d4945866103a10a4e14985e70be204d49458661016a25e415f8d0c85a3086410b83b9076e1de4aec42938bce17c409a928b0cc250940e8894713f2159c4f841d1816a0b146864135816a08642f385f108020d64212813503a2267c1498c11132e198432a83d304f24482149c425026a10041ac81d112a6179c01085f10026198405583e90525) (q (ReplayFast.packedGroup 6 0x15f62be85a31a0115f65c58597170d15d62f785e30cc5150e30786628a8300346e344f5824e14d224fc4fb0e3a1d6212ace3904a911f600792d6880b12f425f8d58874701049d74339a622556411e42d189a61cea163c6930d29094e20387ad0d7509261b0893f11f9074632493ce832b15942b18d4e830f183401f850f15d905ce29692f6816f36440aa854c81571bec21e884f1096232445d90e6803722a464a400b80162622009c841119a1e44260865527b9002e0e884050746002c814867b026a0864012801b0042004c26686ad011613d419c8187016e2434498897d01c206541c082d120ba412405586cd073a0fc44c040b7816e04d410c80250bce17c40098253049205cc82e9047073a0c547d1813f07e2199a0e8c405074640a410c82170ee21eb416394df03a11016005816b20510b1e05a82ab058d0e8e814800b02d610120b9c0b50432085c0b983a3055a406c86f831321a9101623e800b20523a04202839688fb086410b89b6880b1eb40af43ff86523f921d1c219220e40c4189911286b3260c3b88df8842b08544d087fe86730864197d139231e0c4c82942d18432083679a8f6706263dea0e8c39506ca05ca05bc219042e02da0cac195220a391409f81b105163dea0cac313065243cc7e7813f03620a2c7b34187843203020b9c21902e345548248313226505ae33d84cd07a9057e33d814b899a1aba098c4cd0d61030676d93d91e0102de86290170626434a005c9170016271c25e89ce812313942a6402d9fc63f3c1898fa280170244016800b0182273c4ac8201026a0f0405a80b70586028c5cd87cd1156210448093f1138a2694391894881830244016800b026a02d406089b112be028c0c383ed03e62e6c4f589f70f9605bc16887e103290306010800b002602ac05a8091005a04d41e0820101822554161818707da25744b288e12815030610080b5016e028c5cd87cd115624044d38135030e0fb44f740b7840204d41e080b501461f945cd4091805a002c09a83c1016a10144858919120a248c48981f70b8e030433a8187124205bc2cd809107da24ac48789010f26502c3898a75279622942be8a2d0cae194445986c7133e11f409881290c3a0cba048c135078205ac99b8914805b085c01689510122248c0b5801d07fd024616180b4805b00b40058135078202d44858919124607dc0b6827926b64df423d8813101a22b441c947b105e4dbc9bc87610e221c6c2ea89210b2a168c2a1858b1236139448e402d801602d401689db12be09e40f980a326fa4dcc5cd402d8042002c00980ab005a02d47a6895a805b02d413c8c1701462562005c13502960fc44eb813502960fac27a80b50782086410b80b70016276c4d8899104f24df4406882f29e20bac4ce8aad03a2278c4a2855f13e5002e09a83eb016a086410b800b1352261404889ad155a265c0af802d0dc226d400e896d0446086c80b415f874626ac2b18938812304d41f5800b135217d401280210be214f4048802d0e221c4c4d78493267636ec2d892bc81231b7c37189b503a2265a016c0b50cea1e4c10085c1080a22cc47d88b7114a1f2440a883929c24e84951802d02bd002e4e380b50016204c13c937c801702d433a87150f2608042e080bd080a22b43e7883929c24e84951939126de00b402a800b0122150447d881502bd024691a84570c3a517a005c42f012204d41e080b5041a217c42c800b10ca05c4a35883326f102de09a83c1016a101410c82171232248c489890f0b8e19d43c9871504f24df4409880d102220e4417876d26de53c41758911155a02da0a5c4f5026a0f0405a814b1232248c48a85c70cea1e849f89337108620ec2ca883927224dbc23d8173125616842cc891b124205f40c3858d1226139405b944882e704d405a83ef1c12244c1d78920829704d405a83591002052c4fb89db07de26c413c935b26fa11ec4068e09105e4c4c4f5414b938e02d409a83c10f424d849f888430f9e21c4016883b101620e499b867527224dbc9be92db0122052c2ba815f90c6127a0a5c055085e04d41e093f1108a20ec3d082010b8202d405e8405041a23ec2a0923510be2164005886528d605cc3dd814b0672057c49b4801826a0f0405a89bb138a0fbc4d2827926b64df423d880d1c1220bc40489be86b3258c1ac88011332085c10c8aad1275200609a83c1016a4fc499b8843107616643e78839101621c44e3849f816a085c9c8936f26fa4b6ca3588690f7a127c1154359826a0f0405a82171382276c3ca93612942210c41d87cf1072202c438936f25b600b424f82170432267455689e312ee08ac1ac880113e61f0c2af949a92c704d41e080b5137227044ed87952942210c41d87cf101621c44b1806f12ee085c13849b9816a04d41e0879313724fc499b9361108620ec2cc87cf1072202c438802d138e218e9c8936f26fa4b6c4b1946b10d2218c3e2923d2936157491a44f582d602d410b8951003a0b0c1ff8922858f3a6c27a82c712293a6e05a82ab059213d25d6c1e503be2eb2299c4ed027614ca034c06929e90cfe2cf833e9cff0b6c9304e4d81460b649ae475b97c606ea325d263092a192c3ad4e35a11a0c548304e2f81a200a2714c3dd266d3816a0080fe9bf3139406d85af2c3915f60b781f70af9371625f95a29b3f0974300803100aa) (ReplayFast.packedGroup 6 0x28260fa826714120e2c509827128e60a0414a89ff223e3bec6cf9116942727841338a09011209b44f1c04105020a544ff911f217e56b430d911913c652da504c1f513c2281c945929305320a0414a86652241281e85d938f016127ae104810483eb07d44ef826713c227ac1388a0701e603ec26784d301ae27ac4ef824305020a5488f8efb0c0200c4504911700aa1864a6580770f8a230c31a94b105b60b142ad8c3c941308841b88281052a04d4a39806b25da0d241a5854f1dfe24ac09081610052011c7e44a07aae21a2c4f589df04860a0414a911f1df618040188a071412445a503c2950502281c4ef49eb93be090c140829501f211ac236826d2ae22424345911f217e445c88a8601296200fc4f54a0980aa1864a5888b91182491c3e1845700ee0b6492e855d293527ae45c88c1248e33da4efca4309a601420fac9df13d6282406b81f48f130d0ca3941f584e2090c140829504ce27fc88f8efb0c0200c46cf911728e60cc41a1910903ea239c9c38e230fea176c00487889413277c4f5827105020a5413389ff223e3bec6cf9117140f51cc1c788f70df6448a4fbc43b08f127ae14082951486014406b868b13fe447c77d825d0c0200c46cf91170c9242fc4f4c0530c3652e24efc9e105020a54133804113be090c044826d2ae21a2cad689ff223e42fc88c86010c3618cc4f1c8b91182491c4288887222e11a4a17911493bf0a0414a8a4300a200044f492d9293a27fc88f9117223209744ef49e1852a3d6a4efc499139f2ec45ee49c786424232208d07f25b22784a4e908084cf1044b0189df04ce10444e3908904ee09bc04089cf0e022d0c21187ab131d273eab8826713be37a44e7841093c317fca5e84991e7222e24efc2671eb6104413b808913c6104413b80892ae20a04133826f00be447c71389cf938e27d438088f68823278421c805109a6276c4f08267139e277a133c2672c061042133c267082210e402884d313b71ea4abe86ae84cf0a0c14a90410822271c13389da88230a0c14a8ddb13c227ac208827704de017c4fac7a9254e1b144f9c911048110464e3841113d62d0ca298283052a1c0482049ef925602ba4f5c29b05060a54799957113c74abc05849e194862d0c85d49df93b6271e4e38295050640c24edc43913b5277608b802893b74e94853943e939f271c12c82672111271e8388281221d26b64d689dc938b016caf649c1863a0c8482e49bf863a414a4ddd05d242246824dccb471a1e46324dbd0531ee60a848ae49b583be07ac08249b18e4a162a4d7c11b02b926b61948e449357344c8bf49a9a0ae43fc1469198934f0d0477749a58c1600ec75149a38cd215324d0c8910ad110c6216843122f10afe16982bf186d0cce854833291ab4d8c05088d520a60a2c87e499f86523fe21e3c6bd05f90c361e683c7061a1694645499d8e4a16424ccc7210311265e91b93491d5d2646482853493130c8c1928fe2930b1c3c1fe4305860a450c1918fd0860b0c5c182913492bb22ec2eb4929923a50020a9c15302491ffe2d889a28fdb1ea498043b9aa220ee23a1cd611c6a3ea236cc60f163d1b0e4ae825b04ba3ca219ec7eb05790bbe033806303d90bb625d8a1683e3048c3618cac831b098c7f840578c1200e435b842d021a149c57087ff062a233c424884f03e24b4c0c6881b11920bb417786d9029a1c543c787431252236419e80570fd926062fe922c92ef50b40a984fc92db0c5417648cf8a4e233c950950492cb010c06e49638e460fb43ac495f8e96199a4aed05d233e098c788495b83da2f8c06e477587222d0a1b7c6f502b654245e7802913fa060c0f6436586ca2efc64c836f1785094e3ba825280d31dd403449558eea4eba1d1c775074518863ba862092a31dd489544b38eea12ca126c7750499161e3ba858692931dd455f49458eea2e5249dc775146d20c63ba883092731dd46a948c58eea231249bc77529e524ae3ba8a088d771dd435d49238eea418a490c7752bf924763ba90128e1f1dd438746bd8eea1af248dc77527f904863ba812092331dd44fa49178eea4ec248ac77525dd1c7e3ba871e92271dd44f049118eea4b223e9c7750fa5243e3ba89de921b1dd492a40dd8eea0372002c77500091e2e3ba878a83db1dd40f6490b86c2508c1329006920b1dd435d954a91f702645dc8df48aab2c642aa8b1491c3238447d8c010aba2ffa47dc563263d23865688ad30aaa2b52384cbd30e1122de3ba819901b91b5e2fe86d71d7a18d2459d4dd284122ae2b18ca6914b346c54484bd1a7521c62608bf890d3491444341878d6a061a431c8bb2961155e2b08557194d2116650855b19391ffe30487fe9067155457b48158f8a28f2409c5370fb1204650b8a130ab6286a406c00d278520261b18a069003010ca5147ff862a2f5a3f2c53f0f7651fc70947cd86ce32c23e5c043027d1f261a183988f7714fc91a479195520b5460a476d8c160c4c8814761803e13f2202c4051a851c6e5cb8b988d3b19c425d879d266a492c34e46e3807646ca370c60925fd1b7e1618c388d6307ec59446ad87164f4234ac87f19e62c441c08c808d27518411f459997ee16645f74651a4fa2c942b18d1c8b3f194469e8d330b3e2e32328c651172616645c54657965e166459346518b36169469b401b8036326a30ec2031cfd))) (q (ReplayFast.packedGroup 6 0xb7e52c82d5178d0ab643585428537043c16f82ad05be043c14d442384d2205216fc05905be108a4f0cb6d190d205628e816129a23eac42980091029108e21193e700b11a5ead38a86884708a402c829d009202bca7f954901b110867f38ca2853b11e414ac22900b21a5c11480590846016414a953f04520164836829580b22784210829d0506043c821933f10d6013c14a49e18452010402c8cb504da205e5a59324884308a402c8421102e19f4a7f952c902f10841148059084703e49f34421821e0ab4087822900b2422421184210d2f4ce433e94ff2a55108e841869705562d2480e9481256641f4307841110d60a52210c2df2106010465a826d102e108c21087731abd205e0208cb504da41c41168697102d273e37594e48453043c114432d80aa22e446092470f860cb451e8f4302e63caa14ac663273e199a087c299052a0a040879120933f136c16e911a932b05740f6495d89a610424a0d1bd06523fca42fcb6f145d1f5601f87b48f7b183c33347af8c321ed226ccb4f0df625744254457933e476221dcbd3121d10be25b84d4860321ac33142bf88225844a7f410f852a3d6c02c8281223e097415f867d267248fca7f8411222a0c0405880af2a5a062c0238efb1f922bac887860102c2147408787d5223a07c4884430185020a5418080588823012405743018cfa1abc3d4868b223e097421d803f27a61ed430c911708f24ca40ee938d247e0004136822d2432443a15fc059057e0b7e43595c1267d0afe14a8f5b08ae016499384d5052a0a047ad8059026a0afc4fb91150092183c2ba8dcd05b71fac58f42bf852a0a0488f89ff0d2e2bfc7ad805913c609b41168817221d07d6a4882db058a30d202cc1f500b20a6c0fa8059055b54ec845429b85060a748214267aae202240284059857e016406b81f504ce04d414d82ad01e603ec50984d313be15d4121827104420dc416f828320823b642089037085e012430793b50cc613fc322953109b240f4196853f10b6532c3db802f1c263e84180902e89b305cc7d091cd208910be15f829b03ea0b7c1418ed9026a099c02c82ad1426277c1388475082308841b884cf09a603ec079806b0c521194a39834910ae3bfc495812102c230448598fa085bf0a6c15682bf1426277c138822106e2090c02c84cf293a134c2ba80fb01e6035c0fa826721123b848199081042610bc04982df20fe104483e80490c1e4ed433184ff0c8a54c426c9085065a14fc42d94cb0f6e00bc7098fa920c20c060028343060113660b98fa9239a4232208c0550bfe00cca6594a700ee14f427f87bf0f5e042c26c92bd21090b7e110837103ea099c09a806b0c521194a3988570692048477f892b005205840238fa8855b016416f829b00b207d413382ad0506410420887bd04e2217c30782d123f2191c268847728e64bb4198834310ae40bc0b9899490bf0a6c23c47bd88220afc0fa82ad0506410414d8ed904d227fc34b805910de04d400a8339202a136c81a860f05a247e4322865b077a2ef41e983df17b100562ef85e90bd600548fc441193fe07d4156828320821a5c02c829b10de199495a89f7206a183c33196110c8e0e9c54f82c1078a30ca156c29b00b207d413390890f7a0ab413889f720fa183c16891f90c8e134423b947325da0cc41a1885720c205cc5d3908c855b1ef40fa908905363b8413482bf206627fc02c841120fa183c16891f90bd20ce480e82ad175d1046134903301ae47fc208864920391ef64ff81f521121a5ca48429b857e016404480f901e200044ff82df03ea0144736949d05361ef41419037093240e23ded081093241fa3dac5ff2a410afe0fa822984523cea14dc2bf139d09e683e8283206901660fa827905060a6c02c8a171e65136e029861b04d200cc2ff87b488af2504332405984f20a0c0fa826714861ef402c827108ae41044f09383206a0124057801709b64104313946129ca217a4f0ca4328e60e3c42fc8f70df64112114c28305363cca02cd5710d16290c121846d04da11ac4849041202a40d481b85ff00b252c445c9247245e48d4114855d058249723dec279050607d43de8ed9145a40ea3ded5710d16290c1218279050607d4133808704da242422b95ad208240ec80a903913c240d42349037015e016424c8887012a217c92384b10f7a22e411485d70586159c54749e1aae21a2c521824325660b0c973445784f20a6c14181f51e6509e60fa82672112282481984571426420c34b8a070722286c06c8ee126fe0394526827914da02c49cb866488af07d45049033042642241338a432ae2090c3458a37099a3734a4e9081085e19040498a751dc209c4554907f08ae41f402480af002e278426dc241071e4f3c26d88f712120b0c59b49e183ea4224313946129ca278226dca43071e4f3c72c890888af186402a80330bfe52c445c88c1248e1fcc42884570d66136c215853d210a13fc95e4aa9948607d41339473071e27864f088f694eb090c236826d08d641f480e907f0bfe0ab4af04a37aae21a2c52181f5141240cc84482672106286c7708a2d81ca4b9a50dc243008209b4ad6901d21020ab4959907d08d241fc6708886941307d479d49e18df642320fac1f505320a0414a8a0913c24484509ca13142f02c49c78f488f6b1ed431982c32571284e26992930cc9) (q (ReplayFast.packedGroup 6 0x1ef42338a070bde1bdc2a685290d95049691f80630196079c0f182ab016a0134014812508ea2a7454c8424949b0fec2dd872d26ca29d2513c711055a19f421d937f265216fc2758059247e1eb40ee941d045a08c40f182ab016a10340dd83fb144e183c2338b1b077e29d405bd243016d289e29d86cb18051c46156843b26520774a0e84eb18060aac05a871118821b2a388c2ad2652032c993867d087616fc6fa923f0462078c15580b500b20fec0a18a270e2214ac79e4a278c1e012c58d94a3077d1c4615693290cfa10ec2df81dd274e01641fd814309fe4ce49bf923f283a13ac601826d0972193411681e304860f042989243077e293438885d30df6326455d8a27154e037c7bf4b47abea40d2526c281052e29341898f56966f3cfc142903689d70164156843b247e4ca40ee941d274e09b411680cb26721a2c121954d0ae210440588dcd07d64a5417c853b10122c8c2758fef00f6383c26c81611f9920264048b3705022d1c892852522512d1e291852722592cde59b90910a4a425a59bc5230a4e42d2404c6cb1f9910ee1568059101210ec98087a507e910ee156923f045a08c421d94d310124ca406582ab016a01641fa939f17be54b458bcafd114d10ee40482ad247e08b4118805907ea196c21d8ed4953b0aac05a804d08ea14dcaf18424953313cc2db4a5381c6039476182811d892026156923f04624ca40f1867d055602d420688090f4a56cc98086bd13d920261569329019620240398f6310120ab491f822d0cfa510476a4809855a48fc11682311532534c99480cb2672021c05788a715fa0f3c40482d919d61f3664287cd163120265388a5306f2202254cc64d055a48fc11682312652032c0f381dd03c64ce4993867d055602d42068059078209dc1b08b3716360efc0f883fd072e57ec3d48e6f09721af41e38df506fe37346dd81bb0b2a2a6416c8a9d19de0804a058d030aba2c5a59bc277055a48fc11682310c1e11d4212856f072d2c6e32287278e4e17da087c00d021d2c562e586f10bed2bde2d28b6894ab2954576cb2315d737b46924a5594aa15942b08b2894ab2cb42b18d3a94a72954502836d14a52b4e11885f6957f33ac6774a9994e23fac54245558aaa2a62505ca0b14e52af622f862a955f12f46734a9999f649ec67e45558aaa158c2ac8d04941729dc2b18a0a952f2c4462f8cf289d713ac64c4a699532296454b8a61111a29a2554ce0f1fde57a47d64a9388ea11e426692ec887719f415580b5081a197421d4a8d8a8e07b2516c1fd14151cae2698478850f0a1c7e342f785ee0efc39585f68f2f1034310927688ff15a423f85d68de72a3425d8a928d2f1c94b18451982424af21a0c121036e14d219dc51d0a3e14648f343018de61bbc2fb42ad8f2e1c2c3cb82ad06020d0434b8f230676557a180c79704ee021c34b833b060234445a58c729023396440847978d2e0e4406c8797055a28b42564aa79dce0a0477e4a2d8d2e0e4406c94ff067610445164aa1833620c254dc72510e706042c8486380aa10aca53884b05ba218a3edc7db10e51a5e34b833b81120ceca128b1a951f3264535caf509d7159c650433b84e208bc06382ad055602d402c933f0ef6013c06c84ad13f213ac024895307ea0ff41dc8205067513ae13882ad267e12b406c82ab016a013c4fc877b045e031c02c847901f6254c1fa83fd077202a419dc0a715790ab615684eb06761c2a40bc01f02b90cee136833b057113ae27582ad0112205c137822d2abe229a531cf87052e41ea526c281052e3fc47ae4a37946e1c0437f8a9b217128de8d682971f061bec7c3481781b20ab43cbc26d057113ae1568089010e13ac40b82ab016a09b451b82b889d70ab404380890603036499242bfa0f60a0488942ad8602183c15f8271045e08c415684eb0cca55243cb490f85020a5c40e4797a64e0aac05a840d121e3d1c347c4d508ed13ae1568271045a09dc206805901b219943a587510ea61e2c36e93270eba078c1cb83ed12a257442c884d511aa3544526868f150e038c07284ea8d1f01641e082dd0f2e1a3c53f8a6314d631145504a4d992e0b7453f8a5c86030c0413b8a4d0722036423c80d30eb9289e5578aa712de289a2adca5b0ab6297253ac78b077e1af437b4a4d86021a5a51bc04f13f2254cb0c4a1b88b21352069c0d309a90c0615f80590206070c4358271045e08b413b840d099e198c332804f0e961d443c58a1b08e90afe180860f055a0afa180ca37060228b251ec74b0ea21e2a51bc04f267e28b6993943a94373d1c1cb4a17935e07b2509c1df03d6041a504ca090e021bfc8ef4139a5f204e238ec6670e3a17da504d1bd0df646ea503c24d128a199a4cfd5352a51136e4cf82c509b51a5e34b82d905ba33c24ffcf852a691f7ea4087de93ef55f4a2049e38c4e35724aec7a516961aa240ac0a316fd198621d866088473afc973429da8e611d214dc22106e207b44d98922852b1e8c3ab4229936607b2087c01918c1016614d8295045201640878279809219f4a7f895d04f10a0e0d681a103d909e605795390165043e1148059053619f4a7f8295021e0a7405780b1008e062c13c8ee120fa42242118fa884f30a0c114829d0162062c02c829b0cfa53fc0578047052a043c13c8ed920823e84211c5ff08450a7614d84d30539) (ReplayFast.packedGroup 6 0x67c054804f014e08143e9827104ee085c110837105de00a408780f3019e0a6c5d581f528c1043e1108371042e013c02c93f9002a248c1c5810f12ae0fd216ec2dd0d5d07ae3e992530fa64c8c3e981eb19c60fdc2698209020e287c4fe44cb8f5a4dfc16ed5f9143907ae02c82dd0fa60ff44a787a50cba196c26584df12a647e20efc1df03d603fa265c04f13bd0b763e9932300b21f4ca0082dd0fbe0364a1284cb07e51f7e35485bf0f4a0ff2265c7d3009e0164138827709960e2c1a5838f07fa036438744cb848221b431385bf13090b76a0087d3009e0164138827704420dc416e87a50e96043c4f942dd84e20ff4a3084cb04810b161628a6d058630ca162c2dd058a29021d4c28107511a4e51f86928fa7013c03187d305ba0b1452247d3950e0b0c62542d798d60b741628a5080c7013c03182d72be62fca16bc04f058a0b5c5d74063809e018ca1287d3009e2ff416287e315bd1f4e62682c51a7d1e3eac882dd058a280a34fcfb518511a3e347869e8d9f0e44384469f985256440958b628d2729941618c2e8d1f0b741628a208d0b037409f880d05bd132e1c5827688774aa419942df803e035216ac00d100e0bba157c2ef047108de10281ba83eb08841b8874b0ea255ac0f7410f80b21d2c3a8810e83df2444491412590ae1192087c22106e20d2c1c780d90f15033e07d80f303d9018e0fa804f824a013c000805900c619f491f93392652043c0ee81e703de08dc06793a713c61544a3092cb08522b6416a8810846f1e9421d874b0fa507be03193290196013c7b18072819f0494031867d267207bc0678237055e0e744538b7305b20b54aa742af8f5253bc4904237824a013c031923f28c24b2a067c0632652032c02793392a55018e02781250f1e018c11b9295019e03643428b4b071a4b2c3ef868e819f013c092929500c631cc256885f019d08de027878f00c6049411b84cb095a0104045805f261108de027878f0cca1d7406580632a5612b2031d33f2a7e082452580d90d0a10a4a69404f824a103402c8063009e1a4c33e87ad26fe16fc91f9339265212e4326843b046e077421493a706960d0c12687bd05be300c34f87670d9e0abc54e47678436174c1348ec3050a3b62157c2ab016a01643678c4107f64944157469f8d3e2f1216fc693009e48fc031932903ba4e9c02c834301964ce409294db05be1d9c7078fef04d22b3a3b3ca0505aa2b2216fc04f0d2619f42df80592672553499481e301964c9c6fa8063087610343d6923f03ba4e9c1a5824d0cce1e2c05883eb253a1634a6d87bd08520d0c09282df1c1e3fbc134853b0ab7202498e42df99320b7c2728bc505aa156a16fc80905bd1a4e02780630d2603641c68b4a8d27018c027869310be4a54092933f0eba3d643b380cb14ea04ac02c84ad29b61f6a42fc7a7081a01643a5888501b20ae43ae878b03ba0d2c9324693809e018c49980d90eba4cfc0658665264e12b4208943a887719f415580b5081a105e32d87a50cba1d2c179c3010f150b4e3bc83b306b507be4b382d305aa29da027c04f2672217a027c063024a0aac05a805915fe4cfc3bd804f01b227e44a983f505e60ee2067c059019e1e9c3a5862c80c7049402c841703de1eac21d84ad0d1e19f491f93290c5a018c3a586928d1f049425687ab00b2033c3a595490c5b103415c875d00c613aa067d4450996033a2f2c063047d10ee02c8125082e10ec2f2867d0b7e48fc994806301624a5434945e580b2049420b843b03de4c9caa482b924421a3a0f7c125082e036415c875d03ba018c4f3823f0bca51140f784ac8bcb1a4c2df41ef8c5a049406c82b90eba018c11f85eb00b2105c0ee89e7087617940f782fb1eb21b34526462d824a016420b843b07d602c221dc40d018e54fc10481c305762314006819f13fd105e092805915222bfc91f932900c608fc2ef85e9082e1ea4513895f2601105e0928a9115fe48fc9948063047e189c2f585df00b20e6c20b83f5247e103402c895d0e96244a20bc12515222bfc33e923f2652018c11f86270e1e10ec47e839b04ca259c20b862d057e1b345f24a91824a4cfc3bf87732be2036253aca7505aa0b5c50c410f802e043a53ec9e30e0929ee5678b5502562f12531c6511a410c5683d905f062a3e9a51dd3c509a928d60518a2e93cf1e9c4f3485f824a217a21dc43b05a60b5453e485f97f6217a50fc04908f123ce3d189208d571bd4479441780b20f0451d8bc315922efc64c86ab0442105a3c7c1252aa50cfe1fb90b2855f02c402c83c117ee0cfc50f878f18260abc5ae433f94562f345a98bcb0f260cfa34fc2d514ad0abe0518a910d3e049c19482ae8f232b245e6855d179105963668a6307022b540b28ab0853f0a7c3c8478f8f1e28d45ac833f181d28d60b2820128162d5a50fca35143e059451c4a7594020b7456b4a4d9eb20164aaf839914c641ec8d285712a8528ee5e182d91455289e33e82ab016a10343d48bd30f1518b616c862d14f51c46000846e89d7244411f443b97ce0b6451d42ad86961e2a092c2ab016a103402c82ad0cfa4ca491f81dd046210ec2df87ad283a04943a589ed0b96522a092c2ad264e19f421d937f2652032c2df8df500b248fc3d681dd283a4e9c2758c0304da08b411881e703c610343888a27149a0fac4a881250c1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58c0b38ed08583081c9d342998a8a1e2a14bc4e90a990a1e4d98392850349fc437426783620cfa129c5371bf62c8a128c33b201d087604c84b68427011c38c41eb96ca2cca0e2c90d0e4d05a65e98704829b09bc02f826f1cce1e0c4fa40ab8dd2237a03dc0a71821016608d83c680a319a40f6404f8e5a56fa00ed5570f4e199200ac04f00a2007402c80152176290caa485be802b016400e8051009e0054a20807b2af9005600e84ad002a016402782671a22053202cc01d00a2013c06c8059217616fc521405981b20074055805900c71e9435440598156005400e8051009e0164133878f131e4a541f6869f0d1e0e04031838b134e01642b882871fe902ae06c801d015616fc12940ab803a0144027878f131e02ac34f838102d24444140907882d30a64ae5414d80a202c2055c015009e099c028898f05ae007402c838b0d261a7c44686cd058a0fac347829300b215c43ed401d80a2002c027801d015642ec32e865b029a013c00e80510156290c94a80b1043902ae02c801d0ea200540278081015605a41c889330e0e09bc373824082d302ac00e80510016013cab881658cba196c0a6cbd31ea102ae00a808100b200743a5875100a2002c02780d90156094c20392950f1609bc48882410dde02c44f68a37131d02ae06c80150486016400e87510e6201441b08253252a0fb41c580630d5e02c423683650ba6300c2ff851b0155018e00a806f009e01641e0878f131e1a7c3478693029a0b1417587c1105220943ee8821105e05a419581c507510076031870b00c6005433287a905ba013c028801d1486101ca30935308da1be43458059083a0b0c1b285d304a2175c460885106ca17fc0278051042610f200ec66500c61ea416e86a3002a11b4a308051009e016404086c5048200741fa890903d61024a7783b90ac60f1c92181170a6e059416c82c1148d059636f8a0a80c719943268051002a013c03184b90d4a518414b825324ca081c16a93530fd2059216ac063052e0054a30846b009e0204137959304810a5e028805904a6101c20e8297009e301c00a805905aa0b0e020880707450a5e332806304a6013c00a846d0d160144121838b052e0d9416a8c030ba6175c28d85fd183d0a5e02c954d0ae202c429d83eb101229a41618c2318b630c462e888d1859094e028804f04a50a1630d861921b5018e028804f0cca03649bf825280a30144929806280a30144168806280a30054044805901b20a5c3a88051050a036402c8297002a02243a880510e96101c3c582090d56279a15fd2a911a90ad649580b280a3013c02889df0d5d0a5e14b82b5127e199215ac0150112013c312429781b20a5c332828589a64dfa128c3650c620974128828520290a5e00a8089073901ee1c88422802b00543e987a900f60996aa486a8802b013c00a87d300f603642df825391ee0afc0f5407b8fa601ec32d804f00b200541298a430cba4a54058892d0ece1d2c3d68407001609945e9878b0d4623545298a2e84cb013c10ec2d5180d084e10982c3176e158c5634213856a280203dc7d3009e00541298a4309960994499946104761be43458ef700f60d942eb88b91182230c42887fd0e2e300c2fe892d0d8e1b4c1ca87bd08ce18ec2f7821305020a5c10e947d103a0dfc7ab4213966e10b430c87f30422084c80a43958ba617f421e407b84a6013c00a8a4304ca24cca30823b1dee1f4c2b784cb099a1a8c37c87ad080e1a2c02c954d01623734a4e83eb036224e44968fef1c1e175c460885100f617bc32288e309fa14d4470407b8cce1ef42f1807b0a76136c7df842a853f005c40b42658fa6013c00a8253148603649bf87ad072a499410384b90c9a09940b2c0b1180e24b40b2829e872b1f4c027801504a6290c06c8c070f5a101c02c841d072a1ef416a86450c8e0934aa680b1276a104499d81b10a6a0254495854912090e5612987d3009e005452187ad180e101c4968395076a217c333824d06960d1c77b86cf04a6013c00a892d00b215c42ad881f00f5217e1da804f002a094c4968c070bf2156c3b386cf98061b3438b455b84a6013c00a892d0fa6290c06c87ad080e0164aa68571016237341f5893700f63fbc7078fad04d2218c27f8808876b013c00a82530c923bdc0278c0700b20b54aa685710a76156c4048ad0872b094c1cc432d833e24aca4984b285ab0d9437d8c0284a709dc3e983950f5a005400582d50cb6197402c86cf01b20fb43a5804f252a1d4c0af841d04e2196c32e87ad080e1e2c180891103de27b41208253002e00646fa8b0a85ab09dc3e9839509961a8ca3087ad080e090c00a868b009e016420e838b07220ed43c5885f0f7a119c13885ef1246090437b83b103c20b542a68365180605cc37d85fd1d8232642eb8aa91f5a383c48780df0659217e1ca838b28c2013c13887e3a5e209021dad4610c8a199c1388923076a565494e45d3968e0a0414b8f5c872b013c00a842286cb174c14082971ec10afe2b3890883d7497416c8fec802b1f4c00a9252821f159c67940158fa64c8c3e984d303d61f4c00a9295099500563e981eb040a01640cf8a13156a24a4083810f0152013c4a7801513fa08f477b82bf0f4a197432d86af2a9247e215fd3f9009e016416e83f5177a1ea44ab93a5072a0d9415f87df8d9a2f12087c05903d6) (ReplayFast.packedGroup 6 0x416205810512760ad212ccbd329c9093e12290491dbe093c80d424584be091412d82591de50ece1d982fa911b0bbc11e4887814e02a40144885876624da434d37f07f9218e2c085b68e7f056403d46cf87fa450a186c95329ca1de437389ed06191aae390878a8d3f012445a436f88160dba319c9bd07f918ae180862a89a7088411d833986e2244216bcaad0c9230aa0e8c40b1322074455642898f2a1cfc9bd93fe84930a242698ab510c6494c19c8a1310de24a432e87a5049204d435784df0cf611e49da8477293e2c0a144c633051201fc43180f901e2010492983390cba1e94124928b026a0b5c00a84df27f254c44a986ab073a24ec34f921725811aae47e839b0d3d0ce619c84d314262ad443793f910c60924945813524a60b5c00a868b01ae4ce47c583bd0d560f3410280a701522474a309001005211dc8d5846508f2183c56e93148d57412c78286cf0c0200c432484c721910ce603f886301f24ce419c863310c603e49fc804104924a2c355953107991aae319828900fe218c07c91ab01e203dc0208249251604d416b80a70e8e2f8c0f6873b0f8223f434f4633849200547c5933900fe218c07c833904920054825860110c603e48ae92530d164324995861b0c6622e492386ab25b24564a4e888722b51aae12480150d1611a4355486384920a3a052c039014a10fa42fc3d116cd21561e283dd16ed1d1e05380a90e8d20beb108464905b13e46fd4747881626cc01481ed023e0d7a264c18109911cae3ea905c8b3b1d1c382457d85fa544a1d8c3b1142d0d7629d85370346160c2dd42d1922a2652124c2d104910bd62be8d331a4216745c6428192163c62124c24905021cac26992530c1e102c16b8103235621bc55a8279009224a419c835f06ba08643d6820909be07b417a89fc8673494c16b91c506722aac357472b85021caa124c2d704921eb4552424985ae0e6c1248281002a1a2c06b8f0322a2412430080310932131c8a39221218d20a62ff941108792026378862a852f055414b47d38de22af23e3c5bb1be216da38cc67d282510ae7bd837ba0ba0a2c88242d99ed245448a287e92522431a140c37b01f20a0407880f70082494c16b80150d1601fc38c84690c1e4b64a4e88090f8e518433393390bde19dc19c84df26fe1ddc0f6842b0fa609243f4914b218e45448249149228e180416c4809a4a60dec38c846925b2527407b80f9050203c416b87a5273e1abc3c3941303da543c16b801504920e64404471986f601fc07c828101e203dc414878703da1c640ad8ec908dd1c66414867d05ae504c16b8249002a1a2c1cc871890530dec03f80f901e2010492982d7002a1a2c9bf86af0eee1e943e3946108560924965839b0e33431c8a890490faa45121bdd2530e321a8c497867d05ae504c33b877f010a0dec234860f0cce15444148399104b1fa456c437b810a494c38c86a3125e19f416b94130cf61dfc1bd87c7104a0d741af89eb13fa048c42b948a904b1c6416b8773154a1c6433c882486f70b5c00a882904920e647b49049228a24fc3f4828b06f64f4a414c92f24a60b5c1ae835f13d608644fe82f509591c6692983b505ae134c8d5892f26fe1abc3d287c728c201fc042882506ba1c649a9482585ae4b2c1cd88218fd2375240ed04d22ea0c4c89b4817881207b21d7c3af19a1202687a914b218e45243209146900f00547b6904d051643e23eec005024214da3edc01526a2405a3eac03f0c36092c3da44998c0212623e9c3fd014e02a43e04499806212623e0c9b30735131e12b89e88933098caf441d58932131c0ea925e8ecf1184014437b97b62fd41bd87668c83190404984992462221a3c7c3fd22c9152600a854880af23a402b476797b62fc45f49259175d1c9e15291c08e33031c21546dfac362b921e6c6df079915262a491728e2f00547cd46cfa096458c78282630d9d1c1e4168cc307a633d236fc3dd07d20f4466644d18b6a14ea265c2350c610c363d2875685af0b5c04484cb002a580c13892530e0e134c43793f90dbe09e49da83bd08ee1e24a3984d1066218a4945813525da542c42b89ed0a5205cca0b824703920c32383d253011209c4b0182d70996035c3458243002a458c367806b0c52134c55a86df04f21e24120913506961c1c268cbb909a11c1e19892ed0a9e05cc8b393031fa51b7e044872a8da73f4c19491668d9f412c8b18f0522b2180401895e88d57412c3ea91568513005471082891bbd1a7e00a9049051243d2349c01520a60a2487e468f87ae0f8c1f28b82866b00544db428f802a409c19a82a1051e40b219ac015066918c632d865d13b20bca312c0151cb6412c7b582a522c9174e3a586450ccd156e32e816889df1ba40ae44cb81120b5c99c827704e2085c110837109a621bc55a807327f224a42ad87a50cba12b435789110746132c1a183bf07e6029c05484ef262a11e22adc22106e224a4a30824109960d0ca894549802a355a26dc0151399132e104838b124512b63d2865d09bd10ae49d83fc88472cbc586888d16010ed600a8e2126ce362a1d4c75313da139c29c43a384420dc41208a5f13e50e5600a927886cb04ec1a6c9fd2a390cae01e8fa285bb182c42a42d990d252c216bc08926450b5664c8af30ace3252162cd21161233a2161c34d072d059e37a839682c7)) (q (ReplayFast.packedGroup 6 0x1986aa4865f91e60e4a15fc015057d190649084ea857f48544558915152211a43cd80d50cbe4c5c499944b0c1e198c32082be8cbf2a4430788ab125e245406a86612c22197a330c8771495197e5488469122a035445589b50c1e197c7d886610c8a19944798a4b87261c2a32fc2171496096432f4a9188de2a4490a46d38da6412a548c061122a22ac06a88df0efe0e9c7a34a8d82321f2a4fac6eb11bd245600a8915138a27d448a4a0f8c1e292c33149f593be27d249fc11718f90dbe1b7821915592456455951b136a035449f8a0f151a082448a8a18951b0e744104a1985aa522c6ea82150fd20e741cc8209010a0dba507c64908dd24fe98b875f073a0e148a5915125524014317943c9157005449f42ed94320bb450745598ab222aa4ddc7ab0dd626ea53ed1f517e127164ef8dd507321fa249fc51d08d20114045805f138a24fa53ac25b191d29b67ec8329231d147628e921486fb0df4591437386e62bba534cfdf0652467a532ca0d165613045944a5f8b6a14c2529c40b0dd60932528cc9714ae130464a402d84b600b228ec46f01aa27b4030808b008619944f4857514a224cc17e880711aa0a3c1d487530a3a14ec12d842094a3237c375839306d6229a4f4c2d52916375410d845920b227a48294a4d873a0e148a59151287a375431793da949717a4435935285e7102c1794a4398861f62520cc0927e9280601f8a0093eb011402f89f5011528fe6318a9f07064aa251bd15322961a448a84a3194622d145a64a318ab22d4250eca851a2e12fc69c495d9fb214948c746e1a1f61b8487d8957052625746eb85db1439289e8ce8fe120b61b8c8684a218d22506482d4a1d92ae257401e89570526257448b92d30db61adc32a913e8a2345147e8851122990dae1b592f2942f348454084c11a45284e5d0851b0a2e45ba505cc6d1f66147c8cd494f947a0a3a320c6470c82253c9c0824b051642f2370d05922e2467c89e86b70dc121c690b91510df64552302ca310c0a28c46e28870806b3db401a8fd494073ddc82c82a122c5280601c8f3485c72fcc51784c117e10b2616482e3189527a69ed897f13d218bc68c84bd1a7127fe5c78b8509762e32467c8cf208d27de2ef8d8493eb24bc871948a8577513402f944b018e0aea320d17d219e462c8808641230527b600892ce93d32a1c3178a8893cf1924314842493bf11a4ac9482d89fe20b2132c7a904c9262e53186511a56156459449859fbe4164188913c922f17fca08844285b3324464a855d15e5035690a898b0e160a3c4c5824901aa11ac23686a313be279c1c984070c9a1ea437c868b078210744f48917002a0b6248bc9850336245a16cd0fb05b127a61e388f10022255216cc057100e3eb47f786191051015e16c8f351bc241346ee9047209e3e8c02b905c93cf1ea402f8a7c93bf24cc811498b931620844ef83989317017ca2689df057607741cc93a71315277e06a846b2b2526ee1c68b0e8db3267436c4293852626ea4d4c015135126ae00a89aa939b0f74726429189760a424e1c99d163d0b3e0fd82ce937b00546b349b7802a4e8a02cc1e900b1233e01e88ce8a6716c429949ad802a3432360c01529d50ece36083b292c71e9c4b1499dab8a002a4cac57f0a52178424a801f0bc613ea4c8c0870102022400580288833005420c47d58cba196c124800b0bed0ce61108338859f19cc16741c787be071a2c4c3ef0b111c66338909a85cb0b94aa84461899a3e421d4cfa31f8a0a2c79740d5849211f4a958073049211f406a8469008a022c912805f1bea09241d440d58e7603521d4c015127d0b66403846127a50356124847d13224dfc33d8a6f01b21c6433c807300160a3c46a893f00c22b9c0458043131e2ca469d856515da0ea4124899126fe19ec38c80d90cfa0b6434580d50fa924fe46a893f12fe11869c0828b13850356203847d291611bc230828f100e022c06a841d0a36010c576853706ba2a324c8c73b073a0b624c7c98f097a2e7c68d498f941a159c544448394e22abc67742d9a356092423e800b05b201144ed808b00ba017c3f4848285b30b649bf87190fd2276c6ea42d984921a2c4c7867d0e32290c3f482d917b62b3c1bc8bc4931f1abc3d48385114d1b8e30d86e2930b1f2c08a8916927f413c80b893f20a1072e35781cb2915259e19183251fed257e06a81ec92bb41348b982a51ed9255e00a8fa31fc20a9479745158082371c04542518a2a0942283cd211a2a12f4540433b8676141a4a7d04f20a2405c829893f8c8240b2128c51b04a124b629b853b0b6213f248ed175209a0ca47ea47df97ea1f7c5fb436ba4720daa489c325061e41a21bbc377163232141be8be086ef244c1bc837715a9244e57c838317990d6e1ad9615136524462de85bb0b0614da31cc5930c722672487c5930a522672211c42316591f363e6890f15f20d8c582490f86da0de4638448395b20b1c1ec854f08c2120a264c4c903d9243608f81ec86d72c441b58b008307007c0c193b68fab467c82e90d30faa45d208ec1ed023a2062485d47304e12426334854e91ef0d744fd853a91d307f458847938f4a099239ec7930e7a17522e5c65d0f4a27b44ec85ca91c73a044fb87a50cba196c38448c5870e4042265c7a504420dc410b84ca916b2c543c5425f8f52302a12dc1271359) (q (ReplayFast.packedGroup 6 0x25947e886db22860c8e1918c99209245149e9862f13c11b6e205800101e203dc07c8041127625941c2824907fa206421ac7311fa241248a2915104921d4c69691550b061b6c47c8ff0842b00542058001071201fc07b80f1042a0df60028965036204d44434215873a0e24124897d06fa1ee410a84348f7332644b489930c5e26f21bec13504321ee43a992951a5a0df24bec38900fe000407c804101e2102c49d83f7071201fc0008041081603dc014950f1255243608d890c92eb28847fe49118a8e11ba481c2490cc92066370800100820ad40ad85d1070a28da409c217069204122afd3ef127625f4498855f12e91d0610b893b057514567fe874087631fa47f89048871314540004373a2d63fc482942d9800a0512165c6eb0e09053e2ae8c52814b0e241b9408d94622cf2000c0150001015e52e8a050aba296a010ccab15f61574654400180421c2c1658057003e003c0a7814509fe1f2c010847d000211ac06b846d011a522ca4382fd10e232640c580a48597000423593cf0042096e385948a829f008406ac8710e16160c64c402180ae11f4061800101fa005c23580d50596007c007945700421f2c5f181ed068a4f3c06b846d003e003c0a284ff0316023416c80a5841a029440e40d581aa101c02b847d000203f4236801f21f6053c1cc87ab0e0a1b943748819120613f429b8a62829f000402b846d01aa101c23e846b279e2dc412d814f1025096e1a2884a829f03f44818eaf1095035600080570726005c23690fb08d64f3c23e80fd01860084007814f01aa14ec53140d5873a0e4c37594e50816244406a414f8726102c5f180d583da0d1401682d880af015c0218001029e03f407a80d500fe096c16583b106d6101c4e88005066e00a21d8c001029e03d407e805700fe096c45382cb87320e4c20387ab084e2594ac28aa084b7053c000846b00fe015c02180fd01ea102c9e78005028a00a4047c4ff011e475a02bc00108da015a042d5030bde365a02bc057010a0b2c37c8001029e03f407a807f08d65524a83870b138a0e4c20387ab084e1e2c37286e90762096a4e2d0fb1389015e87d864d010a0b2c000814f01fa03d406a807f08d65524a83870b138a0e4c20387ab11be190421386e50dd20f041d88056938b4f3c53149c18a6e14ec66b857f27d124bea2b8254810b0b2c000814f01ea03f4042807f116313fc29b870b28ae0484014821906fb023c016896885970004236800108d60b2c87d87d9279e02dc1be4817823e046c40b82fa8dc30e1471f42cb800211b41654583938241247e8832922a90b2e16583990a6e21c4921802d193114762c184fc8597102c000814f01fa03d429b8121010a01fc2358029279e22c20a7c001001627b4236814f080e0b2c02192e329321f2c045820700ba016c48c891b0336067495784270ee21eac1cc835f09f348dc298437d873221c464c8c0506fa2862165c00108da13e428e814f13da101c49782cb0df21eacaa483c70dc10b2e203892f0f560b2a164c323059124be1cc88711932270445344f98a3a053c203800108d611b44f680d521f624bc3d5870505961b943748c8f0a7614dc27c84fc925f0e64a458871193202dc01648f98c5e325a425c02d10b91476000846b279e053c228c93329150b261889134829f48540a78df5000211b4235849708a21c2c000846d08d6125c1648451873a0e148a29151228e28047f48441290618642288848829f053c326800108d612e406a84d50f622f6c5f98acf178a2ebc1d5867306f2234a0a7c0d5029e1fa415fc39d13ea0e4a0a7c00108d6035426a87b10016512c9a98b7d0bbe17a4a22804584b2522a000c0011372011415f80d50c09011638880450a3a053c4f580c3153e23e236ac60900721b547e19504829f1c440a783850c1b0d8438542c994fe0e4a0a7c001229600048c59053073a0e4c37c916b285e213c42588c911763ffc8668343227245ac306918f1d060c4ca2c40459372000600a800108d20b24022892f029e2a7c43c957d0709053e497804500020b2415f80d5138a27440a749c581aa28fa497c00105920afc06a8eef0c0b191c2a140458002011423482c901aa022c02f805b0fd22714302957d0969000638882c90e160004aee846e8003287400082c92aea27a4237400185921c2c0008a41019224bc350948a94830b2406a8a3f114d000606a8a1d00020b243858a4c943341247e88311226523e66fa82be8d571e9c35544f98b5e1992000c00127ea23e2165d549078e00b2164c2bf14960b2c1644057805a015a164ca4b143213e41c680d5143a290416444f9943a2864aa484f908d22a4227cca1d08fa0afc06a846f00c21164045804309f10b2e203892f2a3608242e689eb01862a62164c2e305922a1c1658a449433005450c4a9f819227aa54ec5e109252a666fa9214943b035425ec4bd14392866525839913d2277c23749e980c227a498b8649143127a606a89e8952312d4022933289f313e456d9214829f053c90a4035806a00f401c8f2e94ff1bac06a88de94970354525425b8dc2096c4ab4a6984363e8a525c39d07261bac46f9214897b29fc54384bd1a3127064e08fa3063e3f8a4dfcc8d192e12ec64a49b5864e417248ac30f064a419a455c9bf1fb113e650b8a510fa213e4016487794d241623cdc76d2265) (ReplayFast.packedGroup 6 0x160414c850092ab28445398a9514c20b3c5234941813e19a249dcc8518e2309c57c82cf195524de40f860b0c0247aa185c30b064a3c5c13191b68a031aec96243c38a020f0a48ac6711a91165e6498597192923f63b888fc92270e6c281c8570fb10f0e1e191e70a0647c22c6c17d0b1923f63bc877f11691326264902491f33bb485c8257205522ce776830f1db922c617d962f12a1205e29b92430209156648a8ab28993244c85a830b2369129640b82fc85a3191c25284c883530b440d444218842023402b855909822be2168c2d121560c9c7d748ab99de3124542899b1a2d21161108371035a068417784b2904b03dc2de4821834a27ba259c1ad034212ca40cc23b06721c8c1108371047608e41578339002e00644cc48158f723dd2409c85519ca2dfa3ddc7f116121eea3f8ca8501462e323f4c8fd1c7d1f6e08b89368f77205453847b9946a2d522e8c5d115e5087604a821c8f6b122c04f479983ba31040dd47478e460fca3a1ccef1a1234ea2ecc3d307be3312276c4ed29f5110622085d90f691d063a9853a8e2309d422b47039652195c584464f87ca0f5c67a45478a6e151c32742cd97ca0b345dd455789ce14da201cc990aae100a371cc990ac2159457c46e1970e028c54046db86722232347cb131f0517466448b0086fb028c7b5436fa40a0dbc1be91668807211464c424f8ba211d2122c403049e091476b4653849202c2327c5370a7615145bd46219fe23b6a2b6c78b0c421bda011c0230ad9187eaa08cf08c0f213c37d89a08ba3133c9764593800a47ea2afc01510e1147600a95b08a2b07ec66e4511864a46e222bc28108ad130e2678c1a88af1c2c6ea41c7802a4c6441e88d907be071c2e7940e8877215c910854b0a9a189c8504435802a195434d44318e0608e4324823b02b257921f0c31f0612411a1d8c11f07790e264a0907086fb0c7c8254375921a0bfa1b7d20522850ceeac58bf2860b2d6c25742f799ba106c3cc8d6884a3094419d42d1864a2ea20d4c4572105067602181a9033a255215dc6fb0dc504be099812f1571091e34781af99022da41f08c9a823b146c28291d0820b091c3a140f7835e068c0f640a58a76147429b408f8302164a045c1350362130a03fc7db21a1000600a8105000204749da84690712029404780f70f56109c03f840705ee022c4dd80f101f2092437c80412ad607b4aa4870500b21ba401682d10576289a08ec08b014a023c4dd87ab080e00041c480f700820474ac28304823b00041c480f7014a023c3d58427008255ac03f840705ee022c4dd80f1036e14d4ac2811c820b00041c480f9014a023c07b87ab084e01fc20382f7011603c4020956b03da04143d589bb2a9243ec02c8323805a323a082c46f0f56552438288b12c423d1a047c015014a0e2403f800101f2092404586f9064611a4047957d183a21e43f492a9231643348a582f720a63f6445586e2811f00041c4807f011e0e4c20582f6811f0c8c0528389000203c407b807f01f2022c020839306de04142f3808f262904161c986eb0492237c1b78331020a0d14a72802d2686126c01042bb921a0484303843105760234329864f20b2433c8be9193227a083c3dd861f0d721fc217bc0f101ee0df20bfc17f05ed0c8e191870b01490c8e000838901e203dc03f808b014a0e4c20586eb064625943a381b102690c8e0528389000203c407b807f01f2022c0208323072609241b783930dd6237c15d89bc86df2ab41b78bcf04325204014432387261bac12494e506460ff446f89ac8647029c458430581660a7c15a42bb91c225d404642158356067c0f6408b814a0004020805f011603dc10a84290575065e0cb8648842b029438580010082017c04580f901e203dc4098392814b0004052846908da0e2407b80f1060a0854191926513a21dcc25a8249002a1fa433292a9231a562c28a43238732277c0524215814a11b41828389042a274415d8469279e240c1248ad90ba226f419984db0d22506a10ac305080e00041c480f101ee01fc052846d00820e6410b893b06920852182c01500020e2407880a508da11a41ce830504921fa419188fd22a2452c8a390c707620dd48a943b18d225304aa288b90a7a52d21bac8fb09624aa2191d3cf10490c161c482bb00020e2407880a508d211b410b807f00820e74370893b2a1a12c41248305066628fc26d43058492283a10ac40b056902961c4821500fe0c1400a83990002101c07880f706460ec44b28583193202941ba43b18732000420380f101f201043a0882086eb32645df837515910c8e1cc89d10492199426d43058712000407c8711070a00041c482150732454471f80f101ee01fc124804120920ec48a1830512ca0c8c7e84305826a451401f8e3f03162f8c44381ed0216044c090890d1fa2144418288b28763000410a8399070a38fc1c480f101ee0ec44b283fd086a136a1d8c001070a0e2407c82150732451471f80f100fe01040db81b1229e3f4429187410b060ec221cc2ff2c5e24da1abc9b51f45085600a82150002102c0208389049203e403f80f701e20d5caab89d108721dc43b787732c2a240c49d83fb020a02ccab59621077e0d3c3f4843a86af000407880f90816010436d8217026a0d5c3f4855f07e51b6e00080f9070a41248a880f101ee092420580411276)))) (q (q (ReplayFast.packedGroup 6 0x55342de8dd3243e01a407b958f08c90bce203835d00d2119437a8547277209343c5921f0e5d054e18c800108ea4e340ed938f0d461a94266840700160e641798143101a054c32d865d0c621aac180899314f2281c4bb853082a70004058946108ca1bd406d8b7b0b3e1fac0a942f38732000423a938d03b61a8c352800b1046196c32e863105e618a4876942d142a3bdc4168bea90474e3c0588001009a0e6423a86a328c2208c2de885f144249d4258892890bf0004324885e9047000423a938f0a8e2a4c496456d8a8e14ec2b6853684fb3f5489b827d209920567f888cf1f4512c640a8015043612c240ac4050fd7005441141a3a692054e2cf8015102903de1fd82b9034606d4ab782ef298e013407b823f13c61fac3c5850102a51176006801908b91a26126868894b70c041cb4a278d0a14ea144c6cd051127c613b826f0102277e19c824093bb45ac539918a93a711b413b4581952609c2073c1ff2682039a119cac1280e2b0a0abc157046632622b6c5bb0b0215b2071cc811fd63252070cec926fd037e06f80e301c124a60828928938f4dfc33e890a92f31a646d689089253289c64c47c3a322143c8cd4405992a323c2d08c9a80f310142a640098f86002403c43a9802a0ea2318c40b0c611bce494854083cb079437946f1a8e2296a256c76f095905fe012817e8d0703449d5445f8de2117a231c68308c51406322850089db16c4276451d8f2a14722f6c3ed18c9097e2f6825e921f08644ee48b7801609244f84885801609244e94639801609244bc44558e4a18e2216c42d08a91fbe392890e8c631e94318429b842e0a6a379c1d9116d192e04c864a895b1dec442430d826a0c32176c4ad00e50a261ed828884ff519c13a4195832a354417683ca832b09fc3f78671138e065459c856116690f2e6a283cb0de5271e5988d430ace351a4a0cb1b27f512d64ef827088bb117425a440583c2079c4a043cb89821012150c01505410ec61eb83cb07ca333217dc13d027600a20dec2fd07620bea072c1bd02ee05f427e40e381ca038c7654187830e414a4b3c1e10a991a4e349915c861702c41858b550f720f8c7be42a1a0ba459c1508f7a894f11e423a84d5094e11642b6495b820a14dc29d8817127e16bc5be84fc90bf3bdc16348559542434a08fc2fd05f6047c95a431986321b8e058828e8b2f215442f8c768713165c64743198cca0a3c1c480471b9a15d49cb92072b5a06cc4b4800b0dc6183c25f8803097a156463c801506311b8e16a828f0712011c2ba86652b5a4a549cb9207060606940238dcd028a02bc04a8e090a82002c1cb895b09fa297a1d0c39d08ad0e261478665071232f40828dcd0aea294400a83a10c1e23ec0249611097e0c6463c43a1820a32642688a6b288e1f442d984fa871337342ba8665272e0bfa193c6e3151d0c6e1a7826e86330e848ae4317864e0c5c18c89c71f510c6618d83191f710c9e1c4896720f60c9c7d3423384662ed418d831f21051446237847900c24b820abc15717450a06000828084672ed4288907482af1bfc38091ee80db0204119815700d90c76599885c862f0c7418b831f1ff50a662958298921b243417c4aa988da09c2541cc670a950c2e1858ef488bf117c2a545738ae62a0a0bcc179013d2a9e17d840b068e09322dcd3fb0b711e063c0918692bb25748c443b3876623c40f749e18ebe19244f0480392fa2d6c4014aa5a4de06ea550cfbb0652405a15dcfd9231e414c8c590cd06520aea54fc02d09ce217254cc02f04f9038678580e11ee92a5623393ce8a2746447ee8513233512fe0058467097e1352548d23b1eed2a1e82c8313227910be233842e8fcb4564864915f0fca44d253fca3d288924de65685eb1b4d207e49b881f212e17f48494a738bfe336a25ac97d0969298620482f892b7102c0ad895a947f089c195844294430cf45e78a2085bf082c3e582df01b912c6365905c891325f424484b08fdf09fc51f87ee94b7002c6dc8488949b146c2c74a4b81120002523c26d0001207648e837f103915962988a4109f9061e8c7916b030e461a176c5610aca0bb208ec11d0a361414192908e948b284cab290fa94832c7429d4a3f8756234a51bd15d231e0c9482946c38d8642e46f18eec946b4c3477b4a31880e0e2c515c92304e1289e5e68bc714562f4487585a118d12896a9a892292170e2c485492d9dee2b623eec7dd1259037e8c48f9301be3c82355c4070d5616bc47c42998d760a62510d27705792876134825d1dc528668b691750a1645ba4bbc5eb1d5e25da1a6d535069a54a2508c271071e51ca507d04d22e2098c78349f58686525a4f5d0b313d32e040898115019d278625884af01a247124efd47308e527161168270937709041c7823c8373078c0ee81b8936b3bdc470429d84e20e3c14e49a184e20e3c491499b84e20e721a6c13b027a0d324ccc64908e922ce77290532316098c784475d8fd61d72411d057232e098c785430f813637d2185c82306160c3c459901904ae41aa4c9d22114f24bb225fc97d096d0bb61768b35097e2d32344c6890f1525f60668e2e92eb0934947878a92d31dcc7984939921a24e247cc77119bd20ce9278e8e88c7118c40448239dea0c2c47c46bf8ac620ca2acc55914491a660078e148d130ce434445018e921afc41142998d32) (ReplayFast.packedGroup 6 0x13fc16f846f08b20e2c1c8837306b90e26a6b905886bb22941ae82d486e70bb494a87cb0aad0d76a67881d05fa113c8cf872b21a50bce00f84e912110b7e8c590cd22d6414c30d8fe91cc2089a011c057005611ac2b7802316810b467f48ff1209e0af480b42c9a0b23fc48b842c7a2ea3fc482e42bda97652c2011c0150016015c015846b0d4a1a8c032826d101215bc25c8087080e172ca678023064e08ae05b802d0d3236b44d140b7a79e02da011c02b103e015c9e7853d0c9a13fc14b818305aa2074016822b0f960f042b881b5041a280429884e506f6113c69a80231a8108ae97d87cb102d015e4c5805700ca00ac040826d0486002c115948b071e0e444a987a329ca559c23782ed115e1dfc7a382bd030655c427f800b058e00b4164828f0ea614c42b280ef151a122c70442c794a20dca115c05700ca00ac040948b08de199408ec7a9053103a640f891d10aa023445c88c1245e21441158227209d023642a956110ed015e015806505e6541c121826d0102021c02b838f07220b442358953058e1e8c37c806f0c9a04741e0909905be02341e18dad04a1023640f84b906c233fc40e8555011a1054767866f108621043e788cd0d3618d446084d510a24f1421f80e912a90b7e00a8a1329aa2bd208ec4b90c9a0d843ac859509aa4f14ab882df0aaa02341eb841516123e648b386732486047462b42df92761afc16f42d188d6254c163800b29ca559c3c1835d213214c429d8a410aca2a340ae8e09034e0b4426a435d914616d437142f38fb20194015835d00ae021c040800b06320bcc0d185710a622904077855b09aa25f42ba87b50ac90d7602b802b08d60194043826d00161a8c266838906ba0e5a1c4c65d0cb618ac318435d880e4a54058923f051e1d4c20e8a2680af199402b898a85bf00540ca4057899a1a8c352806529160e441c7802b010e0204136824328aa541c0c1951300ad06be00a802c80af207c00582b900ae205c16f8be307760ec400a8f9880af002c15c84ff002a015c0d7835d05be0bec14f8473051d06be0c580a3016206bc7b5402b805611e2185c02d06b908ce1c4819599062c246504023887a008c42788912b0e15a20c1c93f02a500ae032830b005611d4a7286e90dce109450840c1a9ca1ba4531402b894e00ac060836103060e5c1198b7d0329060e18580c100ca0e2c20383190e961d440c144a780561f6224acf8d005901b638d812b1f9500ae01580c106320e5c205830b0182019426a806d16fa2a8c138834b147908ce060957100ca0e5c1168a3a805713fc060830b03461cc4032838b252a258c3d3831901621d2c00a853b0a6229049e8813f005608cc273838b080e129a119d1a7100e21744088443041a32cc051884f046622842d685670aba2e720cac64d0329113e37d8a86878f1164182430b81821992164c00b0162150441782fa84fb080451641d98ec21252060c06501821ea4ac2858082cf3f4c164904a8183019400580c10cb6197423c86a304e211d43d2894308ea2a4ca3a88b482a729841e340c180ca533c0a9847908ea1a9435180c104e21604a3a839706621bd442b815b06861e2c43181670d3211cc96a8acd26920fd41474167802a505c01684048183019423c86a30d4a11d40a980c104e21604a3a81670f15030627f806508ea113c23c84cd0972054c121836104e21604110827d0a6207c42728397138a00540ec80c1152e0f5c38188ab0ace50a468d936f1899076600d81d884fb019423a827100d616043be877909fe11e4266815304860e5c7c6833110ae056c4e2852b16f612cc0c58ec1002a00b4185827c83b307648b744d98c423c1a239c0b1008e20821aec30b209a3f54801913686173fc440a905c83b33fc482b415380ca00541ae86a314aa11d43d6815f299e0e2c203868b0486160448595d108e6054c298854509ca09343c5872f243e167c8cb919b1e1613648b741538f5a101c18581530ef20762239c4070ada14ec29b921f0a8a14043c5435d938e11ca0ecc427271e07644fd430b880e054c295962d084d0b1e3518fb10fa903de290850923290196163800100ca03dc1ae94e50dd2238407b835d29ca1b9c3d182cb2aee3bda032c0f706ba53943d182cb07261ba4a8380650eb214ec52083f10f9628d453e406581ee0d74a7286e912a616d42d7806513da1f2c5b5406586ba16d403280f70f460b2c26a909929ca1b9cabb86e912a60c2c51a87908617256c1bf830a86bb1994032c0f700161ea42a394570002133435180f70ade1ea4a30847520460b2c51a8465001a00640328541051e107403495950ab624141ae8dfb17d5156e0cd813e8a8f196c2ad4301a652179415c42f3834614ea15ec79705790b1e000847885333b2435740f7800203dc23c427d84fa45d20d1c753063103de07b839c830715d42534153a99e06d414c83fb0b761ca4092c647091e37d4396818281ef03dc00084751436279c77b8dd481ef054c1cc8001083e1074203800b099a1a8c23a841728c203dc09281a3243e066c034846502b6563c0f68c41058d068ea3081250ae200041fd880d1ad6050c2328acd2772068c2cf87ea824b06d414c880d024903de00084750d4613340a98399083e1074a67946105e603dc18044b1805a0c9a180c001058f12c416340f7a8c2533c20f841d080e)) (q (ReplayFast.packedGroup 6 0x49443782710ea21d2c19c815d07e63e34ad9415d90de08249358a30824b09c4010886f024a0e2c1a18632824b0084437827101660e5c104841f24d604940f7874d0e42113a092c343041249ac0ae40b3816603961248665135902ce01083fd24d6242c23b40678662090c00a91351e0a3f4c8b38a992095008601093ed00cd01660e181fc804304940828067071e32640108059049209c44e2834b002a02cc33282490e921d3c11740b3a88e14ec535406784e204940108059049219949498397099e237c37494668043049402c82490a8615d4322802127da06f2010c4b900b204941248543295e041401085750cca09c45d5834b051e251407d8049276a24ac0598a9501c9008612489f70cca183c326836104e221ac949824128e600541cb806703f22e942ca81f10041049602c824904e2049433287510e9607d415ac34b045f133c34441f580b209244fb8575213207d4a9a823704e20494117892300320824656863283eb049402c82492132090c06b80f301f6199413887510e9607d45d5838b071e0d2c10a82b5147a25d4b088015009217e4a238495059107d6117800d03e904961919535018e54740e18059049221ac2a189c5213212e41b086650aea0fcc267853b024a4cbc17a8015288e0b12191c059049221ac2a189c5018e426407d8575094a14ec129c015288e0c8a117c86d0482189c53f4223938a070cab6933e83fb289413841f1849224ec5848af1184207f4792406d9a82195469f40598446082402c890b00da2924213406d80b209c4111820912163554063838b283a090c20f843f08ce08bc0d781f1121a1294993933f0a6e094c6fd921f0bda17bc00a8d65094636f4036422f802a43ec1b9405980b248520aec41f076501664d6822307160824138824301ae107c1178059103e0ecc0d783be80b303cc10b80492ad6110406782ef1246127498a862700b20d04443815d08be5014294844f835e50344d4422f845e11d21dfc015089d08be138822f01e6088c1c58209283a0124ab580cf077e02dc4d743bf842e0efc03d888706821f621dfc0492ad610fc1fb91f702ba1dfc00a854b077e00b41fd83270a52539a227d0fb05930b2426c8fd71fe2188c8b4434186820fda220c5df0c2256dc4914223844626b221fc77b267d088e90a80fb01e609c410b84cf087e01ac314846708ca01ec1fe8681242a09c4121839717560054067849504460dca21fd21501f611d4024956b019e2eac1cb95072a924cfc5d58271134207bc2f587a32a66544a21ec6e929c903960728534884b14ec14186690fb9105666382ec8797133caea43b18492133c1d5c47513ee11921cacc95080a4cdc640435d8ee61dec3ab4223a1f61a7c505405780ae283a0d4c1a904450bb68af916122ae37f48ad422b848e0414115427d842e01ac014422ba5ca165a111d08323aa3c6c31191d2813b027424941f9826a2764451418999362bdc64a40e98b3626da055c4072a6a070c157409b875609f2046c3ab015607e453b403581d200ac04d87a5006a54bc3ab87550a5606d40158265011a0e5c105880d02be102c42b93010d521a140438aa281d300ac04d85ed080e1e944c18035252a35ac406952f0eae1074115893f27a21f6c0c483450cf619f44af409b805603a40468073006a0bb473d893f04460994a1c8397068a0ff40cd81b5034e07b4298835d132255ec04d899686bb00ac17680e904ca02347c6827081d300d4176893f044600ac132835d083a1eb473d84ad29461f2c07483990f920d1c1a2878b0cf619f448f86df07f50d760da83eb09f10bb6015822b2a5e544c111422b8056099401a800b0b7e08ac298948b09ce18444f2422b801614ac3088a28844700ac4d640e98f5a0e2c2df841d260223c433c8a30811b408c1ce4035805601cc01582650a7603a42da80b10f4a260c39885950a6e088c25c868b09fe0d840058397073a102c1219439002a1aa438f808d006a19e42ab85f70f7617e47bc8f6d08823dda074c5370a76088c27f822b0b7603a42a0802b04ca13341cb839d081650e4046815b2af6271425940e9845600ac1328537044613fc1cb839d287202340ad957b01d10b7e11682b881d312e41b08015152e0e544ab81610e0502361218331099a1a2c046846b04da217400a80e8845700ac11542d1920a2adc27e42bd8162553497d42238056002c3d682652916155c1114289ab1e0e62115c2650a6e1394a4542238c221a32032ca6700ca293a055c3ab04fa2c62046c4751d5e2a4c4bb95ee80cb088c51c4057943a3c7a015c02300ae02ac00a802300ae0194015808704da090c0058319011a29141b9822b08d611641e58288811b01940158023002a015c13684ff011a11bc22c84bd0513090c8c590cd231e186c37d89dc811b00ac011831900ae11ac84c93cf052e14ec1cb8f490f95008e0328243005609b401180150512015c00591ab010e25e48d391ab0d163d4487d82bd123a02344608851147d0b1e33c87d2857b207c29e82df05920b1c15e84590df64fdc23f42bd85920b448b482bd21950a26032802b04da015c00a802308de1164121868b09fe0b7c1ae800b0c9a1cec1cb950b27720bb41b9898f090622946998b291a7a1c4c144437399320b2437d82c686bb002c032802b010e015c01191ab05e6090c136868b002a) (q (ReplayFast.packedGroup 6 0x23c33280a9044a0d7c30785e70bc614ec5d68021045e05f4ab5817711f213eca728912845f029c0548287019d0896169808f0c1e179c2ef86650b6a08bc05081b3034203e405480a7044a033c1a0866901ca55bc4da422f811e08ba1a9c35312710d7e0478f4886a354d4041c08300010b4e307802b011e0b4c685866485a71c2c0478319002a1c2c06a81b10d2a229a047c34706a2183c04781430e160b4c0da801510e2284c69242d38e160d7c168c55f1931023e1a3834106a21c2c32e86a50d46092430785e3011e04ec000826f058208841b884cd08d60db485281a7036a0fd42988b17045a4f3c169804f05a10d961a08001048613fc385836486db13fc1a0800104861c2c1af8365802a0dca047c3470e1619740478b43048e282464c835f802a0dba047c34706820d44021865d0c1e179c1fd813f101a35ac5468a410f8e13343968df5011d0d461a3834f802a0352169c26f06a20d3c3c582d307f60b041fa43478492183c011434184ee115a19bd243286a4f5201ac24900690b8649084ee827306cc2c9410d8d6e043409c42dd8722238a16bc2e10706106a114c00108ad051603e800081574d64000810280a302ac09a82c90412000421387ab0452014406180c5018e27f4487811902890146104840701fe029c0cc80508453082405584270f56000409a82c9045227f419180ff05ba1f62114c2090156109c3d5813b0fb102ae06e81b104520b5c09d87d9000208241c680ab1ded0b5e0008209036203fc06e82c905ad08a60008209036203fc06280c303862b1406e82c904520b5e1d289fc8453243c08c82d681bb0b2410480dd000208a407f8ac50386030c062890f066e046453e82d785ae3e7a19bc001041203fc124813f13fa0fc419b422984ce03720a2c2d707310376104834106460b241048407068200140a2822901b90d0609a82c90412030c06280c713fa243c08c84270f560e6416b8ad88647000408342fd836627aa080ca4b0201079607981e5019d0b762038125045304d400082c90412101c114813b073227f43d580ff024a109a164c2c9008e4852164c043080e0b7417e824905920e643328143001e010c02381c3080e54d41048ac50b9a012c008824925261e9c1f6874b213210e436d8aad06be1bbc6fa932f0ac90bf6124804b0086011c203953504122b142e6800d0f5656141d542ed880e0b76a1280588593011c12492950cca4852114c13b027a082420389fd01fe07940538228856b41cc3938f80855b0ab43588cee855b080c474429d99de2ca41bc8c948517364c6f2828b1c4908d61b6837918dd08be147822ba1324852111ca4b26ad07f62918ff083f31e2c1a3895083eb1a8c2e5410b82163c320f8d13d1e02098c82341c988c6172a0decfa31fbe098c76841a9869608ea0bfc0c51c0905769e286870559042e0b08fde81cb042c081802100b20394085838f04920cfc102819924d227dc515410b80420164072824902ba04d4085817f040a35541c789f703f905fe02c8021101a03940ae8135021609244fb838f04e2088c120415d8492008402c80e5071e04940bf89f7040a05720bfc02101ca016412489f7284a0fcc1c7857506fe05fc33287512b0a20341d8417f8096183c0bf813e824b06c44f540e580b206a40729539024906a6072847901ca040c010804b2989039602c81a901ca06f410281c8837b06f407281a900b2008431b9507052a07c4297931b1b7a1a642678a9c83e30814a9a81be837b06a402c81bd040a03940e4cd55053906f60d48021036a039402c94250096541c79b81bd2752544a0ded507036a3cdc4b0804b06c903960d482050042011c07981e5014e06c4002813501ca00a20d4c021035227ac31241a9804201640a1880d284a0ff41f987a30e4656143aa852f29ca1b9c1e5406785f61f6202cc0670206019c12481a913ee06f4104838b00b106f60de8067051d06f61cb81a9049219943a58751138a0ad413841a980ce48520c3c78b069627ca0aecd5503f9019e03381350042011c124815d03520cfc1098665040a029c0d98731156a09c494981070de617347c6830f13fa0bec1db8e0902324ed40c389bf002a32cc66482ec830f156400a81868353019c4d6415d80ce04d4010810b808e03cc07d89eb03ca001444380e585de09c2033c26700430084033810281671bec6a740678042019c05980a9040a090c124827110de2ad4a9c8107252a085c2e689fd021603940e485b5024a00541388495064d03960c581b707de27d400a802d137e463c4ae8fd905ba414a059c0e50042019ca9c80b3024b284423b40b380ce0084a9c80b3024a0e2c25a41258492019c33280b30c2202a413882170042081408389fd072e0fd47c6823502fd02ce03381b7015209c410b8021040a041c43782ef2a72092433280b30716107c0ae83eb13e6110494f87ff262902ce124866507ea3e3400a8495009e006c4d44067804202cc033838f284a049423c83f7280221bc13881350492035c02489fd256a0be4082822b037a51cc4368879035106f602491f706ba15d436c4067824a02cc0108066835326fc0d4406784e221bc9498f8d072e4b0c082859700cd04960598125284a0fcc39187a3071e09c419c81bd12a6552417e933f292906f609280b3284a0fcc0108a1f2ad656ca092c0b30042) (ReplayFast.packedGroup 6 0x269470b80090ff50e6e4f491fa86df012429693150bbe55bc1b642978b6a16cc5bc4097a90e152c42b89a30a9a0a5c3b88779012e076c16d81ee826f1fe446487fb00760ca435a813706dd0c8e191931085fb01f417e42d783f60b5a1b6c07d08e50bce00882f284ff17d413f409b899a16aa046c09b011908fe11f85eb042e177c58f823885ef4c6417b4365921609da1afc04109110c0e508827680f7081403d42db933a0b6a150c5ef154d09fe2f5835e84b354bc85141c9809614b498540238cee008a072c0e50725060e06c80d48243082420380011dee070ca9a888c822b183c5af40ad802a3f8a047d46d0afe17bc70e84fb015a0482035c0412b590196124800b039101161248045005601943a98b430b6a1d24035865b001619743d28709030614dc3e58801022a0c0c1dd808f1931060e0328045049200ac295834e80d71e940af82490056002c23c84750e2209fc351862928ea172a032c249008a00ac32e865b0f4a002c29882a104ee09bc351808104420d94265818306e20c0c1d186bb15a50116035817300ca119c554865b0492002c32e822106e20db402240658cb60924005865d04b201948fc939d0cf60c6e46a82d1914a0b361c486fb08550a8632d865d0492002c12c87a509be139ca45406b80d60b3432e865b0f4a092400582a109be4e7c18d950b28e50a86168865d0cb60924005806b11fa0194351894e80d70b34168865d00ca196c3d28249001601ac18d86a3002a096415085f706721d2c14742a18d761af429a802d0ea6326415086fb14050c6e124800b04b247e423b826d01a901ae3d2806b08ce0a62166c2710cb60924005865d04b21e94236846909be521ca45406580ca0b32168c7870f4a0dc41108aa90d5d0b3612480b10b6a197432d87a505a21a8c33c867d0cf6005416681b103560fbc19681e7073624341a2831a87371cec124800b13ca2a7c51442d18cb60924005865d04b202c42da87a507360f240d882cd0bd64e5c903824900560c0c16843c984921344058439b849202c4024839b13de0f242da865d0cb6092400585cb11fa117c51e852d18a10f26124865b00161974022439b849202c447d8e090cb619742da8dcd0f4a076c0d281ab059a17ac87684fd0a690d7e3768696859b0924005835e84ab011c05740fd805201a433494f701f907a60d9800680fb358c166806503d21e0c206840700fa43842a79455144501f672e825500fa293212ac0a100fa138472e80a100fa0f2471e82cd036601f42c7803f0812101c12a8e4128fa1fe4464876d0e620f32166c0a100fa0f242c7825509c2005472e8e3d1ca214841898ff084ab090c497407d80fa102c203800128aa0e6c22b407da8aa514460e807d04aa07a43c187d908d2154212ac1e90f0614b42a7948a80fb0dc4110827480cb101c032807d06e208841374065a8ae09543bb824906e2102c3c1840d080e1c147348065059a1fa21e5d3b500550ede655824914b90c8e063832287570124ad641df8b322fc20e6c1cd14960ec40ef83bc839b0eac1d88a4b077e07341db43bf8c1e007423c43b7a8ae092452583b12c221d443a58089083a0fb40e186db03f23bdc00a8bc501ba00b21d8c3a5149609241d88751076e183c22486052c2255ac2ba932f04ce084c0448535080e0fc451e80e507ee363c27e43bd81ca09da1dbc3a50762099c29d43b184264a4c1d283b114960ece026839c8763541c45143a584260e9411083710e921d3c19c85b5149603941d8954911e6190411d9401038602221d8c75325260e721d2c3a52c2e0e941d5ca4b08ad0e963a78a4b074a082404443a58e9e1d4c525842701110d4e0f683bd06a61e2a18bc31719310dce33884bb0c3906a63bc8771067206a21b7c6b529b10db647e854a86bf0d5c3ac866686af191438e4351802a45021a6c6d313120d5a011c2490f7a008a185c13506990bfe1ae806285a70bcc3b342bf8ee23832145c00b002200646e6875a850f0a1c6e682fe850f2a940e04281a88e0c2a139ca59184a327c651840118f508be9eb844281ef286407b87c2844b09bc00041cd83be03920bfd2a70ea905de09a873f241500861218280803b183c00e802b004103f62a8854d0ee21de42c8894881eb11ac1a0408f8b2e2822010c08f0cca008407a8143069d03d6307870b003a023c0d1853b148200843e58340809b0394a448270803b292c026801d011e19943a790992526022603e80e50b3a0e72026c021068203f407a800104de08841b88965069d0076047804d003a013410484070042183c2ef80892a0e5524a1287ab0f160004374817f07950226026860f011e0084203820901120e2c00085df002a133c23a866502fe11944b1958f10ae48dc0e189eb0a7612c2044c39901120392026c213009a01f62059484809b292c109808f01ca0afa010c08f0cca05dc112835f05a6081430785e700fa07045d681bb0e96020c026875b039a0084330839c839b115c978827280fb05dc16985e706a205dc112835f05a608140df8751039a08bc03e82cb073a0166044805880fb0e5c1c994e50dd2039403e80f5106108be169821394960d020e6c40b28aa2bf41cb828a82ef08941af82d3011e179c33280f90152029c1a081770426073447c94e5045e1ddc3be8758845f03e407287c1019d05de16980f90682))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc70881fd0cca1cc426e882b087e24d48708ae1028d10fe2e185c10b4d063600a81fd0cca02c47188e090b6623ecad6806b1ca6391c01580471aea395c9b48583031907f61c2801504923844058843f1c864e3c26681fc831b06346f041fd8b8e170c2e0949d1a9a382474581fc887f092405885c70b861704aa681b11ca636d429284cd293a1dac6a68d4309ca16321c2c01512990be62e385c5113d0ba617c88fe856f262c1e78a5484070d841c2836b0dd6399a0fdc49b192d053e2f5857c825f47f423a40d981b21aba060c0151c5100360978beb1a42292c00684cf092a2b8c2b38ab518b60ba40a7400d801a080c0fd80c1087e210c45682b71202349a0fdc0c1001a080c2448499056e07ea24ccc5d189e0f7c32a83728913292c06484cf092a54dc5b0443f8f3e0b5c20c8b3e83f712240fd843f092b130c328443f892a0f7c48a843e892b0dcc68a44898492201221fc249002a0f7c59f8383100a234a20fc21b160d0e862ae8d1c81830304006812f1496103c1d042ed805e041a101c2491a4507ee10181fb16750ade124921c84eb2c8c1bc8c8e825f292c026870b14a9046e026827481ff292c02640c7825a2e1a006c00d00a3292c1de400d801a33a45d98021018e01440a140c7801a2ecc19180c700420e641a18c5b049231643178fef1849031e0068ce9284a2ecc3d58c250412031c00a821b0852109c90f8c2d023630c41759046818f33a4a12800d184a2c8c5b0812b02862ecc00a8a68801b33a410480c7008604bc0068209018e509400080ff0f5610fc2148427056e55ac177841e801b082406394250f5610fc214800d083e0ada021c2d90086011c07f412f99d204bc0638a4b09120bb41cc82b70686005453a4489951e00542c1412f818e08241248a4b01fe04bc4e88091252511fe00a86551f6d10363748687256e11643d88155081a13c2239d3f71ab5023e289808f1fb6142c05643ff800e1d1c3aa43158aee402c056421f862a087c056831106a1087e18983fe83a73c0c82491550062182c0e9821f229a1fe492188c90f35023e289850d0a4a465203ec07d011d039603e80e4855f01f415743fb80fa0fea04bc07d012d118e03e89e8823701f408d435380fa0d4a07ec07d01f90b6603e82d8877b01f41de406580fa019209cc07d02710cb603e832c83cb01f40f2417780fa05da0fac07d03e9049603e812483f301f40fc415d80fa05720c3c07d030d113e03e890c882f01f420b444180fa2092141c07d05050dd603e8374833b01f40ce407b80fa01ea21cc07d0a31085603e8214885b01f42e5442580fa28f2211c07d1169033e03e80ce83df01f40f7441f80fa13aa177c07d05dd107603e8a0680d301f4034441b80fa2542126c07d0499103603e8586881701f449543f780fa1aea1e2c07d1231001603e8004873701f43c541ed80fa07b20b7ca4b25c503a60b780e885ab036c272940883fb176466c83c519f1059e0ea916102ce455c0fe904a851b19248e28878838b27e499f41af8ef207120a4c07d073502461f880590f4e0054a00833f029206bc4c28bc501220e3403e8bc50646559c27541af82920fc41fb95630aea26f20a4c3f101620cfc1fb940100b200540d78149126e558c191857514f60a320d7c07d07e210743d38bc5192e0c8c3178c99071a13ac21f881882930fc419f81ae81230cfc02c8015029202444c2414980b2000400a810b15e502461cc83430645016603e839100b20e441c5809119762c042b38cb881234a540488af3141a0e445958015157202c405183e305aa2ca4260932d1ee616542cd8b272916139450d896702910b5600a8143025a3cba048c391002a0b545448c99252a2e4405880a302563cbc0a18c9917220f8c54480a31a7e005469d93db265a3dcc2ae859528561354697845909ca587404842d588160e4416a440b8716159c00a929501622e343f883e302563cbc7b583ed19a64f441758f66881304b40a181d486c72bcc1b18b00846b08d441a440788462bca200c01d0ccd0d6e2b38b8c825f1b2c056412d831604b4591812f15e504b6095812d191d0bc600882f106b50ed603984bc86d301f44f743238486000477b4211a8e6215c97641d5802a3f4a03fca4b08d200aa03bc7532c0d014e8c5861922ed00be00a80f10192031c07981dd01ae0ccc38b83b5137a00bc19186490bd226ac02a80530062098c24c80770d221efc9238da924ce4612029c3b5018e00bc32489ab01e6077419185e9066626f400a80c90186035c82d902d0d2207542499050805f03c438b80f3066626f41da89ad002a092406b8ef700fe084430d805306d2416c81685f30d2217eca5f863f0a9225ec31c84c7117201243f989fd005e3e8c8578119208e1ae482a436980a6186c06b80310c0201dc78a87bf0f8a48bc4618d870c6a0cc437c83690732136a03fc01500fd0ed603e80f1077909f60f5827c86e319f4aaa424b840e0e4a004c329001101f600a8e5d1caa377c03e8db30652182c01d83710496239c3fc81371192393ca3b94651c7901f603e83b484d71bf41358d8284af095c4c043fb835a02642bf946d011e38742f78424879b058478243c98c7a10b2157c349055d0be6886880e8237092417c88f11162046c2e6428d9f463f841468fc4810b26542949315001e004404240098076) (ReplayFast.packedGroup 6 0xda2018c5ff088500160198147000a0e146c4803108da35ba018c147000a368c1318147000a00cc1c28da31c2202cc6d2860308ce1bec6cd8d83248a0be2002c033070a02cc70885c70092001401e84ff08da4c5423385f911b637ac71580410df6147c6e88dc91b56370403e820f0062098caf5861900aa370c36483c8807b00cc01e8005070a3844447808b0132119c6e0409980660e142338e11054e22543fe88d1111e37ca045ce11007a223c6ca8385006611b46bc403d800a0e140198dcf08ce3a5c01e846d1afd00f62e285c102c2387c17c4005800a13fc04c4005870a00f407d80f3000a00cc024808b262a052409c84cf0bc2029c0cc876b092603f204cc4ad007a0e140198e110b8e1704153888b248e220426e80990a5a049a01ec033070a11b401e8e111b2a010626b8505033900f61c2803308da01049238467007a22246bf403d80660e140209247013214b402493150bc64b1454a84670166384417c8e991d2e04642e285c128de37cc37d803d0ff6224c2b4851721c23a5204cc385006611b42e28d7b1d6238642338e92808302cc0208eb31bfe0a8c2b88e72808322e43fa8385006611b402480b31c2214b408c931508ce17e42f192c5152a010404c803d1d763a6437d82631b0502661c28033009214b498a85f908ce38447038df30df609ac12b8d831bce3764121836e808335fc6bc888f0a2e43846be403d8546533473b837f291e398a019ce11008200cc6a5818d006700f40fe8041013200cc15282fd064a08bc02395ac864b010404c803d00660a940fe82fd008e02cc75c84372b5a3a72117ce110c12110c4249249016608bc75084871c6d0bf60208099007a00cc7088445016638446e5822f1ba102660fe8041028e02cc70885c30b8236647468e850e6e026444e88ed0b51026670880b31d1a01047428d731cfa051c6cc81fd0132231c0d8846281333844923838501663a340208e851ae639f401e85c70b820be473c84a10a76350a01ec1fd0082051c0598e11007a36647468e851aee02646b9806b1cf9026601e804108a500f6708851b090207f400580410166384417e8eb91afa00f46e58e03007e10dc74e8099118e06c40cc81a5000e39d41e28739064a04ec652403d80820e14708803d08d63a5421f8eb685fb02cc70882fd1c1600fc1fd42fd9c22182417e44819c2218240208147016636946d0852105fb15ac450884c83fb07f424082fd070912060a38a4b1add07f602081fd0929118e2628dee88a7352c70841fd83fa114a117c609045d07f6708851b006638445a781fd109e22842b58eb688a700cc0598e111d7214841fdc1fd1d750bf607c80151ae90a967088609028e02cc6d28da1045f08bc2b54127899e350a020c49500820a941c282fd024e00cc01e8d70824f384428d81fd2a0a213c44884991ae2384428d803d03fa35fa020c385054a010409381b308c604fa093c1271c22146c1c2846b1b82223c6e741279c22146c1c282a501f2002c02080b3024e00f432c81fd1d763ac421b8e9f07f61bc2152c147054a3662222c5270b8a17043b28b4e886f397c4308444854b051c6c481471c2200fc28d81fd1b45051e0a380b311ea0a94492419d8b8e17140ce885b086e12cc74b44378b8a170437d946f0ad23804749419d8b8a17043db889109ba15a437d8eb0828f051c0598e11033a3a34233846d1d323aec6c0946f0bfa1bec92388b91b06098c705419d828e38442e385c5033a1204744846d1d2e35fc02a845310b621643db889110ca36dc74f8499086e13fc28285171b3a3ac44ca8eb6886f137421b8eb0893317142e08dcf1c5638ea240c4671d1106760a3819d08ce12520cece11028e06741528df2833b1bec30185c70b8a1704a37861910b62164923889110ca22e42b48db70c6a13fc28f85050a2e090c240846d149636fc742819d25a1120623a848104c635ec31b8d70890337dc70180851bfd051e708851b028e10de2e285c11c6210dc695418d8a3638420a3ce11007219640a38eb08167063424e8e110166128c0c684a50902191c24c801d0cc512662e385c1099a345a240ce110166128c3048481093112964838039128e051e28d81fc816702cc70884a5108e051c25386fb128d129e2e285c10ad2222c9248487124d051e27f851f25ee051a252c0b30c1e191c302811504921e9400581690c8e183c30291f9129902ce3078e110b8e170423384a7094a191c30280150d161a942668e57116e05a405944a788ce17142e084a71d2e1bec25a8569111649242438e2c896b13fc28f92f71b81129e23685c70b8a129ca3784b388a601546bf44a790b621644488865090e129c256c0151cad129e2e285c10df615a427f851f25ee36c2252c5c50b823a7c74886fb28de216c448856909fe147c97b8dc28947252c7088e890df61704251802b0e1634ea251c5c70b82092426786650ed610f46a7449d802a363224dc6a32c2107f62e285c103f9126600a8e48887f541484e946e83fb181ca82418d802a25340fe949d099e06320fec18d03fa1994244843f092b0054723443f831a10fc70881fd0cca171c2e185c1099e0ec46a68d43002a382429384e31b6910fe0fe8665031a1224423843f129512261d893b4887f384421f85210a1e149c49a882b21c2051a21fc927090e492442488671142)) (q (ReplayFast.packedGroup 6 0x1aa402286af11c609bc13b84cb00be11ac12089df0bd6189c3908a42813b020c06288e3005e4a54a7389690d4619ec0d8809c8087020c06293bb0086020c00a86870cfa00bc94a957d15fa0dc425e914a8087010c07e80fb04b2020c07e80fb018a238c017800b008a0ae4118842d0fb103f616f80c481f7010c04180fb01fa04163d1817e81fb4a5457e80fb0106136a07dc0fb018a4a5421282b9046203f457e802f0aea1bdc9f38083005e306c25e8015229503f6041870a81f7020c021802f000e022e47c94330631010e07d939f01f603f43af808b0b6a16cc0178731031612f400a915d20a60cd41518e1b1b9a4634021857509f503f62d99327092103ee01780fb0f4a4f9a07dc02f018a022c1b885b50106002c07d874901fa238c32e865b08461f6207ec70b063103ee017808b0eae54bc9f3408b8106031494a81b70ea609bc385822d15fa269a041c10d020a0fbc04180fd252a1d443a5808b0efe07e400a802d072e1bd442e408b820a00bc212808b295e00aa045c0fb020a01ae212866b005e4a5400a864d078201ac04540fb820a03ec04180c5005e4a54086865d0cb6046421280150d46235416682b08233002c52d410d81f64852082c28f01f703f40179295021a04141f781b7023e025408c923701f6049c18a8cfe824f104429c40fb820a0fbc08c9237023e03ec0db92dd021a020c07e802f0e62062c09389d50272135491b81e70952154c3ec4139a46e023c50b8042824f02542084119823e0254017841101fa005408281b701f60314121818b0231047e082808301fa4a5410a839702b60d1400a884a82330b9c140410581f6001ca9e808301fa4a541cb8327020a0a5c28140fb821a020c017811901f6046e3a883188233020c017810d034503ee017810d01f623e41268543005503ee041802f252a1d2c0d580fb073600ac20882c3081503ee086923301f50436062802f021a01141e54111821a031402293b5005e37343d2929511f225a47e0864b093e1c3c6fd8015082904363d282ff27c61aa2041c015021a03f41b0802f252a53944a986e9022216542d985b50ea613dc041828e82230434017802b005e0434a7280c50dce254c3ea80fd0f4655241c788f907de106c0168a5114161ba494a83610c0a382408884fd0a6a08ca088c60514a2006414581dd0db210bc1d182ba821b03141c787a301fa0d8401792952a9253943c982bf25ba1ba41f78595036e16d420d801512ae0a4c016851f08420652083c2ef04e103f607e8099242903f6017802b0c1e4fcc02580c5005e002c39892f702e613fc022813b246615d430284bf10064e5c00a84bd240e463c8299181227246248c3876d10ea044207dc02f0055031611492950726030e4e7839c816718b42694083a76a0d343e88327032a00cc5284043a0a63f643c0918e805f030c02180b3005e020c07980a70152081494a80070132085406294e701e603e402680e507660d144d988f30f46267439081d0818b020c01780f9018a115a078c03b02190316041802f01f20ef2061c0430762020a021c0b3005e020c07982050492010c2c480c3276a15d41ba8252818702cc1028589005e020c0798043014e02a407c92950e62001ca73819f042a030c33489b3089e039406285df0bc610e499f829b023600541b58245005a023c0e940c5805e020c05380a901e602cc0038215040a010c06189b30b12113c98a82528187179c10c8015262a00b4a23898c81674a54017808301f206dc0d985b5015204d405380f3050619a44d98205034202cc07282bf28661f62059c0f301f209243a485b913ee15d408f80e5020a100cabe933f053609dc00a824506d632bc5e040838492020c11580b3040a292ca8e9535018a030c0dd80f105f64bdc90a40f1849240fc90a4083840a04d404180b3005e4a54236899f27e60d0415f94e5076502ce05980f101ef06d41474083a40606fc041951c81e30054525951d240654d4059921501920fbc12492950aea0c3c70481cd25aa03dc0068d1f19d20ebc69040b3816608dc5259534816700bc25c92950b2a16d400a8a4b21f62c8c0b182c4805f00bc0554099836207a2017c0990166122401740b3813203c423c4099840a292c083406b87de15d404c83ef097a4c9c2ba874b0ea2002c035802b0c0a183c9198683060a061c191933d05c501ae2c19207036205c41f0806a81330cbc829920714d9022e5288a57192e0b94640406b802a10aa02ac249022a00ac045870b08de0154035845908fa27b428889c10fb101ae04582490c8e015423e849280ab022c1248115013200ac385806b00aa4dfc059809d813a2352059c11508de00ac38594cf0956116407d887d132202cc52083f9041610e4a1a40fb891615943ec40b390fa264429987d8813b229c3a18483114a0e1c61d8a0c8133045404c81b5049200ac1a740998b7a533c08a846f0132191c2d887c71d1e11640ec409980aa21a2045c11508f101f6237821104490156aa482490c8e19ec9338115002a00ac45388d50712229437e837b1995005e3238249001619743a986af0cf619e44f2848f14de027441995ff04fe58ac00b829904f501063b787a52a2500ce0198249007b00ac385403384921cec6e6854101621a8c3d4800b08da01243078279115e1c2c1ab87050596061c138824b05c2) (q (ReplayFast.packedGroup 6 0x53fc3ad4053802a0012018ca090e160c5a002d18f00a600c48c586fb000200147ec905306523264305851f04860e3c4d287f9026e23248c394591d99014e78480051fb2414c8c5800982c2147c0044031800a3f648a586ff064239c2002d18b000a1bec8c7400580620ccc9f991890c9a01fc033905323161804725918f11aa4ed42969187000a1ad404e94690dae3c242348052813b235404e9139022e429451b40058ff21fdc46488bb21ce175c31a87350e66001204ec03100fe019c829918b231e1804189945911ba235c3fe88bb28d2360c784846922ed00c6033916b20a6089c42987fd007e462c018914b04c2463a018d053231601fc01890cd148e11e2018d16b007e186c018918e80ff090c00088b280cf3a0c8c785170a0a46248c393f321c226e2002c6150c2e0012018d16b1d0600c437d92ac807300e4481802b0c1e045400594cf0cca05cca3089e51362019c04e807f032e4dfc39d8ef72bee077c06f8a32813b019c000847680cf240c005802b022a05cc33280390096019c481800b0056183c08a946102e626c4332813b0b3e533c4f2937f0072012c03f933d0e76037c0bf811707fa132404e417f90060b6c108413b9206002c015860f0cca533c4f2937f02e64bdc01c804b022a04ec401817f00fe060c108873b2261060e99e802a82ff00ac0b9804b0016019e03c873b291500e6481802b0c1e002c2b883cb082202c427f852d299e1994a3086670a820db44a09207006612349c783970e0e0d2442b8465002a1f92013c70b004e1d4c1098318804f009c32d87530e9204d4385865d0e9e00e403386a308da0ce42168457008a1f6201cc2490071009e32d870b0cba09243a78027007347e4357914b10e219ec452402780721acc124802f01621d3c39886a307ee009c00a914522aa3da443886d48073092401780b10faa184c00a868b22a245148aa8f6910e2146c01c891682e3091c3674099813211d20b4c7a31305059e3029233095d052639b8d3081a3029c4d98214819b102c5d5829e8127150c322863b13ee199423394af08da1814086816709aa10bc24b87b1019a0344208811b02d2005401783230f723b1c7aa8f711eee3dbc049814882d352bc33289f70a86191423386050f620344554811b9376046c0c34167821a150c32285f10aea1994a57846d003a059c0e2804d02ca06a4212929282cf04342a186650c8a52bc5548323002a059494983ed0f4e0374150802d1789059632f839c821b11b41a040c5805e1992046c67d018a0234499870b07220c02046c08d0f524c040198249001604e41fe828e818b1ea49808249001604e4a30408d811a092400587a902ca4c02046c0c50cfa0f543d4930100661934124800b027217a42f085ef049a294c4e1923f060207740b18c41283a16c40dc811f07820054046859504421ba425c816719de104c41f88271972509c0864167a66e2afa062c7a9260200cc33e8249001604e40b385e90bc217bc52989c306020774a0e870b00564bdc98a81b90022054c06241678492002c3d481658e160d1c0b4416383c61e620adc42901662b2a0a4d2311b5d051e00a8fd0827305943c940b384860c8c3d595492a0e02ca093c24304be4c0411d8322823f18341b082c10d2904665be948c82231cc434586650caa03d400a83e90f1d043600a8d311d0e34a2082c045089903f62cf9461153503ee124937f14e103d655c835b17222e3407a80fb157215745c48563170e04444ac810d0dd20d8400a94e501fa2c2408241118dd2111ca7286650c21043625c844b13fd04165bf87ab2b0903f62ca859f05aa139422f872481f71c2c5c840f597221ea45c68ab90aba56145c440098bfa098c004403b8df600ec19489a527121fe42ed88c90fad017611f832280b751c402e805a81e3092401780b0815f4e341ce40998ca6119c07a80af099a11ac07882490a8200ac04c8b03152616fc4cd4099805e092407d839d22620e5c04c824304e2056c422952f002a0ee4a89870702cd03ee3d68c7f243e0d9414440af899a11ac124804701f61c4405792ed012a4ca413b843081f7119c0238249006a1a6405740f780660992078c0f1099a3d1c7a840f18492150206ac7d50ea90316124800b07ea06bca89409d84921a2c64c8a050ace0eda02dc05b042902667c6899a80d301a47a3408fa27e416c1888fe081171bd4a454005800a232a041d21500d706c44d64067844a1c42031c4b90769010e021832b2099010e01f803b1fa900be0178043036603da021c083069d00be0218083018a00bc005806700c601ac3d288e304de09dc02f808b0746060c20b408b82220702035c067010600bc02192952ae20352031c0670086020c0179295000e539c08283ef00c655c42c1806b011648dc18e408b8106019c0178043252a539c00380632ae2160c1f783c10b92023c29a827280d7010c062800707de020c035949704dd01ae0338083005e010c94a94e700c655c42c181050e62062c57e914f22aa41247e891330c161494078406780ce02640418105252a1a544d340678086027404180c501f6022c3a8819b034e1d2c13781ef11ca019c212806b003a5842033c2ef005e002c37a835503da0334033408b813a020c017808a81f7010c0179295013a55c426a84bd0d2606c446a409d8086020c062809d0f4a) (ReplayFast.packedGroup 6 0x1c602c89d0807f00bc07a8a0d005a2cb401e8acf002e005402c80b101461c047b4403d804200f41c680b2807b2bcc10d801716562cb4317801520b100b601e802d161a23bc01e8a4b0f460224385403d802e28340168b0d005e03d45958b290f4600f41e083ed265a1654038809c807b005c532802d161a00bc07a872316523ab44518011005616540608077162100b60178b2901ea07dc0b6801716561e7400a802d1646168c01e8ead07822bcc096929b0f0a1f8425c8a6518c620f452580c927e2496c588403d81ea00b41e8803d081203d201ec011164600543a98d2c805b2ca407a839f2ace00b41e8803f114600f41f9403f802e2cac2ca83a5265a283201ec0110ea61d04520813f0e160b2401a402daace2ca407a801716563ab479b83c10b2a00b45888933265a2834a12803e805b0e7c20783f2802f005c016803d07e203d41248a0d014602c41f68af3002a3cd410d8acf05ba2cb479a820d1ef6332c1948f690d5a3cba01ecaf3002e4e3c07a83e3002e4e3c12480f5141a0054058837c805b00b45978af3002e1eb4124801516864e3c594803501ea500c1f391610b7a16ec01e8acf00f22cb4499812680f31be41cc93b9291500f600b802d271e2cbc57980f507ce0054594940322c216ec5a1877507163a2c203402d96522cbc57980170492283400a802d040e03d405880a324563dec59086cd02d62cb2016c03d165e005c3d68249141a005401680f5014648ac0af8b2080e300d4385403d931615bc52a402d802e0fac58683c1165e2bcc124802d0b2a16c4aa68b2702ea00f42bd84d70f8e004403882930d9a2cb4a0e838d007f02cc567403d8e2a2bcc44d8897106e23ac1d6845b007a2cb2016c01707d62bcc0168079049215c401f4079a46e4f4442b8450807f2cbc5798015041a00fc1bd402d802a14d491b802c80cb481c143403f95e6005c3668b2d283a2b3c21480b2807b005ca0e8af305d6056a01ac0110055005e00b869504061b1401f401796522c4400a9319108622b43d08249141a07fc00b948b14aa00d401e85d50972263c2308459002211ba01ec5950cae4ee42729435080d00d600b8a5529162ca4588893d002a00d45848595007a19e4a7381f5000900f600b948b14aa1e9449e86a90f4a0924008842d008a197432d802b058e108c22b816f142900d63d282490972263c33d8131244a2df460d81050472019200bcb29162200543d49549002e53944a99567061a1b9c06a83c10faa165499b84b90899005e5948b11002a4c64421856f0ca2552459287a9107220fc41380170b2a173ca0186570e16541c165803509da4cec5808011089211eca13809b04422c8419e939115bd005e3d48843115a2c4459487a1049228340ff85d509721a9c00b803c80e3084c1a08469002204340398015044a01c402f800b000a12f46e6835e80e3084c008810d00e60054002870b1dde29949ed838114a1019e10e84d4808304b40a340338a7e0522011c0150729004600b846d01261a2c35188850046004422b804100660e6420b828e8067010400b846d0022115c0118015006610ac19187de8083005c049824908da004422b80230d16221425c860f0c9a03c405888fb009247f42a0946100662f8c19187ef0fbe03ea008c01708da09dc011801701261a94351846d0c1e00541388033008a132c97b93150022054c2584033802e024c124846d00461a94a6787bd28c21914126834b0dee00cc2a0827913bd00ce00b8467016e024c01181150d16221400a842b0d96112403c8173005a0b3464c4023802e024c3458885099a1a94351846d002a1be4019808d0272533c3de863b0c8a093452986dd0dd20d041b0842b004609c41c88187003215f4147402384920054269832312e225cc5fb8bc517d22ebc5ea8a2f17da0e2436386d10cea05442ee861b05d1005e0118015023621c408b801701ae001409988a48047046c1b08117002e035c0058015000a183c3268133114a04dc05080b1082215040178095299e518401186670db2137c9bf8c190f1a120c05e81ff18aa039c3b1883b00de202c23b8067002a09c4110878925b601040388cce80cf08f40334137802e035c08d8015000a04cc08b82d08267045c33d81ca8237045c00b80150cca00bc07a80d70cca00bc058800527b6028c5484117802a001400b80d70e161cec37c800b0c1e19944fb96110c0a00bc07a80b1097a125c22e9327014626ec7b88f551eee3d3c7bd832324be22f44c040fb945e2fc45fb81df17de0804389873c81bf2cac5908b1106e62ca200bc0fb002e0054002860501be28bc25e89e1064503ee00a801701be183c33186450be21814b088575000a12f422e83c702ce4c9c234825b13ee199408d827081bf199452584890205005e1248015000a183c3268a57002e2a2c33383e5150a190c07d83d508322a2441e88d901bd005e00b82490c1e011401792f7150247f407a81330751005e1248a57002e2a2c517860f0cce086c3218249002a417436683d51511005e1248a2f0c1e005401780f50162295c10d83e32096174c00b875320a2415c0c781c920aa162c2b940df8d9a173c3a240c58492031201fc835046a0d8a01bc03f1f1e00dc848403f807e261a04ec3ff07f9005e32386670cc61d4400b407fa7de09f41ec4067864625fa007c99d001e)))) (q (q (ReplayFast.packedGroup 6 0x340018a55006a0ada015c00d00061a2c50b400d94aa0034525804d0e15000e006802b00de348c03a80f51a42028c693800300e2004c0508aeb05ea1e8c4c587210dd255241cd400380de348c03a80f51a42028c693802b001a005454080b10dc202340018ce900b23da2001cd251a4207dc3ce800d048627244e5934507ba27345ba85671086073c05c80bb00061ecc3f381910252323a046c0f50146349c3ce87a3011a33a49e4889926c23454623840d0ca10236006801507223da203ac07519d201bc691802b001a090c4e489cb002a348498c8841119a295437c802f1a4e071c36084350bfa19b433785dd0d8e323a03aca55040e5074006406f80560034049806f1a42004c688807480df33a41248a81001a0054002802f099a349c6908d150f2a0f7c05f80ed00de29540468c470cea4ddc0eb409384922a04015801501ea02c437081f3012633a49e4841310861f3c07580bf1a2a13340024093801a005469080131ed20e4403ac5671a4900ae13a8ce9005634944998cb7017a323a015c0130702323a006c013000200345768beb002a00ac67483831e0601d41c98093049201ac04c40939a421e840098383002a2a0401a80ed0ca22df468a4035806a285c04d850680570004006802b1a4e01d60178015012500ae5f58aed00561eac04e82b7126600d4093400d95da2fac009807515020034674802b96e202ca006cbeb06462fac00980751502092469180c11076202c00682ab15da348403780150442192496d8d15099e2ad45d283a080230044015409d8e622a045f580150002004c03a8665013320147874093818e050c7684091813211e2015c06b0055020e8e7870b17e901ae109890300d64a4c12489f700d603144818a4b009a00543a98083015654d404e8093039a34b45f54083920601ac124809080d7240c0358a4b009a030a035ca4b01c900f637492a529f900b610f802d063e00f202ec24300b9011e95d826904ba3baa01cc0e9010601ac0d2819905de09b40578039036204d402380cd05f60b6407c80e7072e034c18182410bbe04ba073c1a5033201ac17781b1026a033402382fb01060e3c07340f9834a066403582ef036204d4066804705f603a407b80f8819b03a4041806b034a0664177826d015e00e420580cd175603ec07b839681f71354993845910da019a074c08300d602bc01c81b1034a4e3c1c584270ee603a4a7f947300cd03e6073839680d703e4057803908da00ac03540f984e2020a074c0af04a9039e6d68502815f020c01c81b1026a06640d28047014e033c07c8113020e00a2041c0af01ee020a057c1a5015e020a01cc1b3005e020c01c8072810700bc3328082815f06c4057406580ca09da038c24900e1037e1c788e481af1dbc0d740d583c20aba027c1db009d016e0a2805a8193007c17840c18f3e0b5a012c02505e502f61b38012816f06ac19640ad8e16055a050c015058902761218120811317fc7324079881e0bda032c08d0299013e0f381768083011c0f2403d86120c847d2402d815a0d44183821e802f03245258459268e1a84238950d197d004e00b8b2b005a2cbc032811100ca0ab45888b29002e2cac0168b2f127a005402780890026081404e85950cae1684020817d16464fc40dd8841027a23343ff8cc100f22c8401e9260813b004c1028089009e01941568b111652005c59580150e322c8406480791f6e00f6339803c8027005c506808900ca2c445948b2b005a2cbc00a804127e2220c009803d164101060168b2f00ca0104588407989720402027c017165600b4597865500ca0ab45888017165600540278b2118c619c403c9260809f028403282ad16222ca40168b2f002e2cac49e932715be0acc50682050152029c06483df05521474586883d123623644d98cd5164e3a2c02781b7066d0196594802d165e005c59580150caa027450680b715be019405092df264e2c82032cb29005a2cbc00b8b2b013a28349b680f5040e195405e8b0d07a61c549908657279a2c8c2bc859502fa019457980b715be2994332893d0376058c09e81ed01820bec4d982ef16024f148d840c1927a2ca404e8a0d002e2cac0168b2f017a2c341e993cd1646195438a93210b2a4db407a80b715be058c32b817908f6122c34e8b20817b2ca40168b2f002e2cac04e8a0d26da03d48108657117e2bca05bcb29005a2cbc00b8b2b013a28349b680f514ca195400a867318ea35b458690210cad02760168b2f002e2cac32a86651652005410480b7284a027405180f515e60f948b283eb161a101c63a8f2315bd02de0168b2f002e2cac32a8665002a2b3c9f58af281470fa40fb85a50caa11fc3b4896e813b2ca400b84b904463032044c02d165e005c32a8b2a810b0bb40814079805a2cbc020c3db15e500f69938ade805b00b400b8b2b007a2c443cf8b29055a01045068a65005e03d41ee9345139a028c9968843039e03a42ca948b14aa1f9c593819109ca13d2020cb29005a2cb400b8b2b007a2c443cf802f01ea0f749a28843115a1584591948b0082318c06f8e6b0c9a0d6459340419496010471983bf2c21010652580c9099e38cc2618459268e1dfca73867f15060214238403f81ea050c020403d802e00f45678071007e28340168b2d1656005402c8d0b01ea02c40518b2905223da459081190ba1) (q (ReplayFast.packedGroup 6 0x1c02940258002047c009868b0102009437c87a901361c3473392a713b603dc3f686c51e8e11b44ef898b056a1a3c27f82851051009608f801b08d611b4345801514aa13fc000914522a2451c12186190111008e0058873267651c200dc01300e5006633280138032004c12480110036157c452401b802612e400889da8033004c25c80188027004c26680130033006433d8c3f0d5e1e9408a846e8027014c00e86a50d46008c124800b0022006c20e8779004a03c4058952b035a553476981a1057a518404a8353002600c2012c01b004600441148025003a0044114822500ca009ca6786a30d4a10743bc833900be0064124800b010e229c08f84850b7626440c0809f0866002c57e93cf07fa11541238030804f1a8c0088077004e132c57e401b80460004012801500350096008826f0d4a1a8c32395df1d1e100439084cb13e1006e011801100ca09bc012808700be090c00e846d00320924005868b0052006c07e80451426000a014c011023e229a012c08708da1a94351824901e2373420094610eba093404587e2803700dc00d4023802200ac22b401fa4ca1a5200dd19722f61ebc8b740198032004400f946100464bb400d8464804700642669225023a522a00fc01f0f4a052c00f87a50032004497686af08d61c4200fc019002219ec76492ed00370184388401988b200441e7801b0492008c05680191149006e0068023002200ac234801f0f4a1c2c3a9804501b209240af80051426006a00fc01f002209ba00fd46100460154015808708d20184124800b002246ac00f80e108ca50dc43d87e312fa03241fa401f802200ac032802323564fe402a80870492002c00f802505a600a433e875c80531164234801100fa24440148d6b11ed007e22c80110056019401191ab27f25184a678055010e11a403082490016007c03e87e3122207ac03f84fb030a4d94014c0b70069007e9fc8249001600cc488801f005203bc27981230b6e00b41288c8e803f007c06584fb088221ca019cdbd0786000a011c011004611ac22b402b802209da011c0112c11006e2af8472803300442af401387821c1c06b83ba801b004411440078032292c124801b002a008c00682ad00560ecc03c88430fce00cc64a83d7000e00f42ca8c95002603d401f812b032616bc6994007805600340198c95003201ac52583b30026006c003803d01ea04ac0a38125114d00ce00a800d004600ac25c8013003600cc5848567291629542ca853109ca00bca15402b801a008c00a801b003201ac25c87a3008200ac584404180361e8c00c806b008200ae2ca802a8083006c017800d002a008c00982491a72145442187e7192a0f5c00d806b006603d409581931a6605a40a190fb0005003601180150036006403584b9005e01043d183ff0b2a003499b87cd01be0dda006c3c1001a0a52020c87f004500ae01783fe804700646778013004600ac4e7801a807b00bc00d402b80322a5a011c019021e006452580e50e15006e00a8019003600ac011829d0032092402083610972004c1568c810c9e1a5430f8563281633ac674803d19d9010600c8cf48047006c00983791936006c00c829d00260f7c00d8379118a00ac1b084b9266e157400c84b91152008c01e8c908057006400d829d0056006c25c8019048e4cdc0098379031100ae00c801b053a00641248cf101ea006425c80a319e9006e00d80190c9e0064035802b22a605c40218d068057006c00c806b005601041fa817b008e0084067804b043222144eb8655011d012e05380a901e600640198a4b01a219a41c9824f04e1011e03592148083004c0358a4b04924594084856300b2000c01c830a8057004c00d801900d60ff407a812b03aa0cfc312402180720cfa00dc0190972004c64a802b0312006c20285670b2a32642ae8021192100ae0718c8107be326a010c0190dd2036c272804f286a0fd200cc02b149609dc01080191ba900ae0108019149601346ea40219496090c00a804b0646008400c83990692010402384ff006600aa025c323048600cc52581c31331011e52a8019aaea50941048429149600cc23a92210646037426787ab0e0a363c3728f4700d2006405288e08087004c5258f03228606c4021403394960ef4028803308ce01ac525804b1496011c1cc808280a300cc035807100a2292c0238bda80a301ac0198051152a119c03a8a4b0972011c03d806f00ad01ee05a896b059e24c203aca4b0492011c5f9405180d600cc02840718e16292c02380dd00af005401dd05b2342467401d8fe080a329f4525804680974f3c0238ad8806700cc02580511ba9012e019870b01fe29f438580ff0066092421e833a8067004c00a804b08ce01ac52580572916262ca8386c3209e3b6c0b08fa30a5a14bc82a803320ad015e0258a4b002600541218323087618dc987404b80d6012c1318a4b0e2d012e191821708ce292c00a80130216012c0388a552916111c296805680e3005452580130216119c8be8323042e1b0c035950700de262c296852f23261fac019cf37006501be0258ba509e205640aa81e7158a14b403d814080b307541e6801280af153404b8ac4808f011c793404382c2051a00bc4cf002d00d600a831a8057010c40f83310d860c8c02b8343088607c4424881b12da06f2006c8130e46091a001c02b1a46) (ReplayFast.packedGroup 4 0x198c323849b002e00340089609096d003e0ee801e800b004c0058015002200144388028801700443854007802a000e0038027036e00e429d8002800f001c236801b004e06ac0db8005007211a402d8031006e002a003c007004e06ac0248033175600b41388011001e119ca398005264e00fa007c027035600cc015819f05de00bc0db8039002211dc01180430b7e003ca97814f0481008e01e8ae8800f009c01780390022001c011833b0075008e013819f03560c8c1778323009200b4019809506920172001c027036e00e45058002800f0044a978027009200bc0db81ab005a01040198007012a4ca406a832303be26a2003c0070045010e00380668083001c1d5403f800e018a01ec00706e100de003828a806b001c18c400b80160d7a019c00706d100c600384bc805b001c208402b800e3732014c00727b5009e00380b0802f001c26a400b8016001e00382050055001e1098a4b009a084c014839d005a292c0148015008e005c19f8027000e091c02c40078426004400387a306ba05941d396210e421614325402d800e084c0148393002a011c00b83f307fa1c8c3d19401004e05741468322804f011c19f8027049227fc631841f137d00ae10980111496001c0424029800e292c10482130022021200bc249004e4aa400b8a7c804f))) (q (ReplayFast.packedGroup 2 0x47878fe100124672000c001048600ea003c013242a002c07b800d001e0e74013800f000e4e3a007c457001b0034005c00b0026003c00389ac801f002c0128026801b006c00689d30016001c00989ac801b0244005c01324290016009800b003200bc0138011006a1d44002800d001e229a006c013003a) (q (ReplayFast.packedGroup 1 0x4852004c00d002a0014004834c801b001c00a800b000a0004385887100d9002e002802f004e4852004c0210c49000690a800104ce26b2000d1a120b6) (ReplayFast.packedGroup 0 0xb00320054000800b0006001c0fd40038012003400a8003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34860 : (runProg 6 (evenMask 217) (s34860,get4 s34860 0) p34860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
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
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h76 h82 h85 h86 h88 h90 h100 h102 h108 h112 h116 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R Z7136 u122 122),(R u1 Z3 1)⟩,⟨(R u15 Z767 15),(R Z4734 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5294 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6218 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3697,(R Z7240 u82 82),(R u100 Z177 100)⟩,⟨(R u22 Z1077 22),(R (R Z4869 u38 38) u102 102),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z1893 u38 38),(R (R (R Z5533 u38 38) u90 90) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2847 127),Z6546,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z401,Z3885,(R (R (R Z7408 u85 85) u88 88) u116 116),Z401⟩,⟨Z1287,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1287,Z1287⟩,⟨(R u44 Z2137 44),Z5736,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u44 Z3091 44),(R Z6793 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z657 79),Z4250,(R Z7539 u88 88),(R u79 Z657 79)⟩,⟨Z1410,(R Z5144 u112 112),Z1410,Z1410⟩,⟨Z2327,Z6023,Z2327,Z2327⟩,⟨(R u127 Z3258 127),Z6972,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,(R Z7180 u82 82),(R u65 Z29 65)⟩,⟨Z917,Z4753,Z917,Z917⟩,⟨(R Z1653 u88 88),(R Z5420 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2632 113),(R (R Z6294 u85 85) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z247,Z3746,(R Z7270 u82 82),Z247⟩,⟨(R u22 Z1093 22),(R Z4894 u112 112),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2004,(R (R Z5568 u90 90) u112 112),Z2004,Z2004⟩,⟨Z2885,Z6623,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z450 65),Z4030,(R Z7442 u85 85),(R u65 Z450 65)⟩,⟨Z1304,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1304,Z1304⟩,⟨Z2153,(R (R (R Z5798 u38 38) u102 102) u112 112),Z2153,Z2153⟩,⟨(R u127 Z3153 127),Z6865,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z706,Z4462,(R (R Z7566 u88 88) u122 122),Z706⟩,⟨Z1452,Z5185,Z1452,Z1452⟩,⟨Z2360,Z6087,Z2360,Z2360⟩,⟨(R u63 Z3274 63),(R (R Z7038 u82 82) u85 85),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R (R (R Z7199 u82 82) u85 85) u116 116),(R u65 Z62 65)⟩,⟨Z969,Z4801,Z969,Z969⟩,⟨(R (R Z1735 u36 36) u38 38),Z5462,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2719 49),(R Z6358 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3799,(R (R Z7304 u85 85) u116 116),(R u15 Z320 15)⟩,⟨(R u22 Z1184 22),(R (R Z4917 u76 76) u112 112),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2050,Z5650,Z2050,Z2050⟩,⟨(R u113 Z2956 113),Z6713,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4098 u76 76),(R (R Z7500 u88 88) u122 122),(R Z507 u76 76)⟩,⟨Z1366,(R Z5042 u76 76),Z1366,Z1366⟩,⟨(R u44 Z2197 44),(R (R Z5816 u38 38) u102 102),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3200,(R Z6910 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z722,(R Z4538 u112 112),Z7650,Z722⟩,⟨Z1500,(R Z5223 u90 90),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6135,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3352,Z7062,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R Z7216 u82 82),(R u65 Z118 65)⟩,⟨Z985,Z4831,Z985,Z985⟩,⟨(R u100 Z1800 100),Z5496,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2801 u86 86),Z6406,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z366,Z3858,(R Z7350 u116 116),Z366⟩,⟨Z1200,(R Z4958 u76 76),Z1200,Z1200⟩,⟨Z2107,(R Z5703 u112 112),Z2107,Z2107⟩,⟨(R u63 Z3025 63),(R Z6753 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4178,(R Z7518 u88 88),(R u44 Z580 44)⟩,⟨Z1394,Z5095,Z1394,Z1394⟩,⟨(R u44 Z2254 44),(R Z5857 u112 112),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3232 63),(R (R Z6943 u85 85) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4658 u112 112),(R Z7751 u116 116),(R u79 Z747 79)⟩,⟨Z1516,(R Z5264 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2526 113),(R (R Z6179 u82 82) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,(R Z7093 u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3531,(R Z7157 u122 122),(R u1 Z9 1)⟩,⟨(R u79 Z792 79),(R Z4739 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5299 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6225 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3704,(R (R Z7245 u82 82) u116 116),(R u100 Z186 100)⟩,⟨(R u22 Z1081 22),(R (R Z4874 u38 38) u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1911,(R Z5540 u90 90),Z1911,Z1911⟩,⟨Z2855,(R Z6559 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R Z405 u88 88),(R Z3976 u76 76),(R Z7412 u85 85),(R Z405 u88 88)⟩,⟨Z1292,(R Z4989 u76 76),Z1292,Z1292⟩,⟨Z2141,Z5741,Z2141,Z2141⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6799 u88 88),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z669,(R (R (R Z4386 u38 38) u90 90) u102 102),(R Z7548 u88 88),Z669⟩,⟨Z1414,(R (R Z5159 u38 38) u102 102),Z1414,Z1414⟩,⟨Z2339,(R Z6035 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3262 127),Z6985,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,(R Z7186 u82 82),(R u65 Z34 65)⟩,⟨Z940,Z4769,Z940,Z940⟩,⟨(R Z1657 u88 88),(R Z5428 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2636 113),(R Z6310 u85 85),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z284,Z3760,(R Z7276 u82 82),Z284⟩,⟨(R u22 Z1100 22),(R Z4900 u112 112),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2010,(R Z5574 u90 90),Z2010,Z2010⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6643 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z465,Z4044,(R (R Z7452 u85 85) u122 122),Z465⟩,⟨Z1308,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),Z1308,Z1308⟩,⟨Z2167,(R (R Z5802 u38 38) u102 102),Z2167,Z2167⟩,⟨(R u127 Z3164 127),(R (R Z6882 u116 116) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z710,Z4482,Z7584,Z710⟩,⟨Z1468,Z5192,Z1468,Z1468⟩,⟨Z2371,(R Z6102 u82 82),Z2371,Z2371⟩,⟨(R u127 Z3295 127),(R Z7042 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R (R Z7203 u82 82) u88 88),(R u65 Z68 65)⟩,⟨Z973,Z4807,Z973,Z973⟩,⟨(R u100 Z1753 100),(R (R (R Z5477 u38 38) u102 102) u112 112),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2738 113),(R Z6371 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3823,(R Z7309 u88 88),(R u79 Z335 79)⟩,⟨Z1188,(R (R Z4923 u76 76) u90 90),Z1188,Z1188⟩,⟨(R Z2055 u36 36),Z5658,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2975,Z6718,Z2975,Z2975⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4112 u76 76),(R Z7504 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1375,(R Z5048 u76 76),Z1375,Z1375⟩,⟨Z2231,Z5822,Z2231,Z2231⟩,⟨Z3211,(R Z6915 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4593 u38 38) u102 102),(R Z7672 u122 122),(R u15 Z728 15)⟩,⟨Z1504,(R Z5229 u90 90),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6147,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3392,(R Z7071 u85 85),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R Z7223 u82 82),(R u65 Z129 65)⟩,⟨Z989,Z4842,Z989,Z989⟩,⟨(R u100 Z1848 100),Z5506,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6482 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z376,Z3868,(R Z7374 u116 116),Z376⟩,⟨Z1235,(R (R Z4962 u76 76) u112 112),Z1235,Z1235⟩,⟨Z2113,(R (R Z5718 u38 38) u102 102),Z2113,Z2113⟩,⟨(R u127 Z3050 127),(R (R Z6761 u82 82) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z586,(R Z4198 u90 90),(R Z7522 u88 88),Z586⟩,⟨Z1398,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1398,Z1398⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z5869 u112 112),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3238 63),(R Z6947 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4686,(R Z7766 u116 116),(R u79 Z752 79)⟩,⟨(R u22 Z1520 22),(R (R Z5277 u38 38) u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2530 113),(R Z6190 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,Z7097,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R Z7170 u116 116),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4744 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1617,(R Z5307 u112 112),Z1617,Z1617⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R Z6231 u82 82) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z201 1),Z3729,(R Z7253 u82 82),(R u1 Z201 1)⟩,⟨(R u22 Z1085 22),Z4881,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z1919 u102 102),(R (R (R Z5553 u38 38) u90 90) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2871,Z6571,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z426 1),Z3998,(R Z7432 u85 85),(R u1 Z426 1)⟩,⟨Z1296,(R (R (R Z5003 u38 38) u76 76) u102 102),Z1296,Z1296⟩,⟨Z2145,(R Z5749 u112 112),Z2145,Z2145⟩,⟨Z3124,(R (R Z6805 u88 88) u122 122),Z3124,Z3124⟩⟩,⟨⟨Z692,(R (R Z4406 u90 90) u112 112),(R Z7553 u88 88),Z692⟩,⟨Z1438,(R (R Z5163 u38 38) u102 102),Z1438,Z1438⟩,⟨Z2345,Z6051,Z2345,Z2345⟩,⟨(R u63 Z3266 63),Z6999,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R (R Z7190 u82 82) u85 85),(R u1 Z38 1)⟩,⟨Z950,Z4776,Z950,Z950⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5447,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2668 u36 36),(R Z6326 u85 85),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3764,(R (R Z7287 u82 82) u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨Z1153,(R Z4904 u76 76),Z1153,Z1153⟩,⟨Z2025,(R Z5604 u112 112),Z2025,Z2025⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6663 u116 116),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z476,(R Z4054 u76 76),(R (R Z7488 u85 85) u122 122),Z476⟩,⟨Z1341,(R Z5029 u76 76),Z1341,Z1341⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5806 u38 38) u102 102),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3177,(R Z6901 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z714,(R Z4498 u112 112),Z7616,Z714⟩,⟨Z1479,Z5214,Z1479,Z1479⟩,⟨Z2381,(R Z6111 u85 85),Z2381,Z2381⟩,⟨Z3318,(R Z7047 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R (R Z7207 u82 82) u88 88),(R u1 Z90 1)⟩,⟨Z977,Z4812,Z977,Z977⟩,⟨(R Z1786 u36 36),Z5485,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u22 Z2762 22),(R Z6386 u88 88),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3831,(R Z7318 u88 88),(R u79 Z344 79)⟩,⟨Z1192,(R Z4930 u76 76),Z1192,Z1192⟩,⟨Z2066,(R (R Z5673 u38 38) u102 102),Z2066,Z2066⟩,⟨Z2983,(R Z6734 u88 88),Z2983,Z2983⟩⟩,⟨⟨(R u15 Z531 15),(R Z4134 u90 90),(R (R Z7509 u88 88) u116 116),(R u15 Z531 15)⟩,⟨Z1382,(R Z5054 u76 76),Z1382,Z1382⟩,⟨(R Z2240 u108 108),Z5835,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3218,(R Z6929 u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4608 u38 38) u102 102) u112 112),Z7691,(R u15 Z734 15)⟩,⟨(R u22 Z1508 22),(R Z5234 u90 90),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u44 Z2467 44),Z6163,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3399,(R Z7083 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z152,Z3686,(R Z7227 u82 82),Z152⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z4850 u38 38) u102 102),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z5517 u90 90) u112 112),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u63 Z2814 63),Z6495,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z380,Z3876,(R (R Z7396 u116 116) u122 122),Z380⟩,⟨Z1273,(R (R Z4968 u76 76) u90 90),Z1273,Z1273⟩,⟨Z2121,(R (R Z5722 u38 38) u102 102),Z2121,Z2121⟩,⟨(R u127 Z3061 127),Z6766,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4217 u38 38) u102 102),(R (R Z7528 u88 88) u116 116),(R u15 Z630 15)⟩,⟨Z1402,(R Z5123 u112 112),Z1402,Z1402⟩,⟨Z2295,Z5959,Z2295,Z2295⟩,⟨(R u127 Z3249 127),(R Z6951 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4710 u112 112),(R Z7839 u122 122),(R u15 Z759 15)⟩,⟨Z1542,(R (R (R Z5281 u38 38) u102 102) u112 112),Z1542,Z1542⟩,⟨(R u113 Z2536 113),(R Z6196 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,(R Z7106 u122 122),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3551,(R Z7175 u82 82),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4748 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1630,Z5311,Z1630,Z1630⟩,⟨(R u49 Z2597 49),Z6270,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R Z7261 u82 82),(R u65 Z227 65)⟩,⟨(R u22 Z1089 22),Z4888,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z1978,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1978,Z1978⟩,⟨Z2881,Z6595,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z441 65),Z4018,(R Z7436 u85 85),(R u65 Z441 65)⟩,⟨Z1300,(R (R Z5008 u76 76) u112 112),Z1300,Z1300⟩,⟨(R u44 Z2149 44),(R (R Z5793 u38 38) u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3139 63),(R Z6826 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z702,Z4426,(R Z7562 u88 88),Z702⟩,⟨(R (R Z1444 u76 76) u90 90),Z5176,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2351,Z6063,Z2351,Z2351⟩,⟨(R u63 Z3270 63),(R Z7034 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R (R Z7194 u82 82) u85 85),(R u1 Z42 1)⟩,⟨Z964,Z4782,Z964,Z964⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5457,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2673 u36 36),(R (R Z6346 u85 85) u122 122),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u15 Z302 15),Z3793,(R (R (R Z7291 u82 82) u116 116) u122 122),(R u15 Z302 15)⟩,⟨(R (R Z1177 u85 85) u88 88),(R (R (R Z4912 u38 38) u76 76) u102 102),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2030,(R (R (R Z5621 u38 38) u102 102) u112 112),Z2030,Z2030⟩,⟨(R u49 Z2932 49),Z6695,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z484,(R Z4074 u76 76),(R Z7494 u88 88),Z484⟩,⟨Z1361,(R Z5034 u76 76),Z1361,Z1361⟩,⟨(R Z2187 u122 122),(R (R (R Z5811 u38 38) u102 102) u112 112),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3195,(R Z6905 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z718,(R (R Z4518 u38 38) u102 102),Z7636,Z718⟩,⟨(R Z1495 u85 85),Z5219,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6122,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3325,(R (R Z7052 u82 82) u122 122),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,(R (R (R Z7212 u82 82) u88 88) u116 116),(R u1 Z104 1)⟩,⟨Z981,(R Z4819 u90 90),Z981,Z981⟩,⟨(R u100 Z1796 100),Z5491,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2774 u38 38),(R Z6394 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z356,Z3847,Z7332,Z356⟩,⟨(R u22 Z1196 22),(R Z4935 u76 76),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2087,Z5686,Z2087,Z2087⟩,⟨Z2990,(R (R Z6749 u82 82) u85 85),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4154 u38 38) u102 102),(R Z7513 u88 88),(R u79 Z556 79)⟩,⟨Z1389,(R Z5069 u112 112),Z1389,Z1389⟩,⟨(R u44 Z2246 44),(R Z5847 u112 112),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3226 u122 122),(R Z6934 u85 85),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z742 79),Z4630,(R Z7717 u122 122),(R u79 Z742 79)⟩,⟨Z1512,Z5247,Z1512,Z1512⟩,⟨(R u49 Z2514 49),(R Z6171 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3420,(R Z7088 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3691,(R Z7236 u82 82),(R Z165 u36 36)⟩,⟨(R u22 Z1025 22),Z4856,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R Z5523 u38 38) u90 90) u102 102),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u127 Z2837 127),Z6535,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z392,Z3881,(R (R Z7401 u85 85) u88 88),Z392⟩,⟨(R Z1282 u90 90),(R (R (R Z4975 u76 76) u90 90) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2133,Z5731,Z2133,Z2133⟩,⟨Z3071,(R (R Z6779 u85 85) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z646 79),Z4242,(R Z7533 u88 88),(R u79 Z646 79)⟩,⟨Z1406,(R Z5134 u112 112),Z1406,Z1406⟩,⟨Z2305,Z5995,Z2305,Z2305⟩,⟨(R u127 Z3253 127),(R Z6957 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4722,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1550 u86 86),(R Z5288 u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2541,(R Z6207 u82 82),Z2541,Z2541⟩,⟨Z3493,Z7121,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R Z7144 u122 122),(R u1 Z4 1)⟩,⟨(R u15 Z768 15),(R Z4736 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5295,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6219 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z179,Z3699,(R Z7241 u82 82),Z179⟩,⟨(R u22 Z1078 22),(R (R Z4871 u38 38) u102 102),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R Z1894 u38 38),(R Z5535 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2849 127),Z6547,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z402 u88 88),Z3886,(R (R Z7409 u85 85) u88 88),(R Z402 u88 88)⟩,⟨Z1289,(R Z4985 u76 76),Z1289,Z1289⟩,⟨(R u44 Z2138 44),Z5738,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3093,(R Z6794 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4334 u38 38) u102 102),(R (R Z7543 u88 88) u116 116),(R u79 Z658 79)⟩,⟨Z1411,Z5147,Z1411,Z1411⟩,⟨Z2328,Z6030,Z2328,Z2328⟩,⟨(R u127 Z3259 127),(R Z6979 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R Z7181 u82 82),(R u65 Z30 65)⟩,⟨Z922,(R Z4764 u112 112),Z922,Z922⟩,⟨(R Z1654 u88 88),(R (R (R Z5422 u38 38) u90 90) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2633 113),(R Z6298 u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3756,(R Z7272 u82 82),(R u22 Z261 22)⟩,⟨(R u22 Z1094 22),Z4896,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2006,(R Z5569 u90 90),Z2006,Z2006⟩,⟨Z2888,(R Z6626 u122 122),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z452 65),(R Z4034 u112 112),(R (R Z7443 u85 85) u122 122),(R u65 Z452 65)⟩,⟨Z1305,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1305,Z1305⟩,⟨Z2154,(R (R Z5799 u38 38) u102 102),Z2154,Z2154⟩,⟨(R u127 Z3154 127),(R Z6866 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z707,Z4466,Z7567,Z707⟩,⟨Z1464,(R Z5188 u112 112),Z1464,Z1464⟩,⟨Z2361,(R Z6091 u116 116),Z2361,Z2361⟩,⟨(R u127 Z3291 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R (R Z7200 u82 82) u85 85),(R u65 Z63 65)⟩,⟨Z970,Z4802,Z970,Z970⟩,⟨(R Z1736 u36 36),Z5463,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2727 113),(R Z6359 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3800,(R Z7305 u85 85),(R u79 Z328 79)⟩,⟨(R u22 Z1185 22),(R Z4919 u76 76),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5654 u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2958 113),(R Z6714 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4100 u76 76),(R Z7501 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1369,(R (R Z5043 u76 76) u112 112),Z1369,Z1369⟩,⟨(R u44 Z2198 44),(R Z5819 u112 112),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3201,(R Z6911 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z723,Z4542,(R Z7651 u122 122),Z723⟩,⟨Z1501,(R Z5224 u90 90),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6139,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,(R Z7067 u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,(R Z7217 u82 82),(R u65 Z126 65)⟩,⟨Z986,(R Z4834 u112 112),Z986,Z986⟩,⟨Z1808,Z5497,Z1808,Z1808⟩,⟨(R (R Z2802 u86 86) u102 102),Z6407,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z369,Z3860,Z7356,Z369⟩,⟨Z1201,(R Z4959 u76 76),Z1201,Z1201⟩,⟨Z2108,(R Z5704 u112 112),Z2108,Z2108⟩,⟨(R u63 Z3037 63),(R Z6754 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4182,(R (R Z7519 u88 88) u116 116),(R u44 Z581 44)⟩,⟨Z1395,Z5099,Z1395,Z1395⟩,⟨(R u44 Z2255 44),(R Z5858 u112 112),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3234 63),(R Z6944 u85 85),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4678 u112 112),Z7755,(R u79 Z748 79)⟩,⟨(R u22 Z1517 22),Z5265,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2527 113),(R Z6182 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3454,(R (R Z7094 u88 88) u122 122),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,Z7159,(R u1 Z18 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4740 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5300,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6227 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3725,(R Z7246 u82 82),(R Z188 u76 76)⟩,⟨(R u22 Z1082 22),(R (R Z4875 u38 38) u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1912,(R Z5541 u90 90),Z1912,Z1912⟩,⟨Z2859,Z6562,Z2859,Z2859⟩⟩,⟨⟨Z406,Z3978,(R Z7416 u85 85),Z406⟩,⟨Z1293,(R Z4990 u76 76),Z1293,Z1293⟩,⟨Z2142,Z5742,Z2142,Z2142⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z6802 u88 88),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z671,(R Z4390 u90 90),(R (R Z7549 u88 88) u116 116),Z671⟩,⟨Z1425,(R (R Z5160 u38 38) u102 102),Z1425,Z1425⟩,⟨Z2342,(R Z6046 u88 88),Z2342,Z2342⟩,⟨(R u127 Z3263 127),Z6990,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z35,Z3579,(R (R Z7187 u82 82) u122 122),Z35⟩,⟨Z941,(R Z4770 u90 90),Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5430 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2645 u116 116),(R Z6311 u85 85),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z294 u86 86),Z3761,(R (R Z7277 u82 82) u122 122),(R Z294 u86 86)⟩,⟨Z1129,Z4901,Z1129,Z1129⟩,⟨Z2016,(R (R Z5581 u90 90) u112 112),Z2016,Z2016⟩,⟨(R (R Z2908 u88 88) u116 116),Z6647,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z471,Z4046,(R Z7472 u85 85),Z471⟩,⟨Z1309,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1309,Z1309⟩,⟨Z2169,(R (R (R Z5803 u38 38) u102 102) u112 112),Z2169,Z2169⟩,⟨(R u127 Z3165 127),(R Z6884 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z711,Z4486,(R Z7587 u122 122),Z711⟩,⟨Z1469,(R Z5208 u90 90),Z1469,Z1469⟩,⟨(R Z2372 u38 38),(R Z6103 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3297 127),(R Z7043 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R (R Z7204 u82 82) u88 88),(R u65 Z70 65)⟩,⟨Z974,(R Z4809 u112 112),Z974,Z974⟩,⟨(R u100 Z1754 100),(R (R Z5478 u38 38) u102 102),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2743 113),(R Z6373 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3826,(R Z7310 u88 88),(R u79 Z340 79)⟩,⟨Z1189,(R Z4924 u76 76),Z1189,Z1189⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5659 u112 112),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2977,Z6727,Z2977,Z2977⟩⟩,⟨⟨Z512,(R Z4114 u76 76),(R Z7505 u88 88),Z512⟩,⟨Z1376,(R Z5050 u76 76),Z1376,Z1376⟩,⟨(R Z2236 u108 108),(R Z5824 u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3212,(R (R Z6916 u82 82) u122 122),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4595 u38 38) u102 102),(R Z7677 u122 122),(R u15 Z730 15)⟩,⟨(R u22 Z1505 22),(R Z5230 u90 90),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6155,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3393,(R Z7080 u85 85),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R (R Z7224 u82 82) u116 116),(R u65 Z130 65)⟩,⟨Z990,(R Z4845 u112 112),Z990,Z990⟩,⟨(R u100 Z1851 100),Z5507,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2806,(R Z6483 u116 116),Z2806,Z2806⟩⟩,⟨⟨Z377,Z3873,(R Z7380 u116 116),Z377⟩,⟨Z1236,(R Z4963 u76 76),Z1236,Z1236⟩,⟨Z2115,(R (R Z5719 u38 38) u102 102),Z2115,Z2115⟩,⟨(R u127 Z3051 127),(R Z6762 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z618,Z4202,(R Z7524 u88 88),Z618⟩,⟨Z1399,(R (R Z5111 u90 90) u112 112),Z1399,Z1399⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5871 u112 112),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3244 63),(R Z6948 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4694 u112 112),(R (R Z7767 u116 116) u122 122),(R u79 Z754 79)⟩,⟨Z1529,(R (R Z5278 u38 38) u102 102),Z1529,Z1529⟩,⟨(R u113 Z2531 113),(R Z6191 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,Z7098,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3542,(R (R Z7171 u116 116) u122 122),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4745 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1627,(R Z5308 u112 112),Z1627,Z1627⟩,⟨Z2594,(R Z6238 u88 88),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z213 1),Z3730,(R (R Z7254 u82 82) u116 116),(R u1 Z213 1)⟩,⟨(R u22 Z1086 22),(R Z4885 u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z1920 u102 102),(R (R (R Z5554 u38 38) u90 90) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2872,Z6579,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z434 65),Z4002,(R (R Z7433 u85 85) u122 122),(R u65 Z434 65)⟩,⟨Z1297,(R Z5005 u76 76),Z1297,Z1297⟩,⟨Z2146,Z5750,Z2146,Z2146⟩,⟨(R u63 Z3127 63),Z6811,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z694,(R Z4410 u90 90),(R (R Z7554 u88 88) u116 116),Z694⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5164 u38 38) u102 102),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2347,Z6054,Z2347,Z2347⟩,⟨(R u63 Z3267 63),Z7018,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3594,(R (R Z7191 u82 82) u85 85),(R u1 Z39 1)⟩,⟨Z951,Z4778,Z951,Z951⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5451,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2670 u36 36),(R (R Z6339 u85 85) u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3765,(R Z7288 u82 82),(R (R Z298 u86 86) u102 102)⟩,⟨Z1154,(R (R Z4907 u76 76) u90 90),Z1154,Z1154⟩,⟨Z2027,Z5605,Z2027,Z2027⟩,⟨Z2912,Z6667,Z2912,Z2912⟩⟩,⟨⟨Z478,(R Z4056 u76 76),(R Z7489 u88 88),Z478⟩,⟨Z1343,(R Z5031 u76 76),Z1343,Z1343⟩,⟨(R Z2184 u108 108),(R (R (R Z5807 u38 38) u102 102) u112 112),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3183,(R (R Z6902 u82 82) u85 85),Z3183,Z3183⟩⟩,⟨⟨Z715,Z4502,(R Z7617 u122 122),Z715⟩,⟨Z1480,Z5215,Z1480,Z1480⟩,⟨Z2384,(R Z6114 u88 88),Z2384,Z2384⟩,⟨Z3319,(R Z7049 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R (R Z7208 u82 82) u88 88),(R u1 Z91 1)⟩,⟨Z978,(R Z4813 u90 90),Z978,Z978⟩,⟨(R Z1787 u36 36),Z5488,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u22 Z2766 22),(R Z6387 u88 88),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3832,(R (R Z7319 u88 88) u122 122),(R u79 Z346 79)⟩,⟨(R u22 Z1193 22),(R Z4931 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u100 Z2075 100),(R (R (R Z5676 u38 38) u102 102) u112 112),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2984,Z6735,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z550 79),Z4138,(R Z7510 u88 88),(R u79 Z550 79)⟩,⟨Z1383,(R Z5059 u90 90),Z1383,Z1383⟩,⟨Z2241,(R Z5839 u112 112),Z2241,Z2241⟩,⟨Z3223,Z6930,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4610 u38 38) u102 102),Z7698,(R u15 Z737 15)⟩,⟨(R u22 Z1509 22),Z5236,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u44 Z2471 44),(R Z6166 u122 122),(R u44 Z2471 44),(R u44 Z2471 44)⟩,⟨Z3412,(R Z7084 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z153,Z3688,(R Z7228 u82 82),Z153⟩,⟨(R (R Z1020 u82 82) u116 116),Z4852,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5518 u90 90),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u63 Z2815 63),Z6511,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z383,Z3878,(R (R Z7398 u85 85) u88 88),Z383⟩,⟨Z1274,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z1274,Z1274⟩,⟨Z2122,(R (R Z5723 u38 38) u102 102),Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z6767,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4219 u38 38) u102 102),(R Z7529 u88 88),(R u15 Z631 15)⟩,⟨Z1403,Z5125,Z1403,Z1403⟩,⟨Z2300,(R Z5963 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3250 127),(R Z6952 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4714 u112 112),(R (R Z7852 u116 116) u122 122),(R u15 Z760 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5282 u38 38) u102 102),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2537 113),(R Z6199 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3467,Z7107,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,(R Z7176 u82 82),(R u65 Z26 65)⟩,⟨(R u22 Z875 22),(R Z4749 u76 76),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1631,Z5312,Z1631,Z1631⟩,⟨(R u49 Z2598 49),(R Z6282 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3741,(R (R Z7264 u82 82) u122 122),(R u65 Z233 65)⟩,⟨(R u22 Z1090 22),(R Z4890 u112 112),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z1998,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1998,Z1998⟩,⟨Z2882,Z6603,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z446 65),Z4022,(R Z7437 u85 85),(R u65 Z446 65)⟩,⟨Z1301,(R Z5009 u76 76),Z1301,Z1301⟩,⟨(R u44 Z2150 44),(R (R Z5794 u38 38) u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3140 63),Z6832,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z703,Z4438,(R (R Z7563 u88 88) u122 122),Z703⟩,⟨(R Z1445 u76 76),(R Z5179 u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2352,Z6067,Z2352,Z2352⟩,⟨(R u63 Z3271 63),(R (R Z7035 u116 116) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R (R Z7195 u82 82) u85 85),(R u1 Z43 1)⟩,⟨Z965,Z4783,Z965,Z965⟩,⟨Z1712,Z5458,Z1712,Z1712⟩,⟨Z2700,(R (R Z6347 u85 85) u122 122),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z305 15),Z3794,(R (R Z7292 u82 82) u122 122),(R u15 Z305 15)⟩,⟨(R (R Z1179 u85 85) u88 88),(R Z4914 u76 76),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨Z2038,(R (R Z5623 u38 38) u102 102),Z2038,Z2038⟩,⟨(R u113 Z2952 113),(R Z6703 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z492,(R Z4078 u76 76),(R Z7497 u88 88),Z492⟩,⟨Z1362,(R (R Z5038 u76 76) u112 112),Z1362,Z1362⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R (R Z5812 u38 38) u102 102) u112 112),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3196,(R Z6906 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z719,Z4522,(R Z7640 u116 116),Z719⟩,⟨Z1496,Z5220,Z1496,Z1496⟩,⟨(R (R Z2398 u102 102) u112 112),Z6126,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3327,(R Z7054 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3647,(R (R Z7213 u82 82) u88 88),(R u65 Z115 65)⟩,⟨Z982,(R Z4820 u90 90),Z982,Z982⟩,⟨(R u100 Z1797 100),Z5492,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2781,(R Z6395 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z359,Z3848,Z7334,Z359⟩,⟨(R u22 Z1197 22),(R Z4936 u76 76),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2099,Z5688,Z2099,Z2099⟩,⟨Z2991,(R (R Z6750 u82 82) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z557 79),Z4158,(R Z7514 u88 88),(R u79 Z557 79)⟩,⟨Z1390,Z5070,Z1390,Z1390⟩,⟨(R u44 Z2248 44),(R Z5848 u112 112),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3227,(R Z6935 u85 85),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z743 79),(R Z4634 u112 112),(R Z7729 u122 122),(R u79 Z743 79)⟩,⟨Z1513,(R (R Z5259 u38 38) u102 102),Z1513,Z1513⟩,⟨(R u49 Z2515 49),(R (R Z6174 u82 82) u85 85),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3434,(R Z7089 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3692,(R (R Z7237 u82 82) u122 122),(R Z167 u36 36)⟩,⟨(R u22 Z1031 22),Z4857,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1871,(R Z5525 u90 90),Z1871,Z1871⟩,⟨(R u127 Z2840 127),Z6538,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z394,Z3882,(R (R Z7402 u85 85) u88 88),Z394⟩,⟨(R Z1283 u90 90),(R (R Z4976 u76 76) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2134,Z5732,Z2134,Z2134⟩,⟨(R u44 Z3085 44),(R Z6782 u85 85),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z647 79),Z4243,(R Z7535 u88 88),(R u79 Z647 79)⟩,⟨Z1407,Z5136,Z1407,Z1407⟩,⟨Z2318,Z6007,Z2318,Z2318⟩,⟨(R u127 Z3254 127),(R (R Z6958 u88 88) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4724,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5289,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),(R Z6208 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3495,(R Z7127 u122 122),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R Z7155 u116 116),(R u1 Z6 1)⟩,⟨(R u79 Z786 79),(R (R Z4737 u76 76) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5296,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3701,(R Z7242 u82 82),(R u100 Z180 100)⟩,⟨(R u22 Z1079 22),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z1896 u38 38),(R (R Z5538 u90 90) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2850 127),Z6555,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3895,(R (R (R Z7410 u85 85) u88 88) u122 122),(R Z403 u88 88)⟩,⟨Z1290,(R (R Z4987 u76 76) u112 112),Z1290,Z1290⟩,⟨(R u44 Z2139 44),(R Z5739 u112 112),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z6795 u88 88),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4374 u90 90),(R Z7544 u88 88),(R u79 Z659 79)⟩,⟨Z1412,(R (R Z5157 u38 38) u102 102),Z1412,Z1412⟩,⟨Z2329,Z6031,Z2329,Z2329⟩,⟨(R u127 Z3260 127),Z6980,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,(R Z7184 u82 82),(R u65 Z31 65)⟩,⟨Z925,Z4765,Z925,Z925⟩,⟨Z1655,(R Z5424 u90 90),Z1655,Z1655⟩,⟨(R u113 Z2634 113),(R Z6302 u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3758,(R Z7274 u82 82),(R Z269 u38 38)⟩,⟨(R u22 Z1095 22),(R Z4898 u112 112),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2007,(R Z5571 u90 90),Z2007,Z2007⟩,⟨Z2899,Z6631,Z2899,Z2899⟩⟩,⟨⟨Z455,Z4038,(R Z7449 u85 85),Z455⟩,⟨Z1306,(R (R (R Z5023 u38 38) u76 76) u102 102),Z1306,Z1306⟩,⟨Z2155,(R (R Z5800 u38 38) u102 102),Z2155,Z2155⟩,⟨(R u127 Z3162 127),(R Z6880 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z708,Z4470,(R Z7577 u122 122),Z708⟩,⟨Z1465,(R Z5189 u112 112),Z1465,Z1465⟩,⟨Z2364,Z6095,Z2364,Z2364⟩,⟨(R u127 Z3292 127),(R Z7040 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R (R (R Z7201 u82 82) u85 85) u122 122),(R u65 Z65 65)⟩,⟨Z971,(R (R Z4804 u38 38) u102 102),Z971,Z971⟩,⟨(R Z1737 u38 38),(R (R Z5473 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2731 113),(R Z6362 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3811,(R Z7307 u88 88),(R u79 Z331 79)⟩,⟨(R u22 Z1186 22),(R Z4920 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5655,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2961 u122 122),(R Z6716 u85 85),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4106 u76 76) u112 112),(R Z7502 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1370,(R Z5044 u76 76),Z1370,Z1370⟩,⟨Z2229,Z5820,Z2229,Z2229⟩,⟨Z3202,(R Z6913 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z726 15),Z4550,(R Z7670 u116 116),(R u15 Z726 15)⟩,⟨(R u22 Z1502 22),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6143,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,(R (R Z7068 u85 85) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R Z7218 u82 82),(R u65 Z127 65)⟩,⟨Z987,Z4835,Z987,Z987⟩,⟨Z1817,(R Z5503 u112 112),Z1817,Z1817⟩,⟨(R (R Z2803 u86 86) u102 102),Z6410,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z372,Z3861,(R Z7359 u116 116),Z372⟩,⟨Z1202,(R Z4960 u76 76),Z1202,Z1202⟩,⟨Z2110,Z5705,Z2110,Z2110⟩,⟨(R u127 Z3045 127),(R Z6757 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u44 Z583 44),Z4186,(R Z7520 u88 88),(R u44 Z583 44)⟩,⟨Z1396,(R Z5103 u90 90),Z1396,Z1396⟩,⟨(R u44 Z2258 44),(R Z5859 u112 112),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3235 63),(R (R Z6945 u85 85) u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4682,(R Z7758 u122 122),(R u79 Z749 79)⟩,⟨(R u22 Z1518 22),Z5266,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2528 113),(R Z6186 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3455,Z7095,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3538,(R Z7162 u122 122),(R u65 Z19 65)⟩,⟨Z811,(R (R (R Z4742 u38 38) u76 76) u102 102),Z811,Z811⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5301,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6228 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z194,Z3726,(R (R Z7247 u82 82) u122 122),Z194⟩,⟨(R u22 Z1083 22),Z4876,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1913,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1913,Z1913⟩,⟨Z2860,Z6563,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z414 1),Z3982,(R Z7421 u85 85),(R u1 Z414 1)⟩,⟨Z1294,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1294,Z1294⟩,⟨Z2143,(R Z5747 u112 112),Z2143,Z2143⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z6803 u88 88) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z676,(R Z4394 u90 90),(R Z7550 u88 88),Z676⟩,⟨Z1427,(R (R (R Z5161 u38 38) u102 102) u112 112),Z1427,Z1427⟩,⟨Z2343,(R Z6047 u88 88),Z2343,Z2343⟩,⟨Z3264,(R Z6991 u122 122),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R (R (R Z7188 u82 82) u85 85) u88 88),(R u1 Z36 1)⟩,⟨Z948,Z4773,Z948,Z948⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5436,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,(R Z6315 u85 85),Z2652,Z2652⟩⟩,⟨⟨(R Z295 u102 102),Z3762,(R Z7279 u82 82),(R Z295 u102 102)⟩,⟨Z1130,Z4902,Z1130,Z1130⟩,⟨Z2022,Z5591,Z2022,Z2022⟩,⟨(R Z2909 u88 88),Z6659,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z472,(R Z4049 u76 76),(R (R Z7485 u85 85) u122 122),Z472⟩,⟨Z1310,(R (R (R Z5027 u38 38) u76 76) u102 102),Z1310,Z1310⟩,⟨Z2171,(R (R Z5804 u38 38) u102 102),Z2171,Z2171⟩,⟨(R u127 Z3166 127),(R Z6886 u85 85),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z712,Z4490,(R Z7596 u122 122),Z712⟩,⟨Z1470,Z5211,Z1470,Z1470⟩,⟨(R Z2374 u38 38),Z6106,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3299 127),(R Z7044 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3635,(R (R Z7205 u82 82) u88 88),(R Z87 u82 82)⟩,⟨Z975,Z4810,Z975,Z975⟩,⟨(R Z1763 u102 102),(R (R Z5479 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2753,(R Z6375 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z341 79),Z3829,(R Z7313 u88 88),(R u79 Z341 79)⟩,⟨Z1190,(R Z4926 u76 76),Z1190,Z1190⟩,⟨(R u100 Z2062 100),Z5662,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2978,(R Z6730 u122 122),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z518 15),(R Z4118 u76 76),(R Z7506 u88 88),(R u15 Z518 15)⟩,⟨Z1377,(R (R Z5051 u76 76) u112 112),Z1377,Z1377⟩,⟨(R Z2237 u108 108),(R Z5828 u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3213,(R Z6917 u85 85),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4600 u38 38) u102 102),(R Z7685 u116 116),(R u15 Z731 15)⟩,⟨Z1506,(R (R Z5231 u90 90) u112 112),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6158 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3395,(R (R Z7081 u85 85) u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3682,(R Z7225 u82 82),Z139⟩,⟨Z1004,Z4846,Z1004,Z1004⟩,⟨(R u100 Z1857 100),(R Z5510 u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u63 Z2808 63),(R Z6490 u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z378,Z3874,(R Z7387 u122 122),Z378⟩,⟨Z1259,(R Z4964 u76 76),Z1259,Z1259⟩,⟨Z2116,(R (R Z5720 u38 38) u102 102),Z2116,Z2116⟩,⟨(R u127 Z3056 127),(R (R Z6763 u82 82) u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4206,(R Z7525 u88 88),(R u15 Z621 15)⟩,⟨Z1400,(R Z5112 u90 90),Z1400,Z1400⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5872,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3247 63),(R Z6949 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4698,(R Z7830 u116 116),(R u79 Z757 79)⟩,⟨Z1530,(R (R Z5279 u38 38) u102 102),Z1530,Z1530⟩,⟨(R u113 Z2533 113),(R Z6194 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3462,Z7100,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,(R (R Z7173 u82 82) u85 85),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4746 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1628,(R Z5309 u112 112),Z1628,Z1628⟩,⟨(R u49 Z2595 49),Z6242,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3732,(R Z7255 u82 82),(R u65 Z221 65)⟩,⟨(R u22 Z1087 22),Z4886,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R Z1922 u102 102),(R (R (R (R Z5555 u38 38) u90 90) u102 102) u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2875,Z6587,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z437 65),Z4006,(R Z7434 u85 85),(R u65 Z437 65)⟩,⟨Z1298,(R Z5006 u76 76),Z1298,Z1298⟩,⟨(R u44 Z2147 44),(R (R Z5789 u38 38) u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3128 63),Z6816,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z695,(R Z4418 u90 90),(R (R Z7556 u88 88) u122 122),Z695⟩,⟨(R Z1442 u90 90),(R Z5168 u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2348,Z6059,Z2348,Z2348⟩,⟨(R u63 Z3268 63),Z7020,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R (R Z7192 u82 82) u85 85),(R u1 Z40 1)⟩,⟨Z952,(R Z4780 u112 112),Z952,Z952⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5455 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2671 u36 36),(R Z6342 u85 85),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3767,(R (R Z7289 u82 82) u122 122),(R (R Z299 u86 86) u102 102)⟩,⟨Z1174,(R Z4908 u76 76),Z1174,Z1174⟩,⟨Z2028,Z5606,Z2028,Z2028⟩,⟨(R u49 Z2920 49),(R Z6670 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z481,(R (R Z4066 u76 76) u90 90),(R Z7490 u88 88),Z481⟩,⟨Z1355,(R (R Z5032 u76 76) u112 112),Z1355,Z1355⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z5809 u38 38) u102 102),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3189,(R (R Z6903 u82 82) u88 88),Z3189,Z3189⟩⟩,⟨⟨Z716,Z4506,(R Z7629 u122 122),Z716⟩,⟨Z1483,Z5216,Z1483,Z1483⟩,⟨Z2393,(R Z6115 u88 88),Z2393,Z2393⟩,⟨Z3320,(R (R Z7050 u82 82) u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R (R Z7209 u82 82) u88 88),(R u1 Z92 1)⟩,⟨Z979,(R Z4815 u90 90),Z979,Z979⟩,⟨(R Z1788 u36 36),Z5489,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u22 Z2768 22),(R (R Z6390 u88 88) u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z349,Z3842,Z7320,Z349⟩,⟨(R u22 Z1194 22),(R (R Z4933 u76 76) u112 112),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z5678 u38 38) u102 102),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2986,(R Z6747 u122 122),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z551 79),Z4142,(R (R Z7511 u88 88) u122 122),(R u79 Z551 79)⟩,⟨Z1387,(R (R Z5064 u38 38) u102 102),Z1387,Z1387⟩,⟨(R u44 Z2243 44),Z5840,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3224 u122 122),(R (R Z6932 u85 85) u88 88),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4616 u38 38) u102 102),(R Z7715 u116 116),(R u15 Z739 15)⟩,⟨Z1510,(R (R Z5238 u38 38) u102 102),Z1510,Z1510⟩,⟨Z2478,(R Z6169 u82 82),Z2478,Z2478⟩,⟨Z3417,(R Z7085 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z158,Z3689,(R Z7231 u82 82),Z158⟩,⟨(R (R Z1021 u88 88) u116 116),Z4853,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5519 u90 90),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u63 Z2826 63),Z6519,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z386,Z3879,(R (R Z7399 u85 85) u88 88),Z386⟩,⟨Z1277,(R (R Z4972 u76 76) u90 90),Z1277,Z1277⟩,⟨Z2125,(R (R Z5724 u38 38) u102 102),Z2125,Z2125⟩,⟨(R u127 Z3063 127),Z6768,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4230,(R (R Z7530 u88 88) u122 122),(R u15 Z634 15)⟩,⟨Z1404,Z5127,Z1404,Z1404⟩,⟨Z2303,(R Z5975 u88 88),Z2303,Z2303⟩,⟨(R u127 Z3251 127),(R Z6955 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4716 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5283 u38 38) u102 102),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2538 113),(R Z6202 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3488,Z7116,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3560,(R Z7177 u82 82),(R u65 Z27 65)⟩,⟨(R u22 Z881 22),(R Z4750 u76 76),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1644,(R Z5418 u90 90),Z1644,Z1644⟩,⟨(R u49 Z2608 49),(R Z6283 u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3742,(R Z7265 u82 82),(R u65 Z238 65)⟩,⟨(R u22 Z1091 22),Z4891,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2001,(R Z5566 u90 90),Z2001,Z2001⟩,⟨Z2883,Z6615,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z447 65),Z4026,(R Z7438 u85 85),(R u65 Z447 65)⟩,⟨Z1302,(R Z5010 u76 76),Z1302,Z1302⟩,⟨(R u44 Z2151 44),(R (R Z5796 u38 38) u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3151 127),(R Z6836 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z704,(R Z4454 u112 112),(R (R Z7564 u88 88) u116 116),Z704⟩,⟨(R (R Z1446 u76 76) u90 90),Z5181,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2355,Z6071,Z2355,Z2355⟩,⟨(R u63 Z3272 63),(R Z7036 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R (R Z7196 u82 82) u85 85),(R u1 Z44 1)⟩,⟨Z966,(R Z4799 u90 90),Z966,Z966⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5460 u112 112),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),(R Z6350 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3795,(R (R Z7293 u85 85) u88 88),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R Z4915 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2039,(R Z5634 u112 112),Z2039,Z2039⟩,⟨(R u113 Z2953 113),(R (R Z6706 u116 116) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z503,(R (R (R Z4086 u38 38) u76 76) u102 102),(R (R Z7498 u88 88) u116 116),Z503⟩,⟨Z1363,(R Z5039 u76 76),Z1363,Z1363⟩,⟨Z2189,(R (R (R Z5813 u38 38) u102 102) u112 112),Z2189,Z2189⟩,⟨Z3198,(R Z6907 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z720,Z4530,(R Z7642 u122 122),Z720⟩,⟨(R Z1497 u85 85),Z5221,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6130,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3328,Z7057,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R (R (R Z7214 u82 82) u88 88) u122 122),(R u65 Z116 65)⟩,⟨Z983,(R (R Z4822 u90 90) u112 112),Z983,Z983⟩,⟨(R u100 Z1798 100),Z5493,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2790,(R (R Z6398 u88 88) u122 122),Z2790,Z2790⟩⟩,⟨⟨Z360,Z3849,(R Z7340 u116 116),Z360⟩,⟨(R u22 Z1198 22),(R Z4955 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2104,(R Z5689 u112 112),Z2104,Z2104⟩,⟨Z3018,(R Z6751 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z562 u76 76),Z4170,(R Z7515 u88 88),(R Z562 u76 76)⟩,⟨Z1392,Z5071,Z1392,Z1392⟩,⟨(R u44 Z2249 44),Z5850,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3228 u122 122),(R Z6936 u85 85),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z744 79),Z4638,(R Z7730 u116 116),(R u79 Z744 79)⟩,⟨(R u22 Z1514 22),Z5260,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2524 49),(R (R Z6177 u82 82) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3437,(R Z7091 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z173,Z3694,(R Z7238 u82 82),Z173⟩,⟨(R u22 Z1032 22),Z4858,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1886,(R (R Z5528 u90 90) u112 112),Z1886,Z1886⟩,⟨(R u127 Z2841 127),Z6539,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z397,Z3883,(R (R Z7404 u85 85) u88 88),Z397⟩,⟨(R Z1285 u90 90),(R (R Z4977 u76 76) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2135,(R Z5734 u112 112),Z2135,Z2135⟩,⟨Z3086,(R Z6789 u85 85),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z648 79),Z4246,(R (R Z7536 u88 88) u116 116),(R u79 Z648 79)⟩,⟨Z1408,Z5137,Z1408,Z1408⟩,⟨Z2319,Z6015,Z2319,Z2319⟩,⟨(R u127 Z3256 127),Z6960,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4730,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5290,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2543 49),(R Z6210 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3496,Z7131,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3527,Z7156,(R u1 Z7 1)⟩,⟨(R u79 Z787 79),(R Z4738 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5297,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3703,(R Z7244 u82 82),(R u100 Z183 100)⟩,⟨(R u22 Z1080 22),(R (R Z4873 u38 38) u102 102),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z1897,(R Z5539 u90 90),Z1897,Z1897⟩,⟨(R u127 Z2852 127),(R Z6558 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z3974 u76 76),(R Z7411 u85 85),(R Z404 u88 88)⟩,⟨Z1291,(R Z4988 u76 76),Z1291,Z1291⟩,⟨(R u44 Z2140 44),Z5740,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6796 u88 88),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4378 u90 90),(R Z7546 u88 88),(R u79 Z660 79)⟩,⟨Z1413,(R (R Z5158 u38 38) u102 102),Z1413,Z1413⟩,⟨Z2338,(R Z6034 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3261 127),(R Z6981 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R (R Z7185 u82 82) u116 116),(R u65 Z32 65)⟩,⟨Z926,Z4766,Z926,Z926⟩,⟨(R Z1656 u88 88),(R (R Z5427 u90 90) u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2635 113),(R Z6306 u85 85),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z275,Z3759,(R (R Z7275 u82 82) u116 116),Z275⟩,⟨(R u22 Z1096 22),(R Z4899 u112 112),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2009,(R (R Z5573 u90 90) u112 112),Z2009,Z2009⟩,⟨(R Z2906 u116 116),Z6639,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z459,Z4042,(R Z7451 u85 85),Z459⟩,⟨Z1307,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1307,Z1307⟩,⟨Z2156,(R (R Z5801 u38 38) u102 102),Z2156,Z2156⟩,⟨(R u127 Z3163 127),(R Z6881 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z709,(R (R Z4478 u38 38) u102 102),Z7581,Z709⟩,⟨Z1467,Z5190,Z1467,Z1467⟩,⟨(R Z2369 u38 38),(R Z6098 u122 122),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3294 127),(R Z7041 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R (R Z7202 u82 82) u88 88),(R u65 Z66 65)⟩,⟨Z972,Z4806,Z972,Z972⟩,⟨(R u100 Z1752 100),(R (R Z5474 u38 38) u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2732 113),(R Z6363 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3813,(R Z7308 u88 88),(R u79 Z334 79)⟩,⟨Z1187,(R Z4922 u76 76),Z1187,Z1187⟩,⟨(R (R Z2053 u36 36) u38 38),Z5656,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2972,(R Z6717 u88 88),Z2972,Z2972⟩⟩,⟨⟨(R Z510 u90 90),(R Z4110 u76 76),(R Z7503 u88 88),(R Z510 u90 90)⟩,⟨Z1371,(R Z5045 u76 76),Z1371,Z1371⟩,⟨Z2230,Z5821,Z2230,Z2230⟩,⟨Z3203,(R (R Z6914 u82 82) u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4590 u38 38) u102 102),Z7671,(R u15 Z727 15)⟩,⟨Z1503,(R Z5228 u90 90),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6146,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3380,(R Z7070 u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3666,(R Z7220 u82 82),(R u65 Z128 65)⟩,⟨Z988,Z4836,Z988,Z988⟩,⟨(R u100 Z1845 100),(R Z5504 u112 112),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6446 u122 122),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z374,Z3866,(R Z7361 u122 122),Z374⟩,⟨Z1207,(R Z4961 u76 76),Z1207,Z1207⟩,⟨Z2112,(R (R Z5717 u38 38) u102 102),Z2112,Z2112⟩,⟨(R u127 Z3049 127),(R Z6760 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4194,(R (R Z7521 u88 88) u122 122),(R u44 Z585 44)⟩,⟨Z1397,(R Z5104 u90 90),Z1397,Z1397⟩,⟨(R u44 Z2261 44),Z5860,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3237 63),(R Z6946 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4684,(R Z7765 u122 122),(R u79 Z751 79)⟩,⟨Z1519,Z5267,Z1519,Z1519⟩,⟨(R u113 Z2529 113),(R Z6187 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,Z7096,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3539,(R Z7169 u122 122),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4743 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1606,(R Z5303 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2573 113),(R (R Z6230 u82 82) u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3727,(R Z7251 u82 82),(R u1 Z200 1)⟩,⟨(R u22 Z1084 22),(R Z4879 u112 112),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z1918 u102 102),(R (R (R Z5552 u38 38) u90 90) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2869,(R Z6566 u122 122),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z415 1),(R Z3994 u90 90),(R Z7423 u85 85),(R u1 Z415 1)⟩,⟨Z1295,(R Z4996 u76 76),Z1295,Z1295⟩,⟨Z2144,(R Z5748 u112 112),Z2144,Z2144⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z6804 u88 88),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z689,(R Z4402 u90 90),(R (R Z7551 u88 88) u122 122),Z689⟩,⟨Z1429,(R (R Z5162 u38 38) u102 102),Z1429,Z1429⟩,⟨Z2344,Z6050,Z2344,Z2344⟩,⟨(R u63 Z3265 63),Z6997,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R (R Z7189 u82 82) u85 85),(R u1 Z37 1)⟩,⟨Z949,(R (R Z4775 u38 38) u102 102),Z949,Z949⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5440,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2665,(R Z6323 u85 85),Z2665,Z2665⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3763,(R Z7281 u82 82),(R (R Z296 u86 86) u102 102)⟩,⟨Z1141,Z4903,Z1141,Z1141⟩,⟨Z2024,(R (R Z5599 u38 38) u102 102),Z2024,Z2024⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6662 u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z475,(R Z4051 u76 76),(R (R Z7486 u85 85) u116 116),Z475⟩,⟨Z1311,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1311,Z1311⟩,⟨Z2180,(R (R Z5805 u38 38) u102 102),Z2180,Z2180⟩,⟨Z3175,(R Z6887 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z713,Z4494,(R Z7604 u122 122),Z713⟩,⟨Z1471,(R (R Z5213 u38 38) u102 102),Z1471,Z1471⟩,⟨Z2380,(R Z6110 u85 85),Z2380,Z2380⟩,⟨Z3317,(R Z7046 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R (R Z7206 u82 82) u88 88),(R u1 Z89 1)⟩,⟨Z976,Z4811,Z976,Z976⟩,⟨Z1765,Z5481,Z1765,Z1765⟩,⟨(R u22 Z2757 22),(R Z6378 u88 88),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3830,(R (R Z7317 u88 88) u116 116),(R u79 Z343 79)⟩,⟨Z1191,(R (R (R Z4928 u38 38) u76 76) u102 102),Z1191,Z1191⟩,⟨(R u100 Z2063 100),(R (R Z5672 u38 38) u102 102),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2981,(R Z6731 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z524 15),Z4122,(R Z7508 u88 88),(R u15 Z524 15)⟩,⟨Z1381,(R (R Z5052 u76 76) u112 112),Z1381,Z1381⟩,⟨(R Z2238 u108 108),(R Z5833 u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3217,(R Z6918 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4606 u38 38) u102 102) u112 112),(R Z7687 u122 122),(R u15 Z732 15)⟩,⟨Z1507,(R Z5232 u90 90),Z1507,Z1507⟩,⟨(R u44 Z2465 44),(R Z6159 u116 116),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3397,(R Z7082 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3684,(R (R Z7226 u82 82) u122 122),Z141⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z4847,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R Z5512 u38 38) u90 90) u102 102),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u63 Z2811 63),Z6494,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z379,Z3875,(R Z7395 u116 116),Z379⟩,⟨Z1260,(R (R Z4966 u76 76) u90 90),Z1260,Z1260⟩,⟨Z2119,(R (R (R Z5721 u38 38) u102 102) u112 112),Z2119,Z2119⟩,⟨(R u127 Z3057 127),(R Z6765 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4210,(R Z7527 u88 88),(R u15 Z622 15)⟩,⟨Z1401,(R Z5114 u90 90),Z1401,Z1401⟩,⟨(R u44 (R Z2267 u36 36) 44),Z5955,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u127 Z3248 127),(R Z6950 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z758,Z4706,(R (R Z7831 u116 116) u122 122),Z758⟩,⟨Z1536,(R (R Z5280 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2534 113),(R Z6195 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3463,(R Z7104 u116 116),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,(R (R Z7174 u82 82) u88 88),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4747 u76 76) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1629,Z5310,Z1629,Z1629⟩,⟨(R u49 Z2596 49),Z6246,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3733,(R (R Z7256 u82 82) u122 122),(R u65 Z225 65)⟩,⟨(R u22 Z1088 22),Z4887,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z1977,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1977,Z1977⟩,⟨Z2878,(R Z6591 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4014 u38 38) u102 102),(R Z7435 u85 85),(R u65 Z440 65)⟩,⟨Z1299,(R Z5007 u76 76),Z1299,Z1299⟩,⟨(R u44 Z2148 44),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3137 63),(R Z6817 u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z697,Z4422,(R (R Z7561 u88 88) u116 116),Z697⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5174 u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2349,Z6062,Z2349,Z2349⟩,⟨(R u63 Z3269 63),(R Z7033 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R (R Z7193 u82 82) u85 85),(R u1 Z41 1)⟩,⟨Z961,Z4781,Z961,Z961⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5456,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2672 u36 36),(R Z6343 u85 85),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z300,Z3773,(R (R Z7290 u82 82) u116 116),Z300⟩,⟨(R (R Z1176 u85 85) u88 88),(R Z4909 u76 76),(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨Z2029,(R (R Z5618 u38 38) u102 102),Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R Z6691 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z483,(R Z4070 u76 76),(R Z7491 u88 88),Z483⟩,⟨Z1356,(R Z5033 u76 76),Z1356,Z1356⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5810 u38 38) u102 102),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3194,(R Z6904 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z717,Z4510,(R (R Z7631 u116 116) u122 122),Z717⟩,⟨(R Z1494 u85 85),(R Z5218 u112 112),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6118,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3324,(R Z7051 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,(R (R Z7211 u82 82) u88 88),(R u1 Z101 1)⟩,⟨Z980,(R (R (R Z4817 u38 38) u90 90) u102 102),Z980,Z980⟩,⟨(R Z1789 u36 36),(R Z5490 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u22 Z2771 22),(R (R Z6391 u88 88) u116 116),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨Z353,Z3843,(R Z7331 u122 122),Z353⟩,⟨(R u22 Z1195 22),(R Z4934 u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2083,(R (R Z5679 u38 38) u102 102),Z2083,Z2083⟩,⟨Z2989,(R Z6748 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z555 79),Z4146,(R Z7512 u88 88),(R u79 Z555 79)⟩,⟨Z1388,Z5068,Z1388,Z1388⟩,⟨(R u44 Z2245 44),(R Z5843 u112 112),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3225 u122 122),(R Z6933 u85 85),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4618 u38 38) u102 102),Z7716,(R u15 Z741 15)⟩,⟨(R u22 Z1511 22),Z5245,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2509 49),(R Z6170 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R Z7087 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3690,(R (R Z7235 u82 82) u116 116),(R Z164 u36 36)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z4855 u112 112),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z5521 u90 90),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u127 Z2834 127),(R Z6523 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z390,Z3880,(R (R Z7400 u85 85) u88 88),Z390⟩,⟨Z1280,(R (R Z4973 u76 76) u90 90),Z1280,Z1280⟩,⟨Z2130,Z5729,Z2130,Z2130⟩,⟨Z3068,(R Z6776 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z645 79),(R Z4238 u112 112),(R Z7532 u88 88),(R u79 Z645 79)⟩,⟨Z1405,(R (R Z5129 u38 38) u102 102),Z1405,Z1405⟩,⟨Z2304,Z5991,Z2304,Z2304⟩,⟨(R u127 Z3252 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4718 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1549 u90 90),(R (R Z5284 u38 38) u102 102),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2540 113),(R Z6203 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3489,(R Z7117 u122 122),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3563,(R Z7178 u82 82),(R u65 Z28 65)⟩,⟨Z888,Z4751,Z888,Z888⟩,⟨Z1645,(R Z5419 u90 90),Z1645,Z1645⟩,⟨(R u49 Z2610 49),(R Z6290 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z244 u85 85),Z3745,(R (R Z7269 u82 82) u116 116),(R Z244 u85 85)⟩,⟨(R u22 Z1092 22),Z4892,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2002,(R Z5567 u90 90),Z2002,Z2002⟩,⟨Z2884,(R Z6619 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z449 65),Z4028,(R (R Z7441 u85 85) u116 116),(R u65 Z449 65)⟩,⟨Z1303,(R Z5011 u76 76),Z1303,Z1303⟩,⟨(R u44 Z2152 44),(R (R Z5797 u38 38) u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3152 127),(R Z6845 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z705,Z4458,(R (R (R Z7565 u88 88) u116 116) u122 122),Z705⟩,⟨Z1447,(R Z5183 u112 112),Z1447,Z1447⟩,⟨Z2358,Z6075,Z2358,Z2358⟩,⟨(R u63 Z3273 63),(R Z7037 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R (R Z7198 u82 82) u85 85),(R u1 Z45 1)⟩,⟨Z967,Z4800,Z967,Z967⟩,⟨(R (R Z1734 u36 36) u38 38),Z5461,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2707 49),(R Z6354 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3797,(R Z7296 u85 85),(R u15 Z309 15)⟩,⟨(R u22 Z1183 22),(R Z4916 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2040,(R Z5648 u112 112),Z2040,Z2040⟩,⟨(R u113 Z2955 113),(R Z6710 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7499 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1364,(R Z5041 u76 76),Z1364,Z1364⟩,⟨(R u44 Z2191 44),(R (R Z5814 u38 38) u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3199,(R Z6908 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z721,Z4534,Z7646,Z721⟩,⟨(R Z1499 u85 85),(R Z5222 u90 90),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2401,Z6131,Z2401,Z2401⟩,⟨Z3351,Z7058,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R Z7215 u82 82),(R u65 Z117 65)⟩,⟨Z984,(R Z4823 u90 90),Z984,Z984⟩,⟨(R u100 Z1799 100),(R Z5495 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2800 u102 102),(R (R Z6399 u88 88) u122 122),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z365,Z3854,(R Z7342 u122 122),Z365⟩,⟨Z1199,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1199,Z1199⟩,⟨Z2105,(R Z5694 u112 112),Z2105,Z2105⟩,⟨(R u63 Z3024 63),(R Z6752 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4174 u112 112),(R Z7516 u88 88),(R u44 Z574 44)⟩,⟨Z1393,(R Z5088 u90 90),Z1393,Z1393⟩,⟨(R u44 Z2252 44),(R Z5853 u112 112),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3229 u122 122),(R Z6939 u85 85),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z745 79),Z4646,(R (R Z7731 u116 116) u122 122),(R u79 Z745 79)⟩,⟨(R u22 Z1515 22),Z5263,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2525 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,(R (R Z7092 u88 88) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3696,(R Z7239 u82 82),(R u100 Z174 100)⟩,⟨Z1049,(R (R Z4868 u38 38) u102 102),Z1049,Z1049⟩,⟨(R Z1892 u38 38),(R Z5531 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2846 127),Z6543,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3884,(R (R Z7407 u85 85) u88 88),(R Z400 u88 88)⟩,⟨(R Z1286 u90 90),(R Z4980 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2136,Z5735,Z2136,Z2136⟩,⟨(R u44 Z3087 44),(R Z6791 u85 85),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z656 79),Z4248,(R Z7537 u88 88),(R u79 Z656 79)⟩,⟨Z1409,(R (R Z5139 u38 38) u102 102),Z1409,Z1409⟩,⟨Z2326,(R Z6019 u116 116),Z2326,Z2326⟩,⟨(R u127 Z3257 127),Z6967,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4733 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5292,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6211 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3498,Z7133,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34860 ok34860)
