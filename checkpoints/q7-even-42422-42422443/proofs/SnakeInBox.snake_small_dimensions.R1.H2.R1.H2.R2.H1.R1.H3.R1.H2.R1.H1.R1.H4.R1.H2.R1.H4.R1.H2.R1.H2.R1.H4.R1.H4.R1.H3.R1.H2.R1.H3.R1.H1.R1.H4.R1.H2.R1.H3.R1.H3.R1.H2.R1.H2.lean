import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s33838 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 1044946171204403274) (lf 57349)) (node (lf 4362346513) (lf 837755296490520604) (lf 4362346513) (lf 4362346513)) (node (lf 15637995717) (lf 1004403881905946644) (lf 15637995717) (lf 15637995717)) (node (lf 7584210991) (lf 1044912086612508684) (lf 7584210991) (lf 7584210991))) (node (node (lf 1188959098322862084) (lf 3539325) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 61026049810447) (lf 1116998268757737512) (lf 61026049810447) (lf 61026049810447)) (node (lf 50033618214931) (lf 1004411580903374904) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 6789167522324991524902) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956877) (lf 138546787147816) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957927) (lf 864793388674187322) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 1099005867393450088) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 846770195682263082) (lf 1007727) (lf 1007727))) (node (node (lf 10537361555) (lf 918820095554453520) (lf 10537361555) (lf 10537361555)) (node (lf 1581245) (lf 9150666037728258162766) (lf 1581245) (lf 1581245)) (node (lf 7047258181) (lf 891787498916200456) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 101162318233656) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335431) (lf 3391835) (lf 9003056064037875679324) (lf 1335431)) (node (lf 1368103) (lf 8855274910680699322396) (lf 1368103) (lf 1368103)) (node (lf 12175328519691862294538) (lf 860285396503117862) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323242088) (lf 8560054943508725055508) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403029131) (lf 89619861667856) (lf 10403029131) (lf 10403029131)) (node (lf 1581201) (lf 131948912214056) (lf 1581201) (lf 1581201)) (node (lf 48933972369429) (lf 909834889686761540) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643749955258445145505848) (lf 7305739406784581795878) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161207443) (lf 1080963977066709046) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 112163071623232) (lf 12953526455) (lf 12953526455)) (node (lf 51133398294557) (lf 7748299118475156291592) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 8560118010396182773810) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569877) (lf 1080943082922639376) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 860264503768612872) (lf 1564859) (lf 1564859)) (node (lf 7986798631) (lf 9003056017858387312648) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 7453376421863937851452) (lf 3326247) (lf 3326247)))) (node (node (node (lf 172037) (lf 3342691) (lf 172037) (lf 172037)) (node (lf 2751782921) (lf 9150512887853136592924) (lf 2751782921) (lf 2751782921)) (node (lf 121509793849541) (lf 1004423674323501094) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846315731) (lf 7453331363877431509012) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940491) (lf 819744752848519196) (lf 9731940491) (lf 9731940491)) (node (lf 16308986035) (lf 112161863663662) (lf 16308986035) (lf 16308986035)) (node (lf 64327135043605) (lf 1004418178912763974) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255332411) (lf 882796792335859750) (lf 8255332411) (lf 8255332411))) (node (node (lf 1286293) (lf 105564055699520) (lf 1286293) (lf 1286293)) (node (lf 67623924949035) (lf 9150666030031676768320) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827035) (lf 7231889363602151653384) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 1098976173398786098) (lf 17249018049) (lf 17249018049))) (node (node (lf 6936696433977169445004) (lf 9297996761853464100880) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 105012487979016) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 747674511205515276) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277107) (lf 8560280145480326545468) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4765048839) (lf 3195253) (lf 4765048839) (lf 4765048839)) (node (lf 12550791339) (lf 112162400288808) (lf 12550791339) (lf 12550791339)) (node (lf 1071978770998051014) (lf 1044957720505810986) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980582645) (lf 9002920916466635718676) (lf 16980582645) (lf 16980582645))) (node (node (lf 3154239495) (lf 105564055535656) (lf 3154239495) (lf 3154239495)) (node (lf 134153036562610) (lf 864791189650931766) (lf 134153036562610) (lf 134153036562610)) (node (lf 135804116164759) (lf 1044957723190165586) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366077) (lf 9003056034351061729318) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416376981) (lf 119857706909780) (lf 12416376981) (lf 12416376981)) (node (lf 68723839311931) (lf 1080983771027472474) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 9002839845076273135624) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 891813887195267128) (lf 3211529) (lf 3211529))) (node (node (lf 1564833) (lf 7896134284241535614992) (lf 1564833) (lf 1564833)) (node (lf 13758931077) (lf 1004413776973873164) (lf 13758931077) (lf 13758931077)) (node (lf 8255266859) (lf 8117396131735627300876) (lf 8255266859) (lf 8255266859)) (node (lf 3522881) (lf 990899676335767620) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 90119) (lf 3211601) (lf 990907372917162066) (lf 90119)) (node (lf 10805813393) (lf 1080949679992406044) (lf 10805813393) (lf 10805813393)) (node (lf 15570878660) (lf 1004411578487455764) (lf 15570878660) (lf 15570878660)) (node (lf 16175194347) (lf 6789149498030877360148) (lf 16175194347) (lf 16175194347))) (node (node (lf 1188972292932182020) (lf 3506559) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 11745452199) (lf 117661435084840) (lf 11745452199) (lf 11745452199)) (node (lf 133605361377491) (lf 990896933730746424) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 8117333095634495160358) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 864786796906020910) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 112162668970042) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 6124949611188743929864) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105591) (lf 882798991359115306) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 8855139796094808195088) (lf 12550627475) (lf 12550627475)) (node (lf 16980123837) (lf 1135024762163740756) (lf 16980123837) (lf 16980123837)) (node (lf 893029) (lf 945830694444744712) (lf 893029) (lf 893029)) (node (lf 3490077) (lf 9003002001051137835064) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 30239724199943) (lf 864776895999770652) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314784459) (lf 860290894061338662) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990771) (lf 9002812830075578630164) (lf 1990771) (lf 1990771))) (node (node (lf 13624270987) (lf 878307490117713936) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 1117010363385823272) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 107758045659199) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283625) (lf 8117396146029278461990) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7748434236364146507923) (lf 112162669617210) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 1135019269169315904) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369885) (lf 9002677715489687502856) (lf 8389369885) (lf 8389369885)) (node (lf 8658067569) (lf 9002857882564526833714) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280084) (lf 783705505637187600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222010401) (lf 1004393985495842824) (lf 35738222010401) (lf 35738222010401)) (node (lf 15638257863) (lf 6936642381429482881036) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 891816087560699964) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 1080949679992766492) (lf 57727112241161) (lf 57727112241161)) (node (lf 120960038027460) (lf 122606687453222) (lf 120960038027460) (lf 120960038027460)) (node (lf 2007157) (lf 846758101054357524) (lf 2007157) (lf 2007157))) (node (node (lf 9731940485) (lf 927831143905607708) (lf 9731940485) (lf 9731940485)) (node (lf 8929061901273685835922) (lf 963865983540953134) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400518164) (lf 122608834936902) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980599003) (lf 8560199068592405823526) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 1080971125838446656) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393259) (lf 963883583645859918) (lf 138001394393259) (lf 138001394393259)) (node (lf 1056857) (lf 7231925392399170682888) (lf 1056857) (lf 1056857)) (node (lf 3187075) (lf 8117414170323392626744) (lf 3187075) (lf 3187075))) (node (node (lf 8117414155484147122316) (lf 7896071233846752313360) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 105012488142856) (lf 680003) (lf 680003)) (node (lf 16175145189) (lf 765688908372852748) (lf 16175145189) (lf 16175145189)) (node (lf 3424567) (lf 9003056046445689634876) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 15772115115) (lf 1135007169977434152) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092016033906830) (lf 860288695843356722) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 945837292856688660) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 113260637044776) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 112162400534582) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 120959097602136) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672121417788) (lf 9002812842170206535722) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416360585) (lf 136350381572180) (lf 12416360585) (lf 12416360585)) (node (lf 1423205656265465914) (lf 1135039061183922288) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1990887) (lf 7748479262460251439112) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 909828285704781880) (lf 3178765) (lf 3178765))) (node (node (lf 1564827) (lf 981863889644453904) (lf 1564827) (lf 1564827)) (node (lf 47834057990151) (lf 122604942458892) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 846753701665669132) (lf 16846250187) (lf 16846250187)) (node (lf 3227973) (lf 9003002007648207601732) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3293523) (lf 1098993765584830546) (lf 548883)) (node (lf 1368227) (lf 9150368772665060474908) (lf 1368227) (lf 1368227)) (node (lf 15570878600) (lf 105013293285396) (lf 15570878600) (lf 15570878600)) (node (lf 16040943823) (lf 747678907909849108) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187977) (lf 10939293736) (lf 1187977) (lf 1187977)) (node (lf 16040452263) (lf 113255335444520) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970954113218) (lf 1098983324787834936) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077753) (lf 6936777503711955402790) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422773267) (lf 1080959579020197934) (lf 3422773267) (lf 3422773267)) (node (lf 9076653868811560468630) (lf 8855364999165921312826) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 630578720528236552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 990885382684606506) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 819734300642836496) (lf 14698373275) (lf 14698373275)) (node (lf 16980091037) (lf 1117024657037197396) (lf 16980091037) (lf 16980091037)) (node (lf 16443580645) (lf 990866690986934280) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 7305793462074738245692) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 10847144912192706764806) (lf 112160655704092) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 120410416439435) (lf 1004411579695415334) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255332403) (lf 7453313349478921994260) (lf 8255332403) (lf 8255332403))) (node (node (lf 7453250302387237781643) (lf 963877532305375248) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1378164162030911539) (lf 1135039055815114792) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 64327672078421) (lf 1004423676336767044) (lf 64327672078421) (lf 64327672078421)) (node (lf 9445854497302812360888) (lf 7231970444888118886438) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1243039678521843730) (lf 981886984287633466) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 2039993) (lf 8855365002464456196160) (lf 2039993) (lf 2039993)) (node (lf 139103053766813) (lf 7231871349203642138632) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 9002902918560800620594) (lf 8658034753) (lf 8658034753))) (node (node (lf 86322065875085) (lf 7896026197850478526480) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 882810539452432392) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 8559955859918876213260) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 909830486070214716) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 10920940896786378440712) (lf 9150566931048665137180) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 990904631520952460) (lf 1004403883382341674) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867093) (lf 7748515297854340235284) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112710479093893) (lf 1080953531236483100) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685041813) (lf 1135002771931168814) (lf 12685041813) (lf 12685041813)) (node (lf 65426915254343) (lf 122609103208522) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846250203) (lf 990883183661350950) (lf 16846250203) (lf 16846250203))) (node (node (lf 1499287) (lf 13691543636) (lf 1499287) (lf 1499287)) (node (lf 138001260044443) (lf 1135020369486250062) (lf 138001260044443) (lf 138001260044443)) (node (lf 942181) (lf 6936804508817045258248) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 7305793459875714990136) (lf 3260675) (lf 3260675))) (node (node (lf 270351) (lf 9298023783451228373008) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 860268902083624972) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 8560090967907697573900) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 8560199085085080240196) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3473785) (lf 11208417415) (lf 11208417415)) (node (lf 1548459) (lf 1080966172666970152) (lf 1548459) (lf 1548459)) (node (lf 925713) (lf 105015306551346) (lf 925713) (lf 925713)) (node (lf 7986798647) (lf 81371108933652) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706439) (lf 117660831105064) (lf 13892706439) (lf 13892706439)) (node (lf 65424767508519) (lf 7896134305132256542774) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901719) (lf 12818677848) (lf 8120901719) (lf 8120901719)) (node (lf 141304224522429) (lf 828755795830571050) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 101165808402580) (lf 1117010368419266646) (lf 101165808402580) (lf 101165808402580)) (node (lf 106115557187741) (lf 1080977167783460942) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925315) (lf 846751503984590856) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 9002920936257845018680) (lf 3326221) (lf 3326221))) (node (node (lf 1826967) (lf 8855401004873196158992) (lf 1826967) (lf 1826967)) (node (lf 12027736550504384708614) (lf 122604942622732) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930667) (lf 9002857861673805905932) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162439) (lf 990900775847395398) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 127550597431384) (lf 1204357)) (node (lf 19596607528) (lf 9150404801462079504412) (lf 19596607528) (lf 19596607528)) (node (lf 50033081278475) (lf 122605479493652) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040714415) (lf 9002758786880050085908) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033271307) (lf 13691543619) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 1117005965339246632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 105015977639996) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943320) (lf 801732000385220646) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10403094675) (lf 864791194952532022) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 1135009369000935482) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241869909) (lf 6124985639985762959368) (lf 6241869909) (lf 6241869909)) (node (lf 2023663) (lf 1098971775352274986) (lf 2023663) (lf 2023663))) (node (node (lf 33537319477269) (lf 927820693310341136) (lf 33537319477269) (lf 33537319477269)) (node (lf 516155) (lf 9298239996915272777818) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 8560280116893024223240) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 8117450201319434911804) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3195235) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 1117004868243882012) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 1004418176765280294) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16443662547) (lf 828743702544842772) (lf 16443662547) (lf 16443662547))) (node (node (lf 1206973497100812292) (lf 89620666974236) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12550856883) (lf 918839888777314350) (lf 12550856883) (lf 12550856883)) (node (lf 64327403610133) (lf 122608700719172) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153058410180968632) (lf 8560136018197622521894) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10537312403) (lf 1135009369000796218) (lf 10537312403) (lf 10537312403)) (node (lf 67624059232307) (lf 1116998268757901376) (lf 67624059232307) (lf 67624059232307)) (node (lf 138553297944732) (lf 747672312182259720) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050873) (lf 1098976173398622258) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506840682637) (lf 918836588229115920) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197728441) (lf 909832137216704520) (lf 141300197728441) (lf 141300197728441)) (node (lf 66528037642281) (lf 6789149493632830849036) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506479) (lf 990895278289256508) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (node (lf 1342104577880973322) (lf 95663149137960) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 61028197556295) (lf 1004418177033715754) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250566740) (lf 882786898073387028) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1171471) (lf 100066497314856) (lf 1171471) (lf 1171471)) (node (lf 16443220153) (lf 9150422830154240180278) (lf 16443220153) (lf 16443220153)) (node (lf 12618104419557713788998) (lf 1099000918181838922) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072701) (lf 8560280133385698639910) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 963883583041880142) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 136353133035604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942147) (lf 828737104132898824) (lf 942147) (lf 942147)) (node (lf 3326211) (lf 8560172056890246201400) (lf 3326211) (lf 3326211))) (node (node (lf 10551816850932691550222) (lf 1080976070419546128) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1459221259480481796) (lf 860288693293219852) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 7305739392490930634764) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 8117513256112264724548) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 12617859212) (lf 927847081589604392) (lf 12617859212) (lf 12617859212)) (node (lf 63227757764691) (lf 1098983324385181746) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130775) (lf 1044916484659019796) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973581) (lf 131948912074792) (lf 1140973581) (lf 1140973581)) (node (lf 65424633159703) (lf 1116992771199762486) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696388745191374922) (lf 1044957723861254236) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1153060609606779068) (lf 7231970447087142141994) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1269787) (lf 1135043456478969976) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 8855401038958056620110) (lf 16980091067) (lf 16980091067)) (node (lf 8929278100447367282850) (lf 8117450172732132589576) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 945857084065988664) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 9298140877041540218896) (lf 1318945) (lf 1318945)) (node (lf 15503909063) (lf 1004393986301149204) (lf 15503909063) (lf 15503909063)) (node (lf 1639378441600868458) (lf 1044912086343942156) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3342663) (lf 1044943972449714246) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 111057922883658) (lf 90117)) (node (lf 270353) (lf 864776894657396764) (lf 270353) (lf 270353)) (node (lf 13356277897) (lf 860290892853379092) (lf 13356277897) (lf 13356277897)) (node (lf 7449960495) (lf 9003056020057410568204) (lf 7449960495) (lf 7449960495))) (node (node (lf 9740061023700435124228) (lf 3359103) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142112669538808283150) (lf 1135012667535654952) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 63228026183699) (lf 945860937456959544) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781943) (lf 6936741474914936373286) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 138551552344104) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 8855301948771138011194) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 134153237332076) (lf 138003542139091) (lf 138003542139091)) (node (lf 974959) (lf 9002857878166480322602) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 7600761199080276983824) (lf 10537361547) (lf 10537361547)) (node (lf 12953559197) (lf 9298239990318203011150) (lf 12953559197) (lf 12953559197)) (node (lf 860261) (lf 909801897425715208) (lf 860261) (lf 860261)) (node (lf 3277079) (lf 1098979471933505592) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3490139) (lf 1098999263142969436) (lf 1597575)) (node (lf 30239724216359) (lf 9150422815860589019164) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 1004400584578973734) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194345) (lf 9002776801278559600660) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476770955) (lf 819744752043212816) (lf 11476770955) (lf 11476770955)) (node (lf 1974465) (lf 136347495596072) (lf 1974465) (lf 1974465)) (node (lf 51132995625029) (lf 1004413780731969604) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955257345633878072) (lf 7453313359374526644262) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12013756563) (lf 1116992774085738550) (lf 12013756563) (lf 12013756563)) (node (lf 1515703) (lf 963882483328925760) (lf 1515703) (lf 1515703)) (node (lf 68725718605853) (lf 666607517547266056) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 9002839868166017318962) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569869) (lf 1116971880478474256) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 860268901815189512) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 1098953083654602760) (lf 6912794663) (lf 6912794663)) (node (lf 3375401) (lf 891816086218522684) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 7046766631) (lf 9298086840443081441308) (lf 7046766631) (lf 7046766631)) (node (lf 112713566560397) (lf 1044940128051331110) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846315699) (lf 846758099712180244) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246859) (lf 837759151358033948) (lf 10537246859) (lf 10537246859)) (node (lf 16308920467) (lf 1080976072432812078) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 122608834773062) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8255135803) (lf 8560172046994641551398) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220741) (lf 963875884313002048) (lf 1220741) (lf 1220741)) (node (lf 67623924883483) (lf 9298239982621621616704) (lf 67623924883483) (lf 67623924883483)) (node (lf 1827031) (lf 8117333079141820743688) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 7231970454783723536440) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117288054694580748428) (lf 918839886764048400) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 122604674023432) (lf 565315) (lf 565315)) (node (lf 16175145191) (lf 9002758782482003574796) (lf 16175145191) (lf 16175145191)) (node (lf 3309875) (lf 990895279363031100) (lf 3309875) (lf 3309875)))) (node (node (node (lf 79187223900077411688054791) (lf 3277173) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11745452171) (lf 927841584031383592) (lf 11745452171) (lf 11745452171)) (node (lf 999912930287337614) (lf 122606955888682) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712114405) (lf 945837291514511380) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301985295) (lf 105557613084712) (lf 5301985295) (lf 5301985295)) (node (lf 134152768077972) (lf 8855301946572114755638) (lf 134152768077972) (lf 134152768077972)) (node (lf 1108007568553951430) (lf 122609640243282) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329235005) (lf 1098969576329019430) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12416376969) (lf 131952334995540) (lf 12416376969) (lf 12416376969)) (node (lf 68723570860061) (lf 1117012568046501978) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 7231970428395444469768) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 8117459206319666413624) (lf 3227913) (lf 3227913))) (node (node (lf 1826977) (lf 9150512881256066826256) (lf 1826977) (lf 1826977)) (node (lf 1026932878448541828) (lf 945860934504169484) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7181262891) (lf 8560117989505461846028) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 1044942872669519940) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3342673) (lf 1098993765584666706) (lf 155655)) (node (lf 12953329821) (lf 1116978477548240924) (lf 12953329821) (lf 12953329821)) (node (lf 13289160840) (lf 1004413777510744084) (lf 13289160840) (lf 13289160840)) (node (lf 16175194343) (lf 6936723450620822208532) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731907719) (lf 3539327) (lf 9731907719) (lf 9731907719)) (node (lf 11745452175) (lf 131955086458920) (lf 11745452175) (lf 11745452175)) (node (lf 120410953375891) (lf 1004423675531460664) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440393817) (lf 8560054953404329705510) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3422724115) (lf 112161864310830) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 1080976073238118458) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 6789032397843495747592) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105583) (lf 8560172049193664806954) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 9150287701274697891856) (lf 14698111123) (lf 14698111123)) (node (lf 139101174472861) (lf 1080983764853276756) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852564549) (lf 8117513223126915891208) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 1044936275868319800) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 8855301932278463594524) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410282221707) (lf 882810541465698342) (lf 120410282221707) (lf 120410282221707)) (node (lf 7852679251) (lf 6936804515414115024916) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 112161125957648) (lf 11476885643) (lf 11476885643)) (node (lf 32439284424723) (lf 1080983764853276712) (lf 32439284424723) (lf 32439284424723)) (node (lf 46734814781461) (lf 107764958036036) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641238713) (lf 8560118003799113007142) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1220629) (lf 927843788759089210) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 927847081992372288) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556701) (lf 6272640657369000624136) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056893) (lf 882803389405626418) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736280076) (lf 6863008529720864587792) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 70922862567481) (lf 1004396184519131144) (lf 70922862567481) (lf 70922862567481)) (node (lf 15638257831) (lf 7231790286609372577804) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 909830484728037436) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 3825541129) (lf 1116978477548601372) (lf 3825541129) (lf 3825541129)) (node (lf 990904631520952460) (lf 1098983323579875366) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867123) (lf 9002857866071852417044) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537279629) (lf 89620667334684) (lf 10537279629) (lf 10537279629)) (node (lf 12685090995) (lf 981880382318870574) (lf 12685090995) (lf 12685090995)) (node (lf 1761367) (lf 1099000917913403462) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 909818391442309158) (lf 16980598971) (lf 16980598971))) (node (node (lf 10256777044238822162438) (lf 1116998271643877440) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 102816351084699) (lf 981897982155374670) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585337443753328672) (lf 8117369107938839773192) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3219847) (lf 8560136028093227171896) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615890572) (lf 8043645186436697161744) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1614019) (lf 122604674187272) (lf 1614019) (lf 1614019)) (node (lf 16712016101) (lf 8560054939110678544396) (lf 16712016101) (lf 16712016101)) (node (lf 3522871) (lf 891820484265033796) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (node (lf 15771984011) (lf 864793387331960872) (lf 15771984011) (lf 15771984011)) (node (lf 925775) (lf 882810542271004722) (lf 925775) (lf 925775)) (node (lf 8121147479) (lf 9002956945263654748180) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 113262784528424) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 1080976072969682998) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 122610311200856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245789) (lf 6936804527508742930474) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12416458889) (lf 136352529055828) (lf 12416458889) (lf 12416458889)) (node (lf 1423205656064114716) (lf 1135043459230433400) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1892547) (lf 846751502642413576) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 8117477220718175928376) (lf 3244301) (lf 3244301))) (node (node (lf 1826971) (lf 1080943082922999824) (lf 1826971) (lf 1826971)) (node (lf 56630687883271) (lf 1004423672578670604) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250155) (lf 8117414146134136815628) (lf 16846250155) (lf 16846250155)) (node (lf 3260741) (lf 1044942872938086468) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 9518817189505810874372) (lf 3391829) (lf 1044956066809086040) (lf 9518817189505810874372)) (node (lf 1400995) (lf 6863008536317934354460) (lf 1400995) (lf 1400995)) (node (lf 15570862216) (lf 122605479329812) (lf 15570862216) (lf 15570862216)) (node (lf 16040943791) (lf 8117315071340380995604) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 95668450910254) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 963883575726948392) (lf 96218744414351) (lf 96218744414351)) (node (lf 981902380672499858) (lf 1099000916973879352) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528305946681) (lf 7231925408891845099558) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570256915) (lf 1116988376039227438) (lf 5570256915) (lf 5570256915)) (node (lf 1515577) (lf 9150512904345811009594) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 8117197971152999383048) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 8560280135584721895466) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 837748699420753936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 1135039055815114836) (lf 16980091037) (lf 16980091037)) (node (lf 15638241477) (lf 1044909887320686600) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 7453367414664683094076) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 963882480913006620) (lf 100617059360903) (lf 100617059360903)) (node (lf 129206509461643) (lf 909832139229970470) (lf 129206509461643) (lf 129206509461643)) (node (lf 7718199347) (lf 828743701202665492) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 1080953530431176720) (lf 1155085) (lf 1155085)) (node (lf 1378164161762451474) (lf 1135043453861691432) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 51133264076821) (lf 1044942878508122180) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410315284664) (lf 7453331373773036159014) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1243039678052057092) (lf 1080966176089964602) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711688377) (lf 9150512907644345892928) (lf 16711688377) (lf 16711688377)) (node (lf 139103053652125) (lf 747672310840082440) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056881) (lf 9002920932959310135346) (lf 1056881) (lf 1056881))) (node (node (lf 121506572230805) (lf 8043600150440423374864) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601568) (lf 1004410478170505224) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 9002677717688710758412) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 945859281747066940) (lf 3359023) (lf 3359023)))) (node (node (node (lf 882786900221427845) (lf 3260781) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1400875) (lf 9298140883638609985564) (lf 1400875) (lf 1400875)) (node (lf 120960037978252) (lf 882810541734133802) (lf 120960037978252) (lf 120960037978252)) (node (lf 13724936103172250681444) (lf 882786896731209748) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13758472325) (lf 1116982328255512604) (lf 13758472325) (lf 13758472325)) (node (lf 16443220147) (lf 7084387493895012302902) (lf 16443220147) (lf 16443220147)) (node (lf 48934106488855) (lf 1004423676739420234) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846250171) (lf 1044926379995103270) (lf 16846250171) (lf 16846250171))) (node (node (lf 1761431) (lf 119860458971226) (lf 1761431) (lf 1761431)) (node (lf 7010609527555859234970) (lf 117661435084884) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876647) (lf 7231952413996934955016) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 7748515317645549535288) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 927853683088670736) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 1004384090159480844) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 9002812825677532119052) (lf 7449976939) (lf 7449976939)) (node (lf 3277117) (lf 909834884116725828) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355901063) (lf 3506553) (lf 13355901063) (lf 13355901063)) (node (lf 1400973) (lf 1116994970222805032) (lf 1400973) (lf 1400973)) (node (lf 184725470298128) (lf 1004423675128807474) (lf 184725470298128) (lf 184725470298128)) (node (lf 7986667575) (lf 1098959680724205588) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 119857706909736) (lf 13892968591) (lf 13892968591)) (node (lf 30239992635415) (lf 8043708257722201391158) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901717) (lf 14966161496) (lf 8120901717) (lf 8120901717)) (node (lf 139104664395965) (lf 8117396148228301717546) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 101165137297544) (lf 1135026963804553306) (lf 101165137297544) (lf 101165137297544)) (node (lf 139101174472891) (lf 1117005965339295822) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925283) (lf 9002857859474782650376) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 945857082723811384) (lf 3375377) (lf 3375377))) (node (node (lf 1564815) (lf 9150548910053085855760) (lf 1564815) (lf 1564815)) (node (lf 14430101703) (lf 1098983321835044876) (lf 14430101703) (lf 14430101703)) (node (lf 13429788193594314408036) (lf 882782498684698636) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211591) (lf 108858899628102) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1099005860212703320) (lf 1335429)) (node (lf 160535408869380) (lf 918836589034422300) (lf 160535408869380) (lf 160535408869380)) (node (lf 58829174300683) (lf 1098983322371915796) (lf 58829174300683) (lf 58829174300683)) (node (lf 8855513644349823500462) (lf 6789167512429386874900) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885902347) (lf 10939433027) (lf 2885902347) (lf 2885902347)) (node (lf 1581231) (lf 1135020364117164072) (lf 1581231) (lf 1581231)) (node (lf 51133264076883) (lf 1044957721713770556) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950943288) (lf 9002812839971183280166) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013707411) (lf 112162401181750) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 9298239979323086733370) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369947) (lf 6789068426640514777096) (lf 8389369947) (lf 8389369947)) (node (lf 2023647) (lf 7231952437086679138354) (lf 2023647) (lf 2023647))) (node (node (lf 33537319477261) (lf 79170474672144) (lf 33537319477261) (lf 33537319477261)) (node (lf 516151) (lf 9298276025712291807322) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 990866692060708872) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 8560172059089269456956) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3228003) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 1135019266753396764) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634004080183119200394) (lf 105014501244966) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662515) (lf 9002839851673342902292) (lf 16443662515) (lf 16443662515))) (node (node (lf 1206980094371930122) (lf 85766403588124) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12282388627) (lf 864786791604420654) (lf 12282388627) (lf 12282388627)) (node (lf 64327672045637) (lf 1098986074036666436) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056315) (lf 846767996659007526) (lf 2056315) (lf 2056315))) (node (node (lf 1220755) (lf 112163072270400) (lf 1220755) (lf 1220755)) (node (lf 33539064422427) (lf 1135012667535818816) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135028616763637916) (lf 9002758780282980319240) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249050865) (lf 9003001997752602951730) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572181645) (lf 7896044212248988041232) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526433) (lf 1004413776705437704) (lf 12953526433) (lf 12953526433)) (node (lf 13282196226605860044900) (lf 7231871351402665394188) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522863) (lf 1044938474623008828) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 2617319431) (lf 2617319431)) (node (lf 1342130966965370923) (lf 1080959575597105192) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 43435743043599) (lf 105014769680426) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028083) (lf 9002893894868871446548) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154255887) (lf 107214597963816) (lf 3154255887) (lf 3154255887)) (node (lf 16443187349) (lf 9297996782744185028662) (lf 16443187349) (lf 16443187349)) (node (lf 12618104419557713788950) (lf 115461539430482) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 70926889558125) (lf 990883184735125542) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642887) (lf 1080977171206242382) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 138552156323924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13060808272824844976194) (lf 8117396129536604045320) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3350935) (lf 882806689282687032) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 1117004867438575632) (lf 1319067) (lf 1319067)) (node (lf 11953940565910645915652) (lf 882810539720867852) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960523) (lf 7453313345080875483148) (lf 7449960523) (lf 7449960523)) (node (lf 3440961) (lf 8560235113882099269700) (lf 3440961) (lf 3440961)))) (node (node (node (lf 22541129293831) (lf 3375485) (lf 22541129293831) (lf 22541129293831)) (node (lf 1433647) (lf 105558753935400) (lf 1433647) (lf 1433647)) (node (lf 63228026200147) (lf 1099000916571226162) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130743) (lf 9003056024455457079316) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 136350381572136) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855654) (lf 8855419040162426601526) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765561280206010400794) (lf 122610311331932) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1139548161054572732) (lf 846770194340085802) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3959660571) (lf 702640709391581200) (lf 3959660571) (lf 3959660571)) (node (lf 12685107357) (lf 9150548944137946316878) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 8560172030501967134728) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 9002956965054864048184) (lf 3178773) (lf 3178773))) (node (node (lf 2214830097) (lf 9150666003643397701648) (lf 2214830097) (lf 2214830097)) (node (lf 14430036103) (lf 1004396185324437524) (lf 14430036103) (lf 14430036103)) (node (lf 1639378441399517284) (lf 76973062422540) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3162443) (lf 9003056051943247773766) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 9003056054142271029322) (lf 155653)) (node (lf 532513) (lf 112160655343644) (lf 532513) (lf 532513)) (node (lf 15637995657) (lf 882810540257738772) (lf 15637995657) (lf 15637995657)) (node (lf 7449927727) (lf 1098955282677858316) (lf 7449927727) (lf 7449927727))) (node (node (lf 1188972292462395396) (lf 3383707) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11142328850567594852366) (lf 113263388508200) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438002440724053245970) (lf 105015709204536) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 7231889380094826070054) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715085) (lf 819750800632234030) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669479) (lf 9150449853951027707962) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 134155384815724) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093889000144529899582) (lf 7305793452179133595690) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12550643867) (lf 702640712344371216) (lf 12550643867) (lf 12550643867)) (node (lf 16980123837) (lf 981902372551442516) (lf 16980123837) (lf 16980123837)) (node (lf 7852630117) (lf 8117477194329896861704) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 8560280143281303289912) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3539291) (lf 1099005860212736104) (lf 1204363)) (node (lf 25841275035655) (lf 918839887569354780) (lf 25841275035655) (lf 25841275035655)) (node (lf 129206509478091) (lf 860288695038050342) (lf 129206509478091) (lf 129206509478091)) (node (lf 17248952553) (lf 6936777493816350752788) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624254603) (lf 837759150552727568) (lf 13624254603) (lf 13624254603)) (node (lf 1974417) (lf 138546787287080) (lf 1974417) (lf 1974417)) (node (lf 64327672045651) (lf 945863686705791044) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554793) (lf 7748461264554416341030) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161240211) (lf 1135007172595253302) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 1080976073640771648) (lf 16711622839) (lf 16711622839)) (node (lf 8389369941) (lf 8117233999950018412552) (lf 8389369941) (lf 8389369941)) (node (lf 2105473) (lf 846774592386596914) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 1134986279256391696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564847) (lf 1004384089891045384) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 6124985642184786214924) (lf 16040927463) (lf 16040927463)) (node (lf 3457321) (lf 8117459208518689669180) (lf 3457321) (lf 3457321)))) (node (node (node (lf 565253) (lf 3211625) (lf 565253) (lf 565253)) (node (lf 31338833174537) (lf 963856087936303132) (lf 31338833174537) (lf 31338833174537)) (node (lf 121509793849485) (lf 1044957720237375526) (lf 121509793849485) (lf 121509793849485)) (node (lf 16309182643) (lf 8117414150532183326740) (lf 16309182643) (lf 16309182643))) (node (node (lf 112710479093899) (lf 864780749122306076) (lf 112710479093899) (lf 112710479093899)) (node (lf 102816619585683) (lf 1135019267961356334) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762089264516544363790356) (lf 1004423676470984774) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980599027) (lf 882796793678037030) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 981890282822516800) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 9298276011418640646208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 8560054936911655288840) (lf 1827023) (lf 1827023)) (node (lf 1157563659344281792) (lf 7748479288848530505784) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 8117414157133615939732) (lf 7600923328666862616592) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 581699) (lf 1004423672310235144) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 6789167508031340363788) (lf 16712016103) (lf 16712016103)) (node (lf 3326259) (lf 9003002003250161090620) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 100061195714600) (lf 15772016811) (lf 15772016811)) (node (lf 1071978770998050958) (lf 1098983323848310826) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980549861) (lf 8117513229723985657876) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956875) (lf 107215269134376) (lf 9731956875) (lf 9731956875)) (node (lf 134153036513428) (lf 9298023804341949300790) (lf 134153036513428) (lf 134153036513428)) (node (lf 999917328870719638) (lf 1098993770618060882) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68726792364093) (lf 6936777505910978658346) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10805747849) (lf 131948912214083) (lf 10805747849) (lf 10805747849)) (node (lf 68723839311901) (lf 1135026966556016730) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876131) (lf 7305757404690416893960) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 8560181064089500958776) (lf 3293449) (lf 3293449))) (node (node (lf 1269911) (lf 9298086833846011674640) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 1004418175020449804) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 828739304498331660) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 107759388000324) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548871) (lf 3162451) (lf 9003002015344788996178) (lf 548871)) (node (lf 1319057) (lf 1134992876326158364) (lf 1319057) (lf 1319057)) (node (lf 127556637982856) (lf 945860935041040404) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175194319) (lf 7231871355800711905300) (lf 16175194319) (lf 16175194319))) (node (node (lf 1122439) (lf 89619861889040) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 136353133035560) (lf 16040452267) (lf 16040452267)) (node (lf 133605092909203) (lf 105015709368376) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528440295513) (lf 765703203366191142) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5570207763) (lf 95668451049518) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 1117004870257147962) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 6936606350433440595976) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 882798992701292586) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 9297861653864642740240) (lf 12550627467) (lf 12550627467)) (node (lf 1548445) (lf 1117012562409111636) (lf 1548445) (lf 1548445)) (node (lf 958565) (lf 8560235080896750436360) (lf 958565) (lf 958565)) (node (lf 3359007) (lf 9003056044246666379320) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 56628003266567) (lf 9150449837458353291292) (lf 56628003266567) (lf 56628003266567)) (node (lf 129206375243915) (lf 1004410480183771174) (lf 129206375243915) (lf 129206375243915)) (node (lf 7852679219) (lf 7231952420594004721684) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 927831143100301328) (lf 13624369291) (lf 13624369291)) (node (lf 63225878470707) (lf 1117012562409111592) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158293) (lf 122608700555332) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956185273) (lf 828753598149492774) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1243008891726479364) (lf 102265520816186) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1581241) (lf 7896134310629814681664) (lf 1581241) (lf 1581241)) (node (lf 139103053766861) (lf 6789149491433807593480) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067521) (lf 882803390747803698) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663780156267462668) (lf 7084369458605781860368) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806208975238779568160) (lf 860288693024784392) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 666609716570521612) (lf 16040911047) (lf 16040911047)) (node (lf 3260715) (lf 8117477222917199183932) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3178861) (lf 10000375941) (lf 10000375941)) (node (lf 7046897705) (lf 1134992876326518812) (lf 7046897705) (lf 7046897705)) (node (lf 112713499443340) (lf 1099000915765919782) (lf 112713499443340) (lf 112713499443340)) (node (lf 66528306159701) (lf 7305793440084505690132) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13758505101) (lf 963859940924637212) (lf 13758505101) (lf 13758505101)) (node (lf 12416606357) (lf 1080959575597416494) (lf 12416606357) (lf 12416606357)) (node (lf 48934106587207) (lf 1004418179181199434) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315739) (lf 8560235097389424853030) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237139) (lf 1135012670153392192) (lf 1237139) (lf 1237139)) (node (lf 138001260109995) (lf 1080977173957705806) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 8560090965708674318344) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 846777892263657528) (lf 3227907) (lf 3227907))) (node (node (lf 270363) (lf 8855301925681393827856) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 1098983321566609416) (lf 1630403) (lf 1630403)) (node (lf 16712081641) (lf 6789203536828359393292) (lf 16712081641) (lf 16712081641)) (node (lf 3277113) (lf 9002902928456405270596) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 112162668757032) (lf 102816082649227) (lf 102816082649227)) (node (lf 647185) (lf 1004410480989077554) (lf 647185) (lf 647185)) (node (lf 8121147447) (lf 990873288056700948) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 13086916648) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796951) (lf 1117004869988712502) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973401685) (lf 127556167467096) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245757) (lf 7231952432688632627242) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 828750302433935496) (lf 138549404860500) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953559227) (lf 963883575726997582) (lf 12953559227) (lf 12953559227)) (node (lf 1892515) (lf 8117414143935113560072) (lf 1892515) (lf 1892515)) (node (lf 3260685) (lf 8560199078488010473528) (lf 3260685) (lf 3260685))) (node (node (lf 1237135) (lf 1116971880478834704) (lf 1237135) (lf 1237135)) (node (lf 12027736550504854511682) (lf 1044957718492545036) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772246187) (lf 8560136003903971360780) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 9003056050843736145988) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 120953527566424) (lf 1106053)) (node (lf 1466531) (lf 7084369465202851627036) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 1004423673115541524) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 8560036929110215540756) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812045835) (lf 100066497421366) (lf 1812045835) (lf 1812045835)) (node (lf 131403384971431) (lf 981897974504865832) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089988771729391762) (lf 882810542942093372) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926621024345) (lf 7453286337776762372134) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 5570453523) (lf 1135002774548742190) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558569) (lf 9298086856935755857978) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 8559919828922833928200) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 1044928579286925354) (lf 2056415) (lf 2056415))) (node (node (lf 1286173) (lf 864770297587630096) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1135043453861691476) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 74774039166984) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 7748515319844572790844) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 981896879422521372) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314768011) (lf 1004413778718703654) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577896691) (lf 8117396136133673811988) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887580933094851559428) (lf 1116982327450206224) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1378164162030886930) (lf 9150422825756193669166) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 64327403610181) (lf 1044957722250641476) (lf 64327403610181) (lf 64327403610181)) (node (lf 1121531563521933496) (lf 846767995316830246) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10182981046450943836164) (lf 1116994973108994106) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 9298086860234290741312) (lf 1531963) (lf 1531963)) (node (lf 138553297944780) (lf 8117315064743311228936) (lf 138553297944780) (lf 138553297944780)) (node (lf 8657969217) (lf 9002956961756329164850) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572230797) (lf 9150404794865009737744) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705568800) (lf 891817738707189768) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076870068535266164902) (lf 6272640659568023879692) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408175) (lf 8117513251714218213436) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (node (lf 32438747488267) (lf 9298239962830412316700) (lf 32438747488267) (lf 32438747488267)) (node (lf 1695823) (lf 1004410480452206634) (lf 1695823) (lf 1695823)) (node (lf 13724918087124272316500) (lf 8117450179329202356244) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13758603405) (lf 1134996726765027356) (lf 13758603405) (lf 13758603405)) (node (lf 16443138197) (lf 918836590779252790) (lf 16443138197) (lf 16443138197)) (node (lf 65426781003847) (lf 1044957722653294666) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846119099) (lf 91266713583654) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 131955086458947) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 119860458373204) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 7453313342881852227592) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 882806687940509752) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 112159850397712) (lf 221199) (lf 221199)) (node (lf 1459221260487139394) (lf 860278797688422412) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8255283307) (lf 6936804511016068513804) (lf 8255283307) (lf 8255283307)) (node (lf 3350935) (lf 9002920942854914785348) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 12684976269) (lf 1135009369000722472) (lf 12684976269) (lf 12684976269)) (node (lf 1728595) (lf 1044957721042681906) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 8560280123490093989908) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 119859854393384) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 9150512902146787754038) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 134153237332056) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975708) (lf 8560118005998136262698) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 101165808402568) (lf 1117024659922944112) (lf 101165808402568) (lf 101165808402568)) (node (lf 1548475) (lf 1135020364117213262) (lf 1548475) (lf 1548475)) (node (lf 1990851) (lf 7748515291257270468616) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 8117513249515194957880) (lf 3408145) (lf 3408145))) (node (node (lf 1826959) (lf 8855419019271705673744) (lf 1826959) (lf 1826959)) (node (lf 15503843527) (lf 1099000914021089292) (lf 15503843527) (lf 15503843527)) (node (lf 13429788193594314408036) (lf 8560172032700990390284) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227975) (lf 1098987168514900038) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 134148204101720) (lf 1138823)) (node (lf 160535408869380) (lf 7600896313666168111132) (lf 160535408869380) (lf 160535408869380)) (node (lf 12175328519692063694914) (lf 1099000914557960212) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974385) (lf 6936741465019331723284) (lf 1974385) (lf 1974385))) (node (node (lf 5033517067) (lf 734172510832263184) (lf 5033517067) (lf 5033517067)) (node (lf 1433745) (lf 117653516222504) (lf 1433745) (lf 1433745)) (node (lf 48933972369477) (lf 105015977803836) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950812216) (lf 6936804525309719674918) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161191059) (lf 927841589735833654) (lf 14161191059) (lf 14161191059)) (node (lf 1405158271937331240) (lf 9298276008120105762874) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 6241869853) (lf 6936642379230459625480) (lf 6241869853) (lf 6241869853)) (node (lf 2023615) (lf 828760193877082162) (lf 2023615) (lf 2023615))) (node (node (lf 33537050976269) (lf 963849490866176016) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 9298276037806919712880) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 9003001974662858768392) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 882808888305942588) (lf 3162407) (lf 3162407)))) (node (node (node (lf 106501) (lf 3260771) (lf 106501) (lf 106501)) (node (lf 8486322024707295297670) (lf 927827290783072284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058123378647646346) (lf 122606687289382) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577880275) (lf 7231970434992514236436) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206980094170578948) (lf 107212853018652) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16308953267) (lf 9150449847353957941294) (lf 16308953267) (lf 16308953267)) (node (lf 51132995510293) (lf 1099000917779185732) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615707) (lf 9002857875967457067046) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312403) (lf 927847087293972544) (lf 10537312403) (lf 10537312403)) (node (lf 67624059232299) (lf 8855401031261475225664) (lf 67624059232299) (lf 67624059232299)) (node (lf 1135028616763637916) (lf 6789167505832317108232) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249050817) (lf 1044932977333436466) (lf 17249050817) (lf 17249050817))) (node (node (lf 121508719730837) (lf 8855274904083629555728) (lf 121508719730837) (lf 121508719730837)) (node (lf 17248559289) (lf 945860934235734024) (lf 17248559289) (lf 17248559289)) (node (lf 13282160193960349040680) (lf 747674509863337996) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162419) (lf 103361341489212) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 1342130966160039946) (lf 837769590141796392) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 12322920480632667160590) (lf 122606955724842) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16712114419) (lf 891794095985967124) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301739535) (lf 102265520603176) (lf 5301739535) (lf 5301739535)) (node (lf 16443220117) (lf 918839889314185270) (lf 16443220117) (lf 16443220117)) (node (lf 12618104419557713690646) (lf 122609640079442) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 70926889558077) (lf 9003001991155533185062) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14429905047) (lf 1135020366734786638) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 1080981572004216918) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 8560117987306438590472) (lf 1892581) (lf 1892581)) (node (lf 3408135) (lf 9002893914660080746552) (lf 3408135) (lf 3408135))) (node (node (lf 1319063) (lf 1135019265948090384) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 1004410478438940684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960491) (lf 7748461250260765179916) (lf 7449960491) (lf 7449960491)) (node (lf 3473729) (lf 945863681135755332) (lf 3473729) (lf 3473729)))) (node (node (node (lf 22541129293829) (lf 3391869) (lf 22541129293829) (lf 22541129293829)) (node (lf 25841409253391) (lf 963875879145439272) (lf 25841409253391) (lf 25841409253391)) (node (lf 63227623530515) (lf 882810542673657912) (lf 63227623530515) (lf 63227623530515)) (node (lf 16577880279) (lf 1098959680724369428) (lf 16577880279) (lf 16577880279))) (node (node (lf 2214731789) (lf 136352529055784) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407855638) (lf 918839889582620730) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388745191374874) (lf 1099000919389798492) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1153060609204125884) (lf 8117414162626811232298) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6107144219) (lf 6862891436130552741904) (lf 6107144219) (lf 6107144219)) (node (lf 16980091067) (lf 8855419053356566134862) (lf 16980091067) (lf 16980091067)) (node (lf 7315726437) (lf 882780301003620360) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 990893079266000952) (lf 3277077) (lf 3277077))) (node (node (lf 4362346525) (lf 9298239956233342550032) (lf 4362346525) (lf 4362346525)) (node (lf 15503777927) (lf 1004400583371014164) (lf 15503777927) (lf 15503777927)) (node (lf 1639378441600868452) (lf 1098955282677694476) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3195211) (lf 1098987168515063878) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 548869) (lf 3490127) (lf 1098989367538319434) (lf 548869)) (node (lf 1319069) (lf 85767544438812) (lf 1319069) (lf 1319069)) (node (lf 15637979273) (lf 1004410478975811604) (lf 15637979273) (lf 15637979273)) (node (lf 7449731119) (lf 6272640663966070390804) (lf 7449731119) (lf 7449731119))) (node (node (lf 1188972292932182022) (lf 3473791) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 11142328850567594819598) (lf 13690896424) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020455122562727954) (lf 122607895248952) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 7748398214159633039398) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 720655664502898824) (lf 837765199141748782) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 927853685907243066) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 5460866824533992112136) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105595) (lf 7453367404769078444074) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 8043483056850111528976) (lf 14698127515) (lf 14698127515)) (node (lf 12953559197) (lf 1080981565829988436) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 8560199052099731406856) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 990893080339775544) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 56628003282983) (lf 7600923335263932383260) (lf 56628003282983) (lf 56628003282983)) (node (lf 113813212455051) (lf 1004403883113906214) (lf 113813212455051) (lf 113813212455051)) (node (lf 140753663541480) (lf 7231925398996240449556) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11476787339) (lf 864780748316999696) (lf 11476787339) (lf 11476787339)) (node (lf 131954281660560) (lf 1080981565829988392) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995624981) (lf 1004418178778546244) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775456441) (lf 828753596807315494) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161436819) (lf 864793393975787578) (lf 14161436819) (lf 14161436819)) (node (lf 12953526455) (lf 1117004870659801152) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 8559955857719852957704) (lf 6241820701) (lf 6241820701)) (node (lf 8658067577) (lf 846774593728774194) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127537679366701088780) (lf 918829991159250960) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581121) (lf 860278797419986952) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 6789068428839538032652) (lf 16577798375) (lf 16577798375)) (node (lf 3506473) (lf 8560181066288524214332) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9463472261) (lf 3228009) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 981870486714220572) (lf 57728185999399) (lf 57728185999399)) (node (lf 121509793800333) (lf 105014501408806) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056519836713138) (lf 8560136008302017871892) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13758472331) (lf 112161126055964) (lf 13758472331) (lf 13758472331)) (node (lf 133603213598867) (lf 927837186387722286) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400632852) (lf 1044957722384859206) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980599019) (lf 9002893904764476096550) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838659591) (lf 1080969474624847936) (lf 5838659591) (lf 5838659591)) (node (lf 94905178124558541550600218) (lf 113263388557390) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761945) (lf 6936777487219280986120) (lf 761945) (lf 761945)) (node (lf 3162371) (lf 846777890921480248) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939724) (lf 864770298930003984) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 614467) (lf 1044957718224109576) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 6936741460621285212172) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359031) (lf 1044938474891575356) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 10134560903) (lf 10134560903)) (node (lf 12550758539) (lf 1080963973643681832) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770998018190) (lf 1099000916034355242) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135043461982863588) (lf 8560235087493820203028) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956871) (lf 13691543592) (lf 9731956871) (lf 9731956871)) (node (lf 134153036562580) (lf 927853685638807606) (lf 134153036562580) (lf 134153036562580)) (node (lf 1108007568553951382) (lf 1099000918718709842) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658288700) (lf 8560090984400371990570) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416458901) (lf 131954482479188) (lf 12416458901) (lf 12416458901)) (node (lf 1423172670715281436) (lf 1117024662674407536) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1925351) (lf 7453331357280361742344) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 891813888537444408) (lf 3326217) (lf 3326217))) (node (node (lf 1269903) (lf 963849490866536464) (lf 1269903) (lf 1269903)) (node (lf 56630687948871) (lf 105012756414476) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943787) (lf 9002839847275296391180) (lf 16040943787) (lf 16040943787)) (node (lf 3195205) (lf 1098986069003272260) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3277139) (lf 9003056058540317540434) (lf 155659)) (node (lf 1581217) (lf 6862972507520915324956) (lf 1581217) (lf 1581217)) (node (lf 127556637982856) (lf 1004418175557320724) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175194287) (lf 7748380189865518874644) (lf 16175194287) (lf 16175194287))) (node (node (lf 1122437) (lf 89620667195420) (lf 1122437) (lf 1122437)) (node (lf 11745419407) (lf 138552156323880) (lf 11745419407) (lf 11745419407)) (node (lf 133605361344659) (lf 122607895412792) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306077785) (lf 9002776811174164250662) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3422740499) (lf 981880387217866798) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651826838) (lf 1135019268766662714) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 7231754255613330292744) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 8560199070791429079082) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 783705503087001616) (lf 14698111115) (lf 14698111115)) (node (lf 2072765) (lf 1135026961187029076) (lf 2072765) (lf 2072765)) (node (lf 827461) (lf 9002956938666584981512) (lf 827461) (lf 827461)) (node (lf 3490079) (lf 1098979471933669432) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794660253702) (lf 927853683893977116) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 129207314800843) (lf 891817740720455718) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896947) (lf 7305739396888977145876) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624500363) (lf 107212048072720) (lf 13624500363) (lf 13624500363)) (node (lf 1378133375436873746) (lf 1117024657037197352) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 51133264076869) (lf 990899682979577924) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058410315284712) (lf 9002839861568947552294) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182981046450943836164) (lf 963872585778118714) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 8043708263219759530048) (lf 16711688377) (lf 16711688377)) (node (lf 121510733389981) (lf 6936723444023752441864) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056889) (lf 9002893911361545863218) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736230924) (lf 918834389205827600) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705601592) (lf 860290892048072712) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 8117234002149041668108) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 8560199080687033729084) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3195245) (lf 13221601413) (lf 13221601413)) (node (lf 7046766601) (lf 9150548916650155622428) (lf 7046766601) (lf 7046766601)) (node (lf 120960038027404) (lf 860288695306485802) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727597867109) (lf 7453367392674450538516) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537246853) (lf 981874339434151964) (lf 10537246853) (lf 10537246853)) (node (lf 16443187379) (lf 1116988373153251374) (lf 16443187379) (lf 16443187379)) (node (lf 48934106587159) (lf 111063492919370) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846315707) (lf 9002956955159259398182) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237127) (lf 113263388508227) (lf 1237127) (lf 1237127)) (node (lf 138001260109979) (lf 1117005970976735310) (lf 138001260109979) (lf 138001260109979)) (node (lf 876645) (lf 9002812823478508863496) (lf 876645) (lf 876645)) (node (lf 3252619) (lf 9002857885863061717048) (lf 3252619) (lf 3252619))) (node (node (lf 270359) (lf 9150449830861283524624) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 1099000913752653832) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465828) (lf 8117369110137863028748) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359035) (lf 909834882774548548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 102260219002920) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583948817) (lf 1004411580500721714) (lf 7583948817) (lf 7583948817)) (node (lf 7986896951) (lf 1044916484390453268) (lf 7986896951) (lf 7986896951))) (node (node (lf 11745222791) (lf 117658683621416) (lf 11745222791) (lf 11745222791)) (node (lf 31339772698647) (lf 1135019268498227254) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 127558314950744) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224719069) (lf 7453313361573549899818) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 87970997764232) (lf 1080981571400237142) (lf 87970997764232) (lf 87970997764232)) (node (lf 12953559227) (lf 981897974504915022) (lf 12953559227) (lf 12953559227)) (node (lf 1990891) (lf 8560136001704948105224) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 909828287046959160) (lf 3293453) (lf 3293453))) (node (node (lf 1564823) (lf 1134986279256752144) (lf 1564823) (lf 1564823)) (node (lf 12027736546106338197510) (lf 105012756578316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1126030764498567338) (lf 846753703007846412) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3342661) (lf 1098986069003436100) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 1098999263142838360) (lf 1138821)) (node (lf 19596115972) (lf 918834390011133980) (lf 19596115972) (lf 19596115972)) (node (lf 58829979639883) (lf 1044957719029415956) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 747678909252026388) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885787659) (lf 105564055560256) (lf 2885787659) (lf 2885787659)) (node (lf 131403384938639) (lf 1080977167783411752) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089990970752647314) (lf 1004411581171810364) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66527500640313) (lf 8117369124431514189862) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10134659219) (lf 837769597188259894) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 1080966172667183162) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 630578721870413832) (lf 1810525) (lf 1810525)) (node (lf 2056383) (lf 9003056036550084984874) (lf 2056383) (lf 2056383))) (node (node (lf 18143888187405) (lf 112159850037264) (lf 18143888187405) (lf 18143888187405)) (node (lf 532543) (lf 8855419057754612645974) (lf 532543) (lf 532543)) (node (lf 134155989721284) (lf 1098953083654438920) (lf 134155989721284) (lf 134155989721284)) (node (lf 3260709) (lf 882808886963765308) (lf 3260709) (lf 3260709)))) (node (node (node (lf 73733) (lf 3162467) (lf 73733) (lf 73733)) (node (lf 1035927981531652258) (lf 1080976071224852508) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058124478226456770) (lf 945860936248999974) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846332147) (lf 8560117993903508357140) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887580933094851559428) (lf 1134996725959720976) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289920815357227327506) (lf 9297996778346138517550) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 48933972254741) (lf 107764958199876) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315186360) (lf 8117414160427787976742) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1243039678521843716) (lf 1135009371618508858) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 33539064487979) (lf 1080969471202066496) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510666272924) (lf 8560036922513145774088) (lf 121510666272924) (lf 121510666272924)) (node (lf 1056833) (lf 990889780731117618) (lf 1056833) (lf 1056833))) (node (node (lf 121506840682645) (lf 7084387473004291375120) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953559225) (lf 1004411577682149384) (lf 12953559225) (lf 12953559225)) (node (lf 1908841) (lf 6567788564747913576460) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 9002956967253887303740) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006706695) (lf 3342701) (lf 1006706695) (lf 1006706695)) (node (lf 58827831894059) (lf 9298275991627431346204) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 1004411579963850794) (lf 5302214727) (lf 5302214727)) (node (lf 13724936101522781798484) (lf 8560172037099036901396) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7526974222789667537028) (lf 95668450738216) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12685090965) (lf 8855274924974350483510) (lf 12685090965) (lf 12685090965)) (node (lf 47834326425623) (lf 122609103372362) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298289549712696230074) (lf 1098969576328855590) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 138552156643452) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 131955086458964) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942187) (lf 7748461248061741924360) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 8117450199120411656248) (lf 3318163) (lf 3318163))) (node (node (lf 188431) (lf 963882480107700240) (lf 188431) (lf 188431)) (node (lf 1459212463387459588) (lf 1004393985764278284) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315742795) (lf 7231952416195958210572) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 945863679793578052) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1548429) (lf 112163071459368) (lf 1548429) (lf 1548429)) (node (lf 50033618231379) (lf 122607492759602) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 9003001981259928535060) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 131952334995496) (lf 1187857) (lf 1187857)) (node (lf 65424633258007) (lf 1080963973643927606) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398278219) (lf 134155384815704) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975676) (lf 828755797172748330) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 101165808386184) (lf 1135039058432458864) (lf 101165808386184) (lf 101165808386184)) (node (lf 12685107357) (lf 8043744299713359953998) (lf 12685107357) (lf 12685107357)) (node (lf 1990819) (lf 882780299661443080) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 8560235107285029503032) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627507527822) (lf 9150566924451595370512) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893165191) (lf 860278798225293332) (lf 13893165191) (lf 13893165191)) (node (lf 1639371844329750628) (lf 990868890010189836) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3293511) (lf 9003002008747719229510) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1044956067077619804) (lf 1204359)) (node (lf 19596607492) (lf 837755298235498524) (lf 19596607492) (lf 19596607492)) (node (lf 12175328513094792527882) (lf 860280998456541222) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584194665) (lf 7231889370199221420052) (lf 7584194665) (lf 7584194665))) (node (node (lf 9597722763) (lf 878287698908119056) (lf 9597722763) (lf 9597722763)) (node (lf 1974447) (lf 119852807913512) (lf 1974447) (lf 1974447)) (node (lf 64327403610195) (lf 1004411581708681284) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643491687329514818043960) (lf 7231952430489609371686) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013723795) (lf 981884785264377910) (lf 12013723795) (lf 12013723795)) (node (lf 11511308769138242404392) (lf 927853686309896256) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 68725718605909) (lf 7231790284410349322248) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 8117396152626348228658) (lf 1958111) (lf 1958111))) (node (node (lf 51129237020685) (lf 981863889644093456) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 122610311200831) (lf 1581247) (lf 1581247)) (node (lf 7449927719) (lf 1044909887589253128) (lf 7449927719) (lf 7449927719)) (node (lf 3309863) (lf 9002893916859104002108) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 3825541159) (lf 8855364982673246896156) (lf 3825541159) (lf 3825541159)) (node (lf 8634058124478159274122) (lf 990896932522786854) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 7305757411287486660628) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206980094371930116) (lf 783715955829489692) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12550824083) (lf 927853685101936686) (lf 12550824083) (lf 12550824083)) (node (lf 64327672045589) (lf 1004413780866187334) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615675) (lf 7748515307749944885286) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312389) (lf 927848738507571264) (lf 10537312389) (lf 10537312389)) (node (lf 32439015923739) (lf 8855419045659984740416) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553297830044) (lf 6936741458422261956616) (lf 138553297830044) (lf 138553297830044)) (node (lf 17249018097) (lf 9003056040948131495986) (lf 17249018097) (lf 17249018097))) (node (node (lf 121508719730829) (lf 9150422809263519252496) (lf 121508719730829) (lf 121508719730829)) (node (lf 9445602264933595545760) (lf 1004418174752014344) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282196222757368004648) (lf 8560036924712169029644) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227955) (lf 1098981670956761148) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2617434119) (lf 3178869) (lf 2617434119) (lf 2617434119)) (node (lf 1342130966965346314) (lf 864791188308672552) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 113813078204559) (lf 1004423674591936554) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549875) (lf 9002902902068126203924) (lf 16980549875) (lf 16980549875))) (node (node (lf 3154239499) (lf 107214866432040) (lf 3154239499) (lf 3154239499)) (node (lf 103366442500244) (lf 7600923349557583544374) (lf 103366442500244) (lf 103366442500244)) (node (lf 135804116164807) (lf 1004423677276291154) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 1044926380263669798) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10134659209) (lf 117660831105108) (lf 10134659209) (lf 10134659209)) (node (lf 35738222026781) (lf 1117010369023246422) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 828737105475076104) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 7453376419664914595896) (lf 3178761) (lf 3178761))) (node (node (lf 1319055) (lf 927820693713305616) (lf 1319055) (lf 1319055)) (node (lf 15369609413) (lf 1004411577950584844) (lf 15369609413) (lf 15369609413)) (node (lf 8255266891) (lf 828739303156154380) (lf 8255266891) (lf 8255266891)) (node (lf 3506497) (lf 9002956971651933814852) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 61026049810471) (lf 1080969471201902632) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026216531) (lf 1004410481391730744) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 6567806593440074252326) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035172900632860393480) (lf 138549404860456) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 7600923351756606799930) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696388745191309338) (lf 127558314983528) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1056887) (lf 8560136020396645777450) (lf 1056887) (lf 1056887))) (node (node (lf 6107389979) (lf 7084252365015470014480) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021021) (lf 9150566958536455831630) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 9002893888271801679880) (lf 7852597349) (lf 7852597349)) (node (lf 3293461) (lf 1044936275599753272) (lf 3293461) (lf 3293461))) (node (node (lf 270365) (lf 819740897712603164) (lf 270365) (lf 270365)) (node (lf 8486466157489704943750) (lf 860288693830090772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211047) (lf 8560280119092047478796) (lf 7584211047) (lf 7584211047)) (node (lf 3244363) (lf 990902974870650954) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p33838 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9c0ba50978d8605fc1a2509387421b4c847c6090e45072e2a083a10daa1c8a0e4c1c903b6072a428c55b211e17ea10ec58304391fee2d1806107e11d8612087578436020c3a7c7930e9721e43b047498af61d2c7bf85931eaa011410f874b1efe16447c187990eae1fb43a78f470f221d243fd85931eaa3e0484b8ddf078601142bd85630ac20f7485a84a921263dcc7b484970bae13d4210809d04ea3bc23a7c7990eae1fb43ca874f10a21d2c7bf85931eaa0f0c02285911f063e042bd86e107ba17ec84985d71ed11d4e02e80848e971d4c6ac80370e95211630f85f48d731e4410e46b58d721c2435a474b8ea635642bd8f81049e086c30f857b0f261e543a5874f108a21442de85530bed42668548794a127130425d84a91c663df47b9811d21254236127821aa0ff1e543a7876b0f51203e36f85fa8f5300cc3cec0fb01711d4e83f8f830aca15843a980250126203c2aa85570c5a3c748518f551f0242fc7b480af014a3bc46ef803d21321e443a4879d0f52097c84683351d4e0b2412182e9218e08c285fc7531f0241fc7c1880f0c563dcc2ac8557012600942bd85630ac2125c27a861f084241442fb50a387a6428a85cc7e9214f187c3a788510bed428e83f85b70b2d203e4078f80a127158c2b084a92125203e83f85b70af6165c40783c70bae100c7b0861f0b3617dc84ec55b211f213443b8836901f1d4c2bd8f69014a377c4078ea7211a1ea43a48791218142363a98f69015e3bc42ec8093003a15942ae825d04f608e2407c753014a377c01e80af1de217642db907f0b2e15ec2ce824304361e443a488370ab60f148624753a0fe3e0c2bd85650ac6157c85190b91eaa012c7c0802f213a38cc02090bf211a3a9c2ce90a70f221e5c3a48753106e218c8618f7d101e0f1c2eb855aa11b41fc7c190a30aca158c85c8f55009600bc85f909d1c6601047c0857b0abe1574846908f04723bc413d85d9043e1e443cb87490ea61ea4431825d218602747be880f9ed2110440750bf8c5618b47b981271e39423684e8e33008241fc7c1857b043a1e5c3a988630f2a1d3c42890b91eaa3e0484690c3217e3df2861c6df097e195a846d09d1c66010483f8f830af608743c88749106e1e5c3a990b91eaa3e048468ef10bb2430c7b483c70ab6166c86250c38af6158c2af880f901e10f2846d0a30aca1574846509da14615942b1907f1f0642e47aa804b005e04242bd855f02363c74316909d04321e443a487bd056a0cd48618ef104de43241448ea6a193157c83f8f83214615942b190b91eaa012c017811b1e3a0424316857b213a08643c887490f7a0ad419a90c31de209bc13d879d0b3a08bc863c061218b100c7b050c3a0fe3e0c85185650ac642e47aa804b005e046c78e862d021215ec7c0909d04321e443a487bd05660ba408e8f73106e0f242ae85d90ab6167411d8ea6a13b428c2b2855d190a321c1218ea704720a3c84e50c1807a087a85fc4411ed242f630f90bb8bae17da85cc045078641fc7c190b9009238cc84487ed0eae1e6484150b9808a428c83f8f830af615942b1802f216a1fb43ab8799216f011410f50b5878642241ee8e33095204747b950b38bb217da858c6e10bf142be1038170a14701a4753857b04863e048518218a15b0f642fd90ab8fd242a64348850a14f15ec121821aa14701a475382430af6428a852c6e10cad428e3c9874b108a01ac7b090a18b36427e30f85bca0ff41fc2ca8f55008a426284ec5650ac601240178165022d423e2b2855d0486423a83fc7990eae1fb42ca8f55008a0f0c2bd83d8901f203c25f84ad1efa14047b9480f901e218c83f86570dbe3df284dc75310c6195a84cc57b043d425e01e8f830af6087c1e1857b0ac615843c887990e921d5c3fd87ed07ba422425d84a91c663df47b9811d092e13d42808f690132175c21050958d0a057418650939ee6140424b50918ff621dc3f2508f9d4e42361448238a11705940af81f6a113162c02184c107b9421e22383e2a10b12b40868134a107163410f50818d0a0574273507f89ea14047b983c90c560434243507d8f2e1df642c877ca0f71fec43b8768a0f31a943548722a0ef067c05f5071879e41c22fec5ab060601c411d45f98bfa153c2fc507582ce05840fb50738bae17ea838c5ed015e10ea837c6d306a91bf62a985bc822f046408b81f688cb186423246fb8df61c1c37e5057800e000c82b47a18a8a11923adc75b0f411fde41387f6a0db21dc3fd506b87960f8a3f8c7490fe1413e1e5904ea0d321dc3d450678fe61ff2832c00320c7176412e506182a607da82fc5d90bae3c1a82ec0070002416e2cd83eea0b31d2c42247c18ea61f023f9c74b0fe5415e2eb841ea0ab107c3d7c8030f5d414e2fd90518ff621dc426504f8b2a0f8a401c75710051efe43b879c8f571efc43487aa905f20bc3bbc85d0eed41360ab815b005d412e0ac8155005d41260a7814d005d411e36481870a21411603a823aa08715042118464a0831f3c442887a87670e5c1d9503f814e0a2c137503d93da13c44f3503b83ba07940e35039840e05440ba50378306061c21e50358e1e1c340d981b703ed40ce0ef81e7038d40c625d84a31ef540be387870704ce0d62816c06d00e207da813c04f204d40ae24e84af1cc940a601b8041007a341a813c44307c5) (ReplayFast.packedGroup 6 0x216443147d390b21f4a3e6c8590f991ffe43487fe8ed721a43b5480990f220223c6c8770f191d1e43b8746901b21dc4064705910e1c1241ec88b0e0920ee44487049073220c382455b907a156a41bc83b0ab51e3e41c855a8f1b20dc2ad47839082156a3aec83f0ab507663c781d88eb31e340ec414b8f06052a031c75d00c5004e3ac80128eab1d5400947518ea2004a3a6c74d00251d1e3a38012a357161410f51a980a241aa1a2c39906890d1e1cc834688430f1c210441d878e1072243c3c9090d40ae25b902aa31f08148c75179874245e289ec39f2279452e108914aa10f0f2c84351258a8644928acc21322b1450e1d09142a29f0f448a74385865a0e12874c5b321d142d639b90b4a23f178c88f50e5879e4392873c3cf21cd43ce32290f2a1970f3c8655089878642228d3c5892181425e1cc909688770f3c21d47fb878a1fea837c3a120dd411e298904685330e9414c44698a8a11a2813c3cf204d14362a0850c887f0f3c21f4439879e10e221bc3cf086d118e2a2846288c3151423044678a8a119a185c3a306150c3e1d1830e86230e8c188449187a212421adc3a106b50d561d0835486a70e841a9423b842208ea11bc211046d08f6108823ca07f084c81f449987a21262249c3d1092508d6108823489d7150c27544e98a8613a2273c54309cd0c261d18308861b0e8c18642c9842a0b22137c21304dd0ffe1e683fe887b0f3c21e449787a2125a271c54309c513962a184e4877f0e7c1df51a58c1a410a28ac5410a2914462a085108a1f150428745138a82144a81bc3cf206d03be1e680eea3230cac8c8514987a24522840c543210142561d190948bfb08442fe51a380a2413a8d0d045047616ac20742398b6608e28cfd1871c323b5c25b8ec6a33b010c1ed519b821a36728cbc207232d1f2643787c8a33309841a95197830a07028cac1690825464e32a83db0fda21928c2c10b1b393b3e8c28ece852f1c8c14b81f681df01d42d983fe81d703bc075802e87b70f0c1ed40238ad6008c86a5191874619ec0a8830ca31f1cdc2a5502f831a40ba8c6d1770c4d46268c4849f097212d4728518b86be460a8c4d189095a12a472951899cc613047eb449587a212528c3d1871d8213047085187897212d47065185a30a383c2608ebea30b12b42548e0ca307149c8ae518182a6458a8bec1fd06be3f6e0bd81a8903713042568fda839f1cbc8be8477103e2084442887f1052206c88981cf09b545fe39784f30a4e45b40ff883503521e2e3f1878aa2bb08148ae517d82fe1b0c8bdc47709f945e63658354a2ef182c3048578a2eb0e8c0a88308a2e707fc29386998e5e444c34c9171905a21b6437886ca2db07fc293854a9a2722f447288df06be4572683d16d1a2606840d18d069a2734940ce8d12a2df16ac2e7516d9a3a34340cf8d6ca2d7396c7f384a11fbd45a638487110de936761e18043026636741ed44958c8a12528b3c183018607028b2c73b0ded458e2a1868107f213a28b0c543208a452c34084e89d9f386476784ab1d8d457e60e8ce7095632f224ac1270929457639b854b218a0eca8adc17d08ee13ea8acc3cf0bda15e2843c04f210d0d5e1d08356a2af076c0f2816ca2ab125c248815709d11ec63ea87b087c711041f15153a28a454610381e50389453e08e8496a29b451c8a5426d859200bc136818d06b1452e034823aa29315042a18490a28f16c42d78722a28b081c0b6514187a2047424a4fb5a2823ed28a1c6cb06ad3ed67da84a11f71450625984a703423eca89fcb2714720d7c586508f8e76423a89ec73d077d44ee1e88494909321243b2c8270ec944e60a8830e9fab3f3422b8fd4a26f08442d58236870b0e7c1078385077d44d606d82868eb7168431782f50ab608c43ad884086b30e841ac513387421b2c1ac5131830a071a7e9c5d90bc63f4a897c6170c2615e21ebc3c307ad44b604b825ea25716041ed51298bb2025c885825f0ed341a43b451278e221c1c35b512582a6139a82ac3c70bc6415488f5123807e0f72890c1db03ca05ba88fc09d04bd0f762c383dc8fdb209c3f6511d83b607940ba511ba0fa04ca3bfc8270efd446631286230e4536763f787818faa1e026bccd8b1b3a12a46bc5117a22e12fc2538d8ea22f362c2568d9ca22b159c2b486d6a08b16cc822511389e6152a888c73d0df1443e39683b0a21b0f0c2c383d8a217025c3d451098b0a1b842fd5107a0ca087a882c5890bb2025c860825d220741a43c851018c5a12e4085813305661ef43bd50ffa1ae1ce439150fd879a15142a183fe8d4f1a9c3568722a1f712e409950f9813a09723dec8770f7943de10680e9020d43d612582411d3d05de2c685891fdd05ce0b981dd02ed43ce093849885fb0e6c17e50f180720f6404090ef8e961f9a85ac397216943b601c83d8a1d70f3403780f307fd08e61088075052208e2874c3012089439e0528438a1cb061c0c18438a1c711c423589d2a1c31f5c3d9c8850f65437e0f081f3020d4376415878790fe1e1a86dc20f21b3054c0ba50d78d8e1b142bc50d5842208e221dc0a5087541161089044a1a7164435585cea1a31b2429886f8a19f05f427f50cd8c02088c14344658a8a03cc23250cb814a10f2864c531218f0e4c37d50c58fbe20c64198830a17f0e6c18a90b5840a0ed2851c151041e)) (q (ReplayFast.packedGroup 6 0x4b4c2ca863917aa067461482d90de6309433386b7080e2e9c12592b0a5b34b34020911b25a12c661af836516314b46020821f0b1e160c61592d118854b5e34784b90ca9429e8538794a5ab187c2fb52d38b2a421a968c12b03de0784967c40702dd4ade31c8666984318b495b8c20a59b04340858c37258e3082965c4b918754b260208132a58f0e841d192c5824e191416452c384ee0b9a960c593257f013c83552b787420e8c314862b0592049c61b4c1f8bb24adc60f52bda15217d295dd2b3017120f6001800504be1eac15a47bb8f7620f295cc09701794ade1d083a50ba2175c13780af18654ad62ec912ca5671dac3ca52b181f60222957c403174d4ab602092ab826641f410d52a98c66045424252a78efe04ca952c1330efa1e5c10f52a38caa4a86433929f8f36087a94ec639229d4a6e1d183a5253301a411a439987321afc41c525783be079c92b5297808a4a568fa83d4a5271234275520d8c864832948c6bf0dd14a3e16181290c720b8a946c041042d4a2e930843ea51302a404f844ca50f00dc125858d250b0214941c74f043545ae0c886d50a21039e395916a81cb0394073802ea36746cc1da528182f61afc1a2527f86fa44ca93ec67302920bfa93dc529035549e62948aa48f971f2c41a5277a09600bc15d830ca4eb0afc1ab50dd83fe05f428e90dd0a9549ce33682fea4e349c47c58693204949c634786971f1d49be0d081a31b5949b615d91e4a4d719ac34e526983020702933c125024207da8ffca8f14da47fc5025265830a0ddc0e05263874206140fb522781e218349134b8196e611b44f64b7f88da2cca4fdcb7f08da27da4f1c9e313f611b45c049e388e211ac4f152618c3203cc23351c181da4702927c149249d497e3e887d8a4bb438414251b1840a46c28efc6c323bd496692c89daa4b706148a1525988e22d9a92bc0d5038149560ae84e8a4a7054c274516b8a9645ac3735251830a0712927c67305f94936215818f0a2549262119248a497062c0fb52498e0e1c2c923c51303ce1e828f0d1e1035549161108862a487054c87d524183ce144a91fd0590f1d48f682c87e68117072481981c7020e0124045921aa4771b4c1348358a41f0e84907523987e6118291bcfbf1c8613047cb52359ada090475b51c98d924722267c7d502fa1af40ec84cf09f948ce6b8923184823aea917d137245b4114208522b82a205c290ec267243948a640e882ca44f0fdc2335225904220aa911c3b3035648863c487dea43f47cc1ed521d858a00ba8fec17b23f9486e0c08183005d47f61b191fca43318e48a052178e121c4437c52158ee2215a898c0d52262071c37c81830d8e484e1378278a42319f4391520f8d9e0d5c906c63f0e45482e3038284a41316fc903d0590f2548163698358a4071e4410f520182f60d7c0d551d186ca47428f3c36323cd47fe0bd91fd8d7e0d1a830c54320c147ee39683b30dd247e642087d8a3bb04fc8ee51f7a0b2213a8fac21b23e71e6c3f751f184ca17ba8f7d04b061d47b636a8514a3d70324060802ea3d314fc28944dd8ce6052426e51e78d7e05ec1cc85290e5607fc414882b0f9e1e1c4208347068a06a40d586e90dce43b404b85d90c5a042c2fb884d20d21ef43c6825d056619c43028838a3cb054418651e3809a035a8f0c78b1101477e0bf84fea3bb04e401751db83be07b40b751d98b56475e03490d4a3ab183c31351d38b5643528e8c72d0765473e0f38106a39b05f429191cb8d7a13fa8e4c4230a2543de04890f6a38f16248e2d1a7238742642fd51c1884e02c28dfc42308c946f603c83e5081546ee1f9846723731c6427451b783fa46d639a83b2a3671de43ef51b18e6e0eca86ed0dd035546be13b8452a2f705f435e917aa35b181c14351a18b56452a8ccc6bd09f945ce0f68174a2d72104415516188a611348aac4230a714536032806703ed44e63aa875ca26b076441d512b8c1a119a889c58b2325443e3068626a1f70fcc27450f98d7a433a878c72b0a52152a876c6e70b0a1ba2136c21504d90a5e1d28296a1870f448aa50ad878642b285fc2112341073e33581ce8d3313cc34c508f874644e283bc2112299416e1e190f08ec300dc3b0505589e645ca445c21122c122268c4916a910f00d487d48858e5e444a441c03b20ed21fe2c290c290fb1634852480f8b0a203a43cc3a1233121de01c912a90df1b1c8474869813a41521f1c3cf07c5218e1ce913490bb0e5c88743dd87860f7242dc3c321d920ce2f190f8904f0f1482d48238082420a3f1c737217d0ed61cb83b4850b0e7414243ed878a0fb21f8c3c507e10bfe1cd82fe850f0e741434283873a0a0a20fc3c7083d0bee1cd82fa87630e5c1d843af872e0eba1d6c39707590f661e183d887ab0f0c1ea4485879212121f7c3c507dd1f863f187e08f971f8c3e547bb8fc61eea0ecc83303b1205e41988168f1320cc3c448079066201a3eac83310451de6419877880271f54009479b8faa1e6a3b8c7d50ee11d9e3ea87668f8b1f543e24755904e1d523b7c8270edd2046413881090b3217442d47b790ba1eda3d2c85d0f4920564378814903b21bc40e484190fe21f2410c87f1041204e43f88128fa321fc3e84839910a20e23acc8850eb1207e442881e9033221440c47cf910a1f3a3e3c8850f8d052e42c814a907f) (ReplayFast.packedGroup 6 0x42a499787d30216255419b85d901360abc12d822317fd026e0858955072a0cdc2ec825b04be0ad41b4836b055e17d413f827d013618bc318873503320bcc89a52ed801e0ad25ffc3a1073e2ffc09652b18b1e01141ec4bbd8b1e2ef2955c5d90bf54a563cc877f0259464e3f0887499cb0ad43e287829427284c1118a00995f1cc434e88750fc20ed2627c7310769307e3de82b297c709dc1704adb8abe15bc3334ad387420e8c1cf8ad315b60d945094bd985ba1be256ac3a107460e7c50bca1715ba0d7c56a4b0186c62c0203fc07f0b1e2e8e2c48cb680ff4b1c4aa8c1f195e011403f8ba317c62f4408684ab189e2fcc16792ab17b1313e6578c1f00fe2e8c5e88045258e4cc45f14ba39746313c632d0890fde1e6c4114c4f808a4b1c1d2839f19ca0f6c3f787e90f3642a462782cf054e09cc681861d21663192627c045189e086a672c4b70956336a646c019004a035a627c04512aa0e941cf823f054e3234139861d189e1764641c3db215617da606c1091b392ffe1b28a6a97474b1c6068ba317fe0b3c60d84a917792f360229192977b01149584ba392aa08fc9638c0d008a086c3cc87ed07b61274608407f983e01fc5e880f712aa040c5d1876180b61d8203fc955179a08fc07b8caf008a4b1c10d87990efe1d9403f8c8319ca4a54255810317794a5694a8955008a4aae11f92aaa52b04249834ce5a58e1304081930b1779320e4aa8045047e086c3cc877f258e2f8c08684ab02652f366578045183e4b1c9768bcd17c62f445ec9333059e2fca5e6c0f7008a4b1c99b809119062f342609294979b0b3c07b92c712aa339499a8bcc990725546418bad266b12ac99a5333a666086a99bd2c7181a2ffc1678c1b095203dc4aa810317464cd602d9302a5db255412092ed17a2040c5d152ed808a4b1c9768be317b20b3c5f99331a666208a976c95504824bb40818bad059e2f32976c95504820114963821f02064ccc5de4caf983e4b1c4aa8bdb194a30140208caf26624ccc10d824125d94cce256810d22354cc607b804112aa32ec1678c7d047e086c3cc876500fe4bb60818bb080ff016c03f4caf996e32bc13b8c94995f01049638ca507420e8c10f87910f321e5c3ca90690efe20fc85490a5197618ec1648019004a4bb40ca81a101ae32bc2228ca1265a4cbe1398c52a65b17642fd8363223d4bb6086812ca14b12b431590a4983f255416a92f90ade0b341688c1f17b631f4976823f18a608643ca90a9192a32ec65b85d92211307e16682d5258e0aa49968c1f008a487c8414c1f808a255460f823f25294bb61d083a525d94cb69968ce5093a33d2996c4b50952336a995d2d904394ca61d2839f054d4c9e2ec880ea5ff13dc21050998432311e84c85f697ab017497f495597aa2554390870f188e189c1d2839f26394c9605e852320e54c8e04188490b794c8604e85e3263f115c20f531d819a0a9a83fc09720fd419e19b883ca0bb115c82b906720b94c6e2cd85bca62f4c5c42a53198afa166c30f85bd23ee17da98bc76f25b54c56833841e92ab2554623929b0e421c3c989c3a5073e437c31382a6a6230e941cf90df054d4c3e3a7928ca61b18e489d530b821a04ca612c5d71849324636f90ac98d31b9461f4c1f99220b546344bd592aa2f5460f53098ade09ba983c10d07420e8c96382c90c763392982c0970132314c9718ca0a60700e41ed90ef01054c063fb875c996700e41ec87ef0ece0212612c61d0bed307e6128c1f0b06163c6594c1f984a307c4aa52ff88ae0fba97ec84b25f71e6c10c52f987420e8c97bc11b05912be618a8af8a5eb140424852f387420e8c1d292f3046947d602291f4a5e7007c1648569046d4bc63f792ef8f36469a976c0a304dd4b6e04b80b8983f307c96d929b17614bae3f283d8a3eb47d41ec52e98f321fb48864c1f80f2307c20652e78f36086a972c037043601743cc876501094b8e1d083a525c317b4057826e984b25541d183a5184a157411b52af806e0872904d2070b79414e2ec878c988f2f544aa4c4388ae0264619c5e3083d30966128954985f160c904821c9857038c0ec4c2587460e948358015046930863aa8798983f0e8c1d285b300ea08f25fbc4cd08ae27825eac3a3074a44da5d3c5cd0d5d25566128bf725ba30ac5d3805120d630945fb92dd18562e9c8d189550e2e1c8438785931886189c62386f50c3e30845b44ba7988e162460f8c2120a64b7461592af007a2f546238c1f088630cc01b8ba70006107c22b8403185d4abe62392dd18564abc5ea84431866308461fc589043e42648394c2192aa30fc6128bf70dbe3082957cc1f0b12255461f8c2517ee469c3ca90a90bf6203c610c6e51841312e00e80d698534a7c3f7495592aa4b746154c2198520b746254955984a2fdc62392e12596310c30f8c1f2346312c61087210e1e189c8d4857b12aa17dc42688570f1a1e6c2cd8219185e093c95752e1a5ba30ac2208447188e30cc5ea8589183e00f48d3809925bf1e443cc879520da1dbc854841f017211bc2fb52dd8b1e4b6e022821f25b31e643f683d8a5a34744966d22103514b2e2c991a8a563487c10f4c25a5b230949658c4a987703ec0414c25a5b2309461f84b3187530de04e85e308413096966804125a21e643bf812d0eca4b64387871d187612dc2508c2b186e))) (q (q (ReplayFast.packedGroup 6 0xe4c0e34cc78166112a228d35f199a334c65184a301661c54386854108a22d5428d851d16b64db45184c75a34602cc2274bc781320f1c2a1854518ea2f1c6624c75816607d42a181e30a82151407784031882041c5e2805b04924dfc01980fb010627a43af84810e8d2dbe27b81f503c615042a28b6f0a8e115c2368cc318ea27a265accd10a8e334a0a3d35f182a302c6078c190bae051c622d2ef1009305e2c190c098030edc6004bed807e0f6c3f287ef0fd241b43b890a917d930362cc90fd19892fb604c85d70842026499247638ec6020a5e3c4cd08ae2db25cbc44521cd2dd603085a307dd20068a4856120d510663ff933a87d745c4350406b80d643f2097ccff07d632d42c3871f0e1a150c2a0862710022dd420c812f19c24d842498c0d182d04be67f83eb196a161c9b7848108fe2e5c5e3812f0fca0f52097ccff07d632d42c3812f19aa175c1e3906d083e115c663806b21fa16643c64b9799fe0fac65a8587025e33542eb83c70a86151401c885b0fca41b420f8457198e03bc622805b0e8d10664008cff07d632d42c3812f19aa1514004841916e211c44ef905b01222f1a400c3eb26e632d21f5d37710020fac0dfc7150e1a150422385350a6e06fc37b43eb8e3e1c3431383eb19c24dbc5f68477025e33540fa81e3172e115c235846d198e27ac63ac403020d2e5e0fa81e30a8a2dc42388b9713bd2fb61f58ce126ee34045ba849f19dd2dd62a2854116de1c7c3868627271120061f58ce126ee340467f812f19aa1c54386854119f21bd425284f70dbe2e3a1f5d361182e04bc66a85430a82124c8a4801f0ad2158487e8cc707d6115c9bb8d0119fe04bc66a87150e1a151499d8bed210e33e437a84bf0dbe2dd21f5c5410a86124c00f91490ad243f46638561003241ac9bb8d0126c2305c1e590f318ea042c3168cff0b0a04bc66a85d7078e4dbc40088030ffe20fc3ae887f07d633e42238bed013200ec3a65377a6ee33bc9b781f103c613346638403271705bc16d8174a71311ac5c553878032124a9b8c5430a82151421c8437004a4cce2b78498825f150c2a0812f19c21514999843f004a124a999c12f19c215bc8a44c9ba6661fba097d36f0a8a15040978bed21ce110c052843f0ace150c2a28cef260e4dc2630c541149a14745c7412fa6f202cc13c812f182e050467f937918c2326c9c2c76f27071e648d353798a821514844c0af0bda10fa64dc03d19fe4b6c64d8cb5211203ec5e35089a6de33bc2668403198d326e1e485411936128c254908919f1326e9789122825f04bc67f44d588824de2097c4d50076043409583c926de07c40f18cef02de13342508cc7025e1df420187eb224632d226ac541032a067c0ce8cf919361354844cd0109af1bcc29c44d5833e33e40ca84ad09aa067c67c81950a8214dc0cf8cf90882422465a44d58a82116e36c853888b3135c26a845b08b244d29bcc5410a8a10e421b80170abe41aa844c5430a82010c2c590890fde1fac3c0883f0266195c084810d0c52126467053758a8615049ad5371899a331a905c0e324154dae2a1854526d62de49b89374a6e74dcc9bc8c16a6e74d849b98ceea6df4dbc9c0c71f0e1a189a9bfc5430a8a2db44f3c46d13cd4df62a189d70a8615142368b48a6e71274670536fa6de4dcc2a1854526f711ac5a45379898212ac6809377a6be33823b1c76b0ec54dce2a18b5ca6df4dbc2a1854516f24dcc9bac46d13e14dce066937183ea078c5cb536f8a861514235847113c203349b5536d87261be29b5c1f50a86078c2a2846b08e227845cbc091020d2dde2a185410a8a2e5c2358b76a6d31cd41d75367a3f21b9a941d28301114d9624e936117c94d8e08e8498a6c3150c2a0935ca6bf18e48a4535d823a124a9adc3d121e52f5e5ef80ef17ad4d665268a478a36291a9abc6d503220d62641c5d70b0e320a9aac5250ca222148b8869ca2870de48a152ff8e7e1ada91ed23d0b79473e34b82470b7d121e0ed91ce845f0184117422d8b564cda0a3c09925fd018e3c6809720d244b412e83c9101a1d1c2438485028e038411683eb212e1f4403152df8132175c96f481190221f0a9a9c7190c4d4d4684e92d4a69711d428b934aa69f0674842534d8d9214329a5c50d09ee2d529a4c4cd26622d4a9a3c68f0b754d162f6843ca40f15f4850920704354d0e14490d4a68303ec05f4113813202e204ac3c9022602543a3533f8a6a14fc0c38514a67b00243d4533b8132175c20f53398b3601741f74bd58b362f52852d0a5033a21943bf9084a66f0c0411d53358d961bda999c7810265446e88d91a6a663054c272532f8e221c24985c6650ded4c1e1ff806b0825488e01e80371a1d2f46133818d06a520f608a82b517e6087a2a8c83d0aa208643c890690f7a2f4241ec2b1107a1f043cb82168f5b010419b810b04be1eb483487c10f220ad42a8821ea43f18e4601c501229d2f4615882af0aae003c12f46318b1e42da04dc09b0c622f425ffc2b317e71ef43c84bd184ee2f6a318c09b03de078413b8bd102e218c42608bf28c6318c45f9c2d917e518c62c78045243e208a1eec1fd2445026e04d8c95008a163c10f87990fda32741ee8c03096e326204dc09b25ba2f6a0ccc10b0259026e03f92dd180a01046358cb70b12087c3c887990f2e1e5483487bd0efe) (ReplayFast.packedGroup 6 0x30640978583016e2f4c2a0854517fa2eac60e878f1816439c5e58445180e30540228c908f1f2eac0978583016e2f4c5fe8b6f183a21141e3883721521e3c82c861f0b7617cc4fa86df180e06fc60a4bab97fa2eaa600c5410a8a029421f4bfd8bae1764605937917f52eae05b8bd3025e2eac60392d3182a151c6094bcb8a82151422190e69757160c0228c6293eb20dc3ae90a90fda17cc32883d4908b150c2a0862b0c5a303c9ad8bfc8cb315f482940b7825e2eac05b8c190cb2150c2a2859d0b36211232cc03d0cb22f2c4fa824f178e2e663cc8765187519662c1803d0cb2086c3cc87930ede416496d84710b7919661268169191d10e61808234816f10e45d585d9012e02dc9bc803d025e160c059871f0e1a4b54313884d10aa215c834876f0f3609e412e92db043609ec07b824d18020a9a21ccbab016e19642a08545086e159c21c801d025e17642c190a70bb200f42c1821b178e093412192d5012e2134834825d04f643545d48169184d19665d585d9007a04bc2c1865925721dc442b92d48cb302dc5d59379025e02cc13c86590bb2025c01e812f0b061c7c38685410c4e187c96a884d10aa215c834876f0f36097496d821b04f603dc12682a707120edc64585290a3a2e6232cc5d9007a160c9b0865908823144631d0b907b131466538cbd17aa0f243159350975702dc9bc80b317f609e49bc803d18c604bc66a8c5118be331c2c1861f0a5217e442b879b04362f1c1268baa98a304bc2c1937926c2196462c8c6719c2110462a84a9252e09341278bab97563142670c5410a6d331e01e858326f215042a28ce1007a160c10d824d198e314266ac03d0b064de42a08545032a335416b8c51049a086c670c7990f2a1dbc85480bd012610fc2e892d499ab065401e85830166078c0f581c727064de43b787ed19aa11041ec8c5499ab15042a28439012602f2663c03d178e2eae0b48baa996b482410d4c9388ae2dd2606c7bd05612efe2be8bed177742f40a3c457109a41b499d40b7828e02dc5df8bbb0bae026401e812f0afa303460bc5410f321e543b78c16981b469c5df4bbb807a2efc8d3812f26c23334059871f0e1a1e643f68c0d1776324c6518403197e334431384cd26d5324e2be83d8981b1e4c82c8c0d0afa093c84f4c17a15202f42fd845b832a116a5fcd2150f512efe01e8bbe978f160c8464bbf977e2f2c097824f0b06086c3cc876513ea02125dfc12f02d2323c386871b0d6e33cc34b871f0e1a1514313809113c52e962c083d893eb150c2a2805d00b6211666480ef18911d4e0a085388cb306f42a084d689070bac61644818f36305a23fc2050e6e0ed4862918e816f04bc60580b708fe301c2c0803f07b21f9483684572676306223fc3c7025e2dbc38f870d0a8615042a2845709023064313857d0bae187c99d8b7d16f21ff4836880307be4164426875d16e216ec2f9862908fe193434486d92292199c73544818a8615145a48c1309da2d1a05bc1f103c6302405b8c07080605ba23dc74709061e3205bcc0b09020f1c0978b6f0b0200fc1ec87ed1832175c32c875d0db218a48a48c0f08f602da32cc7e9215216042eb8844816f051c605812f007e16041ed87e520da026420f87ef0ee20f4c0598541089a02dc29d4481981212046038403174a02cc097871f03ea1c340f18541020e306431380fb0c3e27d2240c12f0132160401f83d90fca41b432c8420828f02cc0f181eb028e120460a81c30ea52dbe2a185450b3a166c5fc80ef18111d4e60e812f0e1a1c6c60986af0d1e12c43a9851d149519662eb8c188903051c2408cb50cb24d84386871b0d5e151c5b74b85977e100c6604b6f8a8233dc66e84a5178d196624081470cb232d49b085430a822dbc67b8ce709362e125b7c0b3025e1a3c66e84a516dd31d63478cd0987b2eec2018cbe981b150c2a2859d0b3630d40778cbe816f065423680b697ab150c2a2859d0b362f0e61680ef193d19662408147025e1c3438d86af0cb2328c65e8cad0d1e12c43a984f7171b4d8465347538a822e3232cc71b028e1c343578481025e160401f8c0d07b61f943f887530cb21a443478c8717aa05a45e1824900b603ec9814bd5825e2f3c668816917aa2f0a5e7c5430a8a30f40778cc28ea704bc67b803f0b0230341ed8cd90fde1d9c38d870d0d5e196434b8c9318ea2d842b48cc702d22f3c1278752998f150c2a29307199531d667b85430a82339c5c2c4f709e22e12606c4bb095e33da5f6c5430a8a31340778cca8cb3196466c8cf7095e4d842a08ce7178f13dc5c64b618a8615049b14659807e16042a084bb07b61fac41f8b8d0a361962240c14709024d8466f812f0e3e1c342a1854119f6189c30f8b6116ba11dc5ab448199fa04bc9b08cdf19a612046588ceb093e2f1a240c0b307a6112a228c5430a8a16742cd8417988203bc6624147816604bc0a38c7508a22fb4658844b007e04bc2c0935f19be02641e385430a8215146638b5316aa2d1c1ed847f0902105c3f287470f1a01541f48c0c998f00fc097935f19be026438f870d0a8633ec66384770c3e189c5ae4cc78bae1604210906d25d52fb622880990e2a331c66a8581007e33845f683d90fde1dc429380bc97db4d7c5f68ce299c3128c9a54cd5a6be02cc38a81e303d6150465384f7269614942938b65146a)) (q (ReplayFast.packedGroup 6 0x115c30f8b70976f01ac27b85b7099a4e049b544f78f824d7c27b806b25a62eda5ddc595257d2ede5e5871f0e1a150c2a285b70c4e151c66f8cd319f62df630f8457099a2de227bc7c125a62f2c9af806b0a8215142db8cd119d6337427b938119e6187c22b8b7c976717442eb8c0119a12eae26692a897530c9c0b84a9d89e22a725bbd35f194d1f0603583e50b6e10222adc72f21b912665b8846d13d5106e130927e837f106c9af81bf096e12ac66e41bf88364d7c0df8ca7094232b220dc0410b0606fc03583c508a2150c2a08545093230b465e84ad194e0f448798493229231b40848025003e15a4314856f087e328c20d8bb322960ba486a82b30f82156c14485e318a912662c181bf025601ac1e284510a8615042a284c122be31341e890f30926452463d8109004a007c2b486290ade10fc66c849905660ba411d441b8b060f1402e908d0f221fc43a3878d08364ce224cc7c10ab6175c68241bf80d612642b091490b2a2ddc0df84d5175612b45d4449980d6126484384d5176e12e42508bab26be2ea25dbc58319a22fa45dd8cf29757160c5f28ccd1776338a5d4ccd917ea2efc6824b7796ee33f42568cde96ef12fc2538ce690ef1fdc3cc449989324d7c43b8cfd097233aa43bc4bf096633da24cc499108b12cc2538cdc8933337c2508cea88f30d7c09a406b8b6e12643c7806b26c22ff2035c5b7093202dc422806b175200dc2c18451079211e45f6862b10ee2ddc3c6879121192dde2e88c0117aa32fa43bc5430a8a03bc23c8bed0c560f242db8499016e21142c18451189221dc3c68843176d21de2e885d7180230d223cc3c9093211e42db80b7108a150c2a2887716ee16545e5908727022eac0778c410a8e2f3a5d5c06b175200dc12785830a8233245d58cbf09ee187c5c54877893211e40358ba9049e160c22885430a8a21dc3f39059176e03bc84f8cc8976f01ac5d4824f0b06114484f8c4896ef150c2a28bc288f316dc3c785430a8a4d845fe8bb701de11e460b8c9e88f316dc05b88450f1e4d845fe85450a86160c5db80ef18460f240358ba9006e093c22883d317962eac6648cbf270213dc2eb8b77213e11e491f4c2397da12942548cc5037e327a5dbc5b70f1e4d845fe8bb717da127c5e74bb78b6e1e3c9b08bfd016e21145db8c2d182f12745e74bb78b2a421c620849b179d2eae64f8cc525a613544228cbf1992086c04c85d7182d153683e92c8893301ac09581e303e205ba035c06b17562112035c54d00d6325c2c18cc904e2315c2ec92d50902215a035cbab108a01ac2b485b70b0612625d5cbb70a9a01ac2b38451180232fc2c18cc9217a215c427879b20b216f45d58041043d2ede2a6861f1991126605b8499008206745b0d295043d12662a185410212043424c8bfc8a9b15349af85450a8603bc2288403185a2f3c2db8b610f1e12dc2c0804307b61f9c82c87e921521f944068bfd021a312430f92d50b76155c278848496c315142a180ef080630b45e7806b0ace16dc0959361016e2ff44228c49093a3004022861f190630d22a6c06b0ad61c342a1871b0a8a16dc5f6854d16c203bc2018bcf0d5e30b434784b516df15140488b808a9b150c2a0862b0c5a2ff4879854c96c32fb42bf806b0ad2159c22885b716de2edc05b878f108a2d846008bfd197e0f243c68bd58bae33225dbcbed0afe2f3c96b88670f362eda5b7c57f10be2dbc96b8bce96df210c2bf84510b6e1e3c5d5816916de1a442df4bb78afe208c10c8bab8b6e1e3c1268bb680d72f542a68bab16de09342c1937517fa0f2403584510b6e30c462b8c39193e308c4228bcb197e178c613878f05aa2fb4315878d0f220862611cbd50a9a2eac5b7824d0b064dd45fe85b7016e00f46114c3997aa15345d58b6f049a160c61c4c3197aa15345d58b6f049a160c0358c3100d208442db8c27016e1e3c42280490236028c01783cb193e30e6022932a984f2f542a6937517fa2eac5b78041049a160c611c21b0f321dfc5e78c19821a12840994bd580d630c403481f10e360aa45ea830d04752f560358c31179b0c8c8a54bb782d22dba5d5c06b179915362a18545184511462cd859d179e166c2ce845117562fb45db854d17a92ede2cd859d17562fb4347871b0b6e1c34357845118322edc3c781691546093c5d44bb78b36167460c8599025607c40f1816f0646100c5db4bcd986201a499b454d8d1e15342aa8bcc9757166c2ce8bab26be2ff25d5cc2708a230e42ce859b175215342cc85b7006e093c10d87990eca2eac2084c399832166c2ce85550b3216dc2018c31229601a499b82e918de045415987c30efe4b240b4878e984f2f542288c190a9a16dc8cd91950f1d11462cd859d184e2fb49af845117fa12745ea4c278b3616742db849f0972309c5fe44518b3616742db935f17fa128424d80b708a24b4c4224c198b3616742db8bcf183202dc4228c3917fa30ec24d849d093e11445ea92d317d930ee2ce859b16de16dc1268bcf0d2e1c6c38686b7154530e62db8c19184f4d843c74c2398de03bc6114c1983e2078c095817097fb150c2a28c3901de33025ebc24d04352ede8a58c30975743f402a80849753150c2a28bb701de2ea25b7c5430a8a32040778c268d7333943c680050d7127d612792ae908b150c2a28bd6906f00dc02d92848f1f) (q (ReplayFast.packedGroup 6 0x36faa08c24b04823aba689cd0904863452472cd13040a2392a07c7130e161bdaa06c2e706020b923a7c03701021d3c10f540b8dee4b4c37c54018b06409269bd4092802093411f8d36a80350046ae54098496093c1208eaa91b723f446d831711c9501e2c185890b1e3faaa02c5af21a9500e2d7829121a950061218d2c985f16741218c2ea7ff14b40c953fd9a8a090c69553fb907e4fe63158656a7ef4fdc6b782431a5d4fde120824f1d714246848841ea7df09049f753f59ab2090475353f38cca4fca981c7130e161bdc98193f38cbe45da9f0c35f27c14bae9758aaea7e3093c1208e8aa7df016c2c48756a7db41240ba53eb893a12d46c753e98bae4712889c0430982444a9dec645277947ce0208d1e99ab162410d4bc79ae23f1c7ce803919aa47cc5e353e78cca165a9f2c4a917794f8e28e8b54a7c305ec1ee53df9f463eec7de915f1bd14f2e39893cb07694f769338492835305f428e81a8a3eb163c8fa53db8cda0bea358c6610d614f660ee81ed020d136633584d8a7af0f341e5840aa7ab1af40be852309f92c761c787130e161bdc9dc865f225d288e58e836106ca288a58eca5706be2c729b7d36f05cd4f4e1c990d0a6ff05e49bf53d192fa27429e7c1e503da02c482453b18e421c7c2f3826f2762029c0fb41d383a60d129e6c65109e6149407353cba3261a7a3e8c7d1208d4f260308230a78f0e4c389870b0a661be24bec97d12fe0d8c4db5163a2c615e29e2c04701ad25f61b0836512f94f0e1ba8358a78306141bd8356a77f1c4c9c793b922ed4ef60938496a77705048a2536f86ea4dba9d1c2b927460d5a9dcc38f26054ede2388b24a76b0e2488849b18cd626c200dc01b004e035a9d9c3f700ed312e00a8c4a827b0e3409e81c0956b0d7c55a53b181564eaa9d7c0450082394a9d6c7310761286e1b08a1a962b0d7c58a45ad8b5a0ffa074c0e908c51d5e01b8756a757179c1374b03968628ac1b18b02a71f0e3c32f91648d474e3c35153a9803a09ba9d3cb2508d62c7a9d2c0a1013e07da663ccc7132d33be2938ceea747079418653a18d22405a9cfc20324f54c1e98384088ea30c8c3a8539d87321f5a9cdc30d0616056486a539984220854185487b87321afc1b1887b0dcd4e5e2d285cea72b1f7c3c4917c982f185460b539385820d5a9c8c7270ca21a72734ce69093a39629c7c3d1079a138a9c6c21507a219142bc40bf862e02fa3a8c2bd23c91bfe361817f09f91a8e82684e88d3f1a8c37f869e8297052c3a8538981ea07da9c3c1ff12fd4e0e2968512a6ff11d428a535189d24d442714abf88da2afa9bbc025003e03d284ac2b921294dce0ae831089b7052426d536f85920b8a9b6c72b0a4a152a9aac52906ca33ba9a8c157092d4d3e0f28310a697144c286818b22754d0e2cd8c2ea50700dc94153418dca1b847c45223a4461e4299cc1910312125a995c15d061d4c9601e8de49a2f00dc01e8d16a57b4af43ca530b909a215c834879b20ca086a117c5a3045d4ace0fe885d86ca2172410c8210fb106be01e81af25b5073601e80bb035f4acc10d41ad835a07340d753038e261c2c985517f82f645fa977c5150a714bae53f831714cd4b5e4d0846b13314b56038823aa55f14b437a52a996ce13c45ae5139821644e294dc19106b54a4e03a90d4a47f01c491f4b3188da2cc2940d1930d4149ee3368c50a4ab1d7c041524ba08a102a91fc30304750fc63f883f0a18b41a44194cefa31e4314677523d8d22407205fc66d0d4102ee05f80030175488e0868746a40318b408582b4a3a31a3c76a51c9a47a0f628cec1352337003c05e517b82161f028a4c5610aba0c0499b801f059142662c49098907b18cc41e511b807a446a861d149218542b62c390ac991f19f46474c31840230c28afc03d240d427e2be909ea2b700fc1ec4c518e4e3142852c5852149452e0199340a24715f496a50fd83fe49ea0e7c4f1039d41de94d9076992f12d464b4bd58a3a2f52879c03d0435439e020821aa1bb16048ce50cd80764d3a850c57d214142f62c39072a17315f485e4c2b873a30aa853c52122f54236290915aa0fb0e74866505b808a488a829c67d2525411e1b192809a0307f48e84cff8a5a472267cc3c3224533be39b83ae870b1cf41c24ce58a82411a670cce119ca24dc1af88d499cb0d841b288c299c3249c4a68363118933562c0885a998f11b45424cbf812e418a64bc58b07b53246280843c991f15dc2ba904d005e0fec274408b8412022a640c42701da118a637c68524a9319e2d285a70e45315e2d5934298a313cc9aa4c4984c24d5a61dc1870a2130e60f281dd038530d62f2843e80df01bc0fb445d81c6181c22e4c31875a43844314c27864a08da5dfc4f1177d308e2f680af0a6614c421e4c178c2215e2600c63b0ccd2ff62a0924a97db082c1df4b77894212e425b8b7719792f560be8bce93e3278423589f0835307fc0d44bcf83fe06aa5e1c1fd24012efe397926a976f115c5a6480199b24de463347c18c5a0aca27bc5430a824e1c40044d580d6078c0f585b70f8213dc5db8be9016e04ac0df84d5038616dc05b8ceb033e1c7c3868545147a189c2358a4889ab1c7c38685450b6e13546688bbf19e52ede27b87c126be01ac38f870d0a8a16dc2a38bb717ca337c05b84d5037e33346718bbf8c4e) (ReplayFast.packedGroup 6 0x322c3f490a926f2317c07b854519f6114c87190b2991702e496d809918be4de46694c15982a05a46454cfd8ed62f145f5803d18e6101ca784c738ed62f145f58c731962100c6628cfb21e61e4c82c8407214204ba67cc407025d31ce5f5803d0b1e086c3cc87ed18e6337e67c8cfd26be337c24e8cea99f3130425494f3182931ce67c8cfa8ed72fac3b58cd326f2317c67d8b99a0fe469a4f0c27b0ed11dae3b58cfd0b1a2fac2a185451732090462080ef198a01e45f581f50a86078c2a280fb020e33ac22b89e109da277a5ccc4170f3b00f45cc821a8ed71dac20bc5430a8a016c02e84168ed72fac6398cd326f2317c04b935f19be0f243b594ef022a1e7460a4c7397d60f1c04c94f719621daca7794f88f3b0b54639476b807a1d343b5879ca9f3105460a844f234553de01e858f10b61fbc3b8879ca9eb12845b65091a1224ac2a79d36119bd53be086810b29dd53c6097824d049e090c6458bc5026e33f4a7894f3037e4a8c3478ceaa9e705a460a54f18c5a18aca77cc7326ea337aa76c443009e035aa75c18b0251039e29481ff01cd185e1d286170e45532616e82d902e1063e0c794c8a94b011ca5254e98cf2494aa73c15329cb081c0b753ad830e081c0e151e1a3c21b9a8fcc6e723f24eb2a71c709224953863668579085e144a31bc6370c7230eaa6ec19123da1254a6e54df8322537636a8356a8d70ccca3554db91021f841d954d98cf243eaa59c40929661042a68d1930d3548e6a6884232471535e42690b2a9ab15942bb8666a9a7164433354d18e32490aa67c48909cd521e3858709290d533619982a6a9970fcc921871908c153260c5802ea98f0cc40b954c58e72530e19886b2a98348841d85481a90215e2a5fc3f50c2a119a920c46108c61c4c92051ed832247b2366c6cd0da215e2a5ec60d0f4152ee2c684a50dc64fe2a5cc5a70cfa15e2a5bc289252552d636f85f8a967012c835480990121ff2a58c73f0c4d4b9e97387f8a18303ec1278087a1821e643b28086a0e72134839519b833a466aa57c693254552b696f91a6a9571fbc3cd8630a95318b415854a787020a9aa52c0a5005d528e04f80a50f41202e04187671015528612690e6a93f0474017516387960f7c8b1549d848247d241bc241106d526e31982b2a18f14cc86354998a0a125c24994978cfa494a8cdc77f0ede466c09654958dc216142fa4c0d847e0bac10b85510f22155c6065345874619ec391502d815e4d1211ed02d0479524e34084e8a547163495154918c8218f439144eb8cfa1c8c32084eaa08316ac11d48118e4e1afc8fe90410dcd18d631b86350e45121631681150f822044242548fa1961b4c2f68358a91b173431351ad86ae04a436a86cf0921321e07191ac83530d940d44c85990e32140fb46778c0e088c43146758cee19d42bc432f8e820cbc1c1548b9ee63e0c2548f54a9130cac847548787e643ec0f68466a0f7173497f4bed822641ec99d438387062fb2a42c5c50b96435aa41c3f324c102ee2fc921501755206013843ca8ff25541218ceca8fb19e4274408986ca0f72043c0890002021a09cc13f02720e9407581f703064772a3dc211053151e624f8f74a8ef08041d952458f6649123ddc39d0c0e1eec143547582a205b2a39c041252a086aa38c5750aee4a3c017546f8c0220e2a36c63b05914a0694083b485fb0e0c1968bec83a71f6c3eb87c90f9e074c17e546b841e0efaa34c7130e0e189a1c4c20f071244f2a33c38f0df5171e2e385c321ad308609582e48b8f1c4c38385c90c4d17062e385c121ad13560a88310826f13540974131826e001409848038482016c610821688fb0f2420f88051006004c23e875c94030d845005275815e4b8493a802e944f289c57f8363166951265018a8306c629aa52ac36114a90a5614a944ca84f161c8ad50a5807642920e7c519039d4e3e13394488d8b1b149c74c978072325a879c58921e51d4633f8750a6571a1499552938b664a4a829c15720a5496e1bf925a88f70f2423d52a7821a4a9a898c53322612bb6a138aed28ce2c9a576c31506362bb2a33c31915b951967bf82431d4d518e126823f1da5518611f8ec0a8bf1cbc2a543d5a1560f52a2ec2431d5d516e75482431f0951661098278964b51645024b0b964a2c2c1af8a36a8b329b41af8a76a8af3aec1218fc6a897090ca2554559f2e513c8fa461b82c607da2d2c5a50c35514e1f98c6ea8a322248c484b7093a39aaa27cfbb04863ad2a26c0692809512e80784ab1cf551260c693c2a88f12a426082431ccd206ea20824310363fb275ecfc904863af2a22ceb104863e6aa21cfed04863b1aa20ce0d0486395aa1fcdc30486380aa1ecdbb048637d2a1dd02104863b72a0fd41f151550e61c7916494cb0c5c5325415a82a093c1208ed88b5f16bc11b543784c24f0aa1aceb5048235aaa19ce9d04823542a18c317285f29741af89fea85b281c1af8a6ea857175c2ec8eeea853461c76b5427951a29dc18b8a60a84b5094125823f1a7150966af82411d59508e6c982431a65508604b882302160f140308c20a83f11ac5424769a2161da465f541da83a3b7c1208d9ea83b093c1218d38a83708140ff8a02986702746195419894212cc8064e65897212c424f8e64a82f12e468f4d8f8976128c6c754159a6a090c6cc54138482))))) (q (q (q (ReplayFast.packedGroup 6 0x9d6678827118b609dc5f391a70f2a42a43cc876f0bb209d48918cec84eb0034008840722162f02088ca13141d0036678800d19ea044463892c705aa336c60884ab1779044608890690f22161c85b41118222316c2c38045043e1e54854827501660f4c04d800d19ea4aac16e8c99066e1b9441e911f19d2336c90f8cce85631dbc3cc821e84eb2f9c113c03f0b0e4b648d34111808a09c464c83a507424b84667800d19ea161c088827317ce02f604c85d7234e47143c8879920da1dbc21080bd09ea0d8c94e883d19b504461388c99074a0e849708ccf07a6304408581110166026a088cbe70132067405e876d0efa04b2006c3a1074a0ac464c800d18b64b8413a8ccf04b22f9a006c2b1193201145de84c1182212a466d92c718e218b42c383c312aa0e542ec821f0f221e643ca90690f7a1e343b790a90b3e1f343e094a9001e04441a0825d044e09dc5f392b9001a17ea3e6c95503de07cc0f081e905d60b5c64242b1808a2ef42548cdb258e31c431686490b0e0f0c4aa871707421c3c1d2835d0dc246ac37b87910f2a1ef485490bd199e4b8c62d85d9066e0ac43c6822b156d1dae1758ad28eb715bc24b47558a86484236ed20d05911b6e14790d48c5f0dd462445e18092527a2efc1e506ad176e2a584c9102620aa2b5c72d02fa148c1ee45638d9e4e4a2acc6cb22210e0e3a083828aa30c6c85a42b18c5a0cdc158454f8a06124212cc58904b10f2608a949a86cf04545f9949a863f1c64a26830e863b535417042f1a77a4a7417042ef8b1e160c7ac42af8b0e16042c5902484b300f4a5642318ace157c2e742298ad6158c2e741af8ada15942e7419b871a09e20cbc21328f502d68409044812b31bc949932a80c70aec184405fa4360702006c03d042e1e448348cbf04fa17642c4879521521ef43df879b035e42cc0fd872900c608c4006805f178a1e0a031c5550b420acc41d810f03b100461cf83a3072a255404a8c9504e209dc1c6838f18a62f6c65b9305007a17648d391050f221e6413f90690f7a097c12c8cbb00c6004463e82d7180a042c3e082f50452088c3aa88bb11c624040cb83ad0db64e72008c5d9234e1e44834825f0f2a42a43cb87cd0f321dbc3de910504fa09fc2c4803d047e0042031c2591976025464a827717b632dc8d387910b1209c462985d9007a4c144aa83a1074631ac96282d117d6329460283c90c5612b440180628023176419f83410c5a0bac15980110016043c3ad819b016a07f418e40b5816a080450a4259812a32541388c53196e176413b8bdb260a469c3c8906904be1e5485487970f9a1ef44aa910504fa09fc2c4803d071e0e541d1839f05a60b7416c8c6b180a31f419f8341021608fc17582b30ab218bc3a3805f0336065ca39419b83b21f7c41d819b15ca46d42fa419b8e5a1c9c18f409592aa0e841d2809518a64b841398ca1196e2f6c2eb8589234e4c1401e91c50f321b64370876f19762e7c05e8c05032a0d8c16d82d515a6176c63e409592aa0e841d18095066e31ac962807f194a00f40cd8cbb059e0b5463e8c05047e06740869295042d066e04a833718d601fc01e83a307424b1465290830f321dfc8668c05059a31f43b58caa812b0e841d182af18d64b1403f8ca5007a025416682cf1746301465d87990efe433204ac3a307420abc63592c5194a0f2403f803d260a25541ca8c7d047e085c3c887990f2e41a43b787d304b2097c13f827d0bc2153c11482f105de1d5404a8109059218ec65d83670336076441d83ab0dba0da21b3c36b016a0d9c36e82012269153e4aa8c7d047e0e841d18a5c855f255415785df18fa08fc17582190a9e15422efc2af074a0e7c2ef884d174600f401b8bdb01362ec408182db196e0a9c65d85d90c3a52525d1cba3043d177e3de85df0a9e155c10f800505690abe4aa87910f7a0abc60a8c7c855f0bac6068005055d30563c885df0a9e30522efc7bd20d244b412f809b001e0b6c2ef82b4982b1e443de8557056a042c6028c1502d22ec260ac83712a92fae1d083a3258a0b44652810d18092f163179134942725541d083a314252e7e01d819d01792d262c48c4721e527c61b18afc8b7b16742de476b87420e8c96282d525f2329465d8629093e52ba2efc62d1975176e1758c6a8a9339a425b84a11fb9134e33094c4889728c42948b5a882f105c09785830bb6177c30f8cfa882f4b746588401198a152496e8cb108962f2c66984d30a86151422b841716922de423880cd13e1105e22592dd19622f2c669845709a6151420b8ceb09da2dc220bc4170ed611c43a744d389a61dae2c48cfa89a7187422592dd19622f2c66984d30ed62f1401b821b0f2a42a485d8cfa8ed74b74658861d09a633e42efc44b25ba32c45e58cd308a216f4421884b0fe21e6c10d89f500022f142018cc508ae209a269c4d30bb704bca78824f049a010460a8bc489a74b74658844b0c3a2f2c6698cfb0bae17dc426906d09a615262038bc489a74b74658844b1796334c2a18545048231040778cc508ae30cc1398c5e89a352ac42d444b973e15042a28beb007a1dac5e28c7329e210146628cfd1962163c66f83db19d61fbc3b88c8b01ee03f407c907f19a6112c04c845726fa02f48488b4b09a2134c2ed85df02fa152489a507f97d600f467e8cb10b1e337c1ed87ef0ee2) (ReplayFast.packedGroup 6 0x443a472c48703810cf61c0813480470cf401148df8e7e2e9a457c673115d1ac639c86b091b70d948ae481390261ed234ec66d062e1a7245ec1bb05c922c635f820518f922be23b84da91530cb41df489fa6ce34023d5c37505720b7a2b8c31b26a90dde1bb925088f70d8c7ed43cfa05639542508fd8879b126c728433d867a32dc1e784ed12ce32dc23d83ce879709dc09a433d87960f3419e8cb70ae20f3a3cfcbc1096a12747bd42298c6608a22efc207038215d60f281708ae313b4278896a899f05243ac447b927e11c427688ae879f257c27983cf12e111a67db849d1f3d116613082a688431ce433086f6879f0f2c1e683cf12b211ac20485cd12dd0f3e1e683cf084203a4458442188e2334c4b743d1a59a51da1e0c397099e1f7c68043ab8d7a1cb437343a9a4be411a19dc1eb0e450c2e33d830a8453045419b82b50f56447a10bd3fb10a500b60c28352805341a4a6b4023a5ba0f2c1e78fcf075608a445493d70052008c3c8884d005a087c01e93af1be609dc08182731fca3e5c78481410bf642cc1b28471113d00b61e5802c80470f2c011802d8b123f92011c3cb079e3f3c1d583d11fae0f347e583c1005a008c76094610b463d543c6862b0c663f9c1678f2a805b41b483483ab04f620cc784828904e63b046f980610b4600f404c847b084100a61e583cf1f9e0f347e5802908d2115c47540298796008c760833b1eaa0ea47cb80291e1200b43c8821704324ebc2c682db1fcd00b61e583cf1f9e0f347e58575005a41a43df911f19d20cd419b82e905923caa014c3cb079a3f2c0118ec10b4601841e78fcf07560f447eb80290ae209cc1378fe51be647b42c490f3007a026447a847b0f210eae2eb8fe487530f2c1e882d905ae2224476433b927e0cec1c7838d06ea240c45e852911c90cee1e583cd054e32dc478833b067b1734204433b91520f2c7cb83ab07520c4c0118ec107a23f5c1e78fcf079a3f2c65480290ae223f446d83170bbe33a446f826f0f3e3c243fb833d067611645ba422987960f341518381026a08a267ac0370b12311c10d45df85720c2c18487110bbd33c61208ed299db161c2fb90ab10b533ae38887070d6533a62d193c899bf39cc255900a92931c4437b48a9915224fe04893d6915322a4238846d1292334c49f4cdb8a5207fc39584ed214e48942a54cd3879a0f3c6524ccf860a08ea662c24f282532ee0ed83be8717082c1c5913c996f0f341e8933099630d8c948422984521022234c619079a0f3c0798468995740247f084a9202d329630684609943081c0a081c482b30ca433d83a3061a0c2c0f8815928061c8a64cc64109213256195922a9917081c9314c7d86c24f32639c6630d6931c6193917498d702b421f4c69a6aa25ea62fd3a52711316e5408a7306c22aca629ca49166e4d545c94b1b8e0e191a581c5010a71295623280b494432c0c52a8a2106ca2c6a52ac35f14a92a5e2368a9698830e341724c15a5c20dd493a4c118c72125a606c0a7015217ba602c7190e161ada219c0ed08652fce91e901897d748dc5f3cbe71c7a12d47254be7896e12e47cf4aa989e613b45544bdb82ae139a5e2c73d26692f067a9849f1eb92ec672d84b11ca92e8e5d18e71096a39f25d1c4b7098240725cfce5709723fb2572c5010a752b4e2798b20956f13c45914a1398020b7a246c3cd07f2055c2464a0f8d1e3aba49cc62d05691236273848d0af124062c0859d2391238e4ca8317132122ee25092a690cf0cdc976825e886710cc3d048658b1e4a5a2d6c60d0b5920ee0a9882b8cf2139a342c68526e5200e28093bc8f9b083ca3a47c184d21b4c1ad476d8b3a473a122c05b048902d605a80ee848b091404245078bd2141c21e476ba922125a35cc501092d167e33d948889eb13bc350436b8572464213ac35f236d071e0bd8363035504d63a0946a8223071496981c0817b03540e3400d92aa07bc0f981e103d202f463892c719b6003467482751932044460882cd05aa321467a823f2976163497d8866822302f463892c719b6003467484a704ea32640d0810d12aa07bc0f981e103d2010409a877d0efe1e5c43294bb19ea0b3c642823f2519003605e8c7103de07840068c9905a20b2c0b8400d86d633d405e8c71258e336c006801109ea33c4370859f022230422cfd2f90ac20e52088c62b095a044227acbe719e20dac67a80bd18e24b1c66d800d00221b842c290a51822014497c856107c64fa4667436b817a31c4006801107420e8c96985950c762f9c164801907c633c412c8cce8223163402092a10cad02f613a80bd0222326462d8337001a00444aa871707421c3c6788279210e16242ec92d30b261bdc67a8ced28fe18b4370859d12721ae2088c11106d613d401e8be6822333a40f08275193202f462d8337074207a41d28c11038a068408844f584ea326405e8c5b066e0034008895503de1c5c0f9870f03c207a427a82db23461be464280d50ed513d61b58037178209d4154816905c10dae67481e104ea326405e8c5b066e25540f781f303d2303464282db19ea18b4841858d0dc61e5c41f87d30cae149c1b540bd817a00f41398be6872b111c8d440bd874a0e849708ccf19e2175c13a8c990b1231a410f8ce90f321e543b790a9017a442467a40bd8b12003400892d317ce02645cf80bd1821)) (q (ReplayFast.packedGroup 6 0x9e40598c21035915ce18e802b032a33840cb82130ae61f7c68088e10a5209e401482110c4224641118eb31d6e111449d45738f120c74015819519c2065c109889321f913fe29484fe8a4300a413d8213263a09e228fc52b128113fe396817b042613fa0cbc31d005606546708937032e05ec18e894d04261cdc27fc89307b9065e28e897312ae065c4ae84fd88da11ac45b82a512ed065e21185471f550226290896c80570c7410a8213127e0d541a988ad0d7605e40c28089129a23fc492897311aa0c5401581970a3a13fa0cbc8250fc242d2015c029011223fc4568925044608541098353030a235449f8973066a09e428f851d09fa0854109893f066a15dc2b28211032e3a24015864905ca0e548a78e8527ca3a1a28fc21104263a0c75d8197a23e16248349072811308541098353030a05e4456831d0052022445988d70446065c462831528b215cc10a821306aa1c4c1a98185063a23143968415127e079c28f878b005220f41da87d70f66321c3d088c8907b080445f889c8f17085410882131d2e3a2475484fd0bb2027437087ad1dba0b6c7094573927e233c28d87e31042472a28fc51f119d065e014831d042a084c1a98185011222cc45688d7044624fc1b289450a46065c13c84fd927e0cd410a85650422084c74c8e8d1db613f476585e3013a447c3d690691c2e1e441ca86311d89065e49f831d06ca251429182130dc209e401581971206033449d402b927e0cd42bb8215005608441098e7f1d123a3c2c492d31d0a011441e84971d0d13f601185770aca15cc2b684fc832f008c2ec821304f202cc49f83350aee08542b28573042215b42c481971d2e3a6c9698e930c621e44834911f1d2a13f62229480832f24fc18e8945042a084c1a9817906aa1aec19a88f709fa20943c581a70256065c16f48f78c66419c41e48d792320d9446048b391c20d9445c4089863a00a445980890446235a459c21504260d4c0c288ad127e246448f88b31181022618e808911af08541098353030a24fc47088f3117222ce449856a81130c7419a893f042a084c1a9818504223a0c0bc802901122314467872d062a0ebc3ef87d70faa1ecc643851f10d2472a28fc51f1195022649f80890a56148c4b04089863a24fc10a821306a609e405981791166251439680889167084475b831d127e08541098353030a09e445980b302f206ac48188bf819a14f2459c0b30ad6084c10a835303ce0d5438980290f0a1ecc40f8c8721f224f420a87a0915b0854108821306aa0d4c388934e915307741df489f914211c447b4893816609e242ec215042231c242cc21104260904741431d826a0c723d8c20f22791e0ea319464863b085419683850639188619185dd842a08448ba42f58662252a179c34105e60bd489a402980520a7c2ee45ff8e76189a2f8c8a7114a0d7c44e45dd8bba00a401685f108e211ac45645f1805200b4459846d12b5177614e802886f73ab41218f8a865f0cbc467851911950cbe28e852712c10aae6628d12835336e41208d0a832f32ec172402d81e618640cb40298052227c45f802d065e242410987370352245467d873b120e09e405993e10a2e147437c86c9121d06a619789090e6e00a444f88bf06ca14a40d48907127e243c2b580b328b106a6014832f1212227c45f945901664f82014c029071e2452014c89f06ea241c35f88bf02f60cbc484872d005a0d740fe861d1a021f7c3eb87d90f121f3c420834719be2f0c8fd90ed005232fa016ccd3122a0dec45f802d042a22a415582e503520b82155c915065e24241bd88bf03fa22a442e87dd10b21f5c3e787df0f121f6c4368365005a244439a889306ea241c0bd904723fa2434191833111ae241448985b905560ab4336869b0ca2193c2ee85f10bfe0e622f8c75d0f061dfc3d8825d0006025c09981a48bbb17742f88620921b0cbc48481fd10ba1f7c3c4821505c604ac66f917c91530dec45f8915005a085418982e105c60dd4483817b02560cbc484836503fa243429592d086f700b410a838d02820b92016c32f1212334c48a837b06ca0d8445f802d120d0dee1bd88bf113f0e34454488182820b7a1bdccd3122a19241978909113e243c440837a913f0cbc484891119a624543248735127e241c35f8cdf113d220644087e11a010dee29183aa805b0854109837b0059334e1c7821319fa334c13c4df381aa516267ec32f054d242e06582789153084c13c80d512150cbe10a8211065e31c4482432f867a0cb446b8913065e0c641518911035e16e41c08f4a865f0cb41ae88a9120e08541708385122a0d8c45f832f29a922a610a821306da0d4c0ed83550e0e22a249fc191127d06a629481ff0256084c16b832d121221743ef878908f606a44839357121d33ee10a821306f245e267cc423248d337e295890c99a7033414e890a84eb245c13a88c099770cc4a6a4cb78c260a62654c7110e120db465d835698fb2d3c2358b669783268c278899c974f008c39f85cd23192a760dd8971814a478a4b7c4f31539070e0ef81e707c6409c0e14889a3122224a288cde92d71cb49b383ae92cf09dc0e2495f896a127c7ec4959896212bc24d8fde927f085410986d506b5240e0fe81fb114d23f630688f58e7e5232478c5150a1e1b2429f48ed804607b407680f102ea17840b848eba90e) (q (ReplayFast.packedGroup 6 0x3acc758803729da040c69742f9842a08441158e91055a0ce41a0833f0052095412b839d0e6e46c417987df0fae036c0708789107219c475d8589065e0ce401586d910a2223c0d2889885e746c4870828684570ce40148257065e00ac36c839d042a09fc11582f309aa0be439b91b10fae15ac0bd8343111e20e4793866f0b1221422b5d1b10fae1f3c014822b04460d14360821500561b6479385891122214226ac02904460a84151889e85e700a4111827d04fe0e7419f82f30e6e0a0415188e0865f081410181ff118a0a8444e42818e6e1cbc3998947026a25d20e8c215042600ac8bc81d102f20a0413c80cd065e230c44e817f08da233c67f88c8865f05e410a8213005645e40bd817d114a24c42368cff12550a0610a8213005645e4494817b118d074642e8029065e036c0e888a7054a180a0e8c029065e036c42e81d1113a0a942b541d180520ce419791b10fbe1e243eb873704fa037c07080db03a206941088339005209f410a8e910502084c0159179073a24a41a088390cd213520d2c211042a3a4401586d9042609e475d80b3019a17642c481a5111a17ec08580410cf742a43a6432f90ba0854109802b22f219ec46189270e6e24a413c80b30a420f7439d832e8cf7217410a82110d0a00ac014839d04f6084c3ba87af054e1cec13c80b300360cbc3c2878b03fe06ac3ac8787028a1f6418891b1242e19ec4a1852d129625140e789408f1708541088685118a23348ae84f10b3e234a3c2c7850fae2f3c3c5432f8056145c37c86c9065d1ebe1528565042215b4109827902064fdc2cf85ce8f1746c4462477591c21cdca0d88b9005600a41ce82150422084c8d887df04f20764059814527c20c4428b92168a3f14748674339863a0ce227ec93308e2229219cc4fd0a3e0ce4301c52112750ce6015873b054a229c236893d0c1a0ce4a46894a86730a94109802b0052229c06d861d112e238436c839d042a084439786211232088c3368e831cfe3a341418339055a17e42c487b70e0a213430186050f19147e27e8215042600ac8bc80290a3e0d7c45c87750e760a942f880db08da2324306948d11a615443eb87b30506088c2ad477589fa147c1af856b8a42231a2adc6211181147e10982151dca0844741802904f615942b6851f054e14844738859047e090c69f8eeb1dfe040c20385cf21a6371c77c86891e0600f477d862d096a4a8a28fc21300561b6430e8f010b1217e442a88570fda1e6c10c821304223a0c42c82431a7e3bfc20392b11df113f610a8213005645e427e8927005209ec1538215042600ac8bc88dd0052229406d88c303fe1cec13c80b308da24ac306851f0506088c48b855b0fbe1de412080fe8ab7085410890b50aa20c4c18589348a3f23743d987d70aa2523449a44fd842a084c0159179054a148449442f98052088c47041c78fae1ecc3ef839d01b6080443182f903b106b639694771a0222720cbc31111b102263ff8c32805706b4015831d054a1482015c1ad032e1054015831d005209ec1088213054e37cc67082790166209404488c511aa227439680db04020ecc3ef88310ef203fc03c93f70b9a234c3c5945f08da13c446494cb11990226015802904f60c7415381ad1be6209410982790166338430e81971206071c49b88b702f6036c04484fd01fe21644498c3709ff41442fc44fd863a253410a87750eee1e1c3ee81a5075a04ac18982de811300a40e388b701b600ac49b831d129a240c1098279016613f407f87750f0e02245e144fd8056071c014827b063a0a9c0d68df3104a338430e819710b2224c2fc884d20da13f461941c7863a240c015802904f60a9c0d68df3104a084c13c80b319c2065c20a821109fe249c45386bf02f6071c03c856b27ee17344a5855b08da13c449e94cb1285071e01488a701b6249c481821304f202cc07f87750f0e147c0e3456b8c3a084403c885911264fdc61b85cd20da252c4268727216614a432791e089ff0c74481802b005206b46f98825042609e40598ce1032e34042b587df0ef213fc45280db01fe21642f1809d186e1ebc12f4825863a338447088ff11ba13fc45c41ad835a0c7449d41ad805606b418e802904f60a9c109827901960c746708957125213fc46341ad92ae00ac152831d042609e400d8195104a0d848d887df0fae1f643bc88410d7e0d843968205115a4a44373883d22b9065e0158197117a0c7467082131be609e44ab8361035922fe3108924917b0c7445e8ce08d1711ac87b893c832f065c18e868b118a22f618e88b3842609e406a893a8d17065c34588d528b203544ab468b832e46c43ec88410d1651643c580d5115b14944a84893842248c23c5c52511951ba66f988e68d171cb40cb802b063a1e2c37486e7042609e4396820522ba46c43ef87d70ef2209441e868b019a231a345c8b9016600a413d8211113a0a9c00d80db01fe1a2c22282411d6520f61098279016600a413d80cb054e187441e8efd0d16095c84c483d8c92085445e468b80520e7410882131d6e3bf413f827d0482090c41c80ff1f821a2c2e688b4904b06b4461478b84261afc2b9c8c304f206b606a8928832f00ac18e8029032a33840cb857303aa05ec49388dd1a0214a43ef87d70fb21e243d98841035a1c0414382230d77188448b41ad8e5a085410986e70c92) (ReplayFast.packedGroup 6 0xbda197c651238d0c96003835d128225a44658731272a0eba185c67924850bf619880fc85ef001c1ae9369075a25d410082a51169043e00380fd04ee006c31082d705b20bdc1978215042236dc6d2810f1b850bde10a82111d32385c771810f8216043c4114225a21648542fb410f8c5a2ffa07ec0070036084407e810f044a0bdc756858904ee36e4014827b234e1e5485494a70422084c1928e8085ef001c18c83150702252a087c0fd000e09dc00d8211042603dc15281af021e09346df8e8b05fa3b7a087c0f7021d08962ee822484eb16dc2ff40fd842a084418580fd044b0bdc112800704ee006c01482a50542248448c838d06ea09d43eb87b3190e43dc48e4225805209ec19c8225054d0ce61c08006865f162401e8007234e0e3c1c6838106ea1e643ca89251182246448b876f215234043eb87cf23fa0cbc07b92da865f00a413d8325054d0bde108800704ee006c014827b04263a046dc8ead0b120bdc07b91a707021e5415390a9064b187485942f7800e09dc087c2111b723ab49c282f681fb001c13b801b0422084c07e810f1d0236e475682fd807a4e1496d42f7842200f410992db1d01043e07e800704ee0c5408782a505421a2c4a3410f800e0e0445340fd821e001c13b801b042203f46e0824b049a34246df84071b76095602292e90c6103f601480db01f603f412a858f04fb18c43cc87ed22b5095600d821104fa095469c8ec5049a101c76f427d8422084c6958e85049a101c7454255805217641ce803d0b12469c8e387910f321e54834876f21524ad495c85f70d7e05ec300872920fa1ed417b87d0821f1a240038277003608441098e811b723ab401e85d90b12043c978825507b23a7a12ac403080e3a84755861f0b36448c8fb85ba821f001c00d821104ee36e407d8d2c8037001c1ba80290446006c003838f117d006e08780290446001c152801b0702089631089190636248c47e83388037043c151810f003607662e683310297301447a401b800e043c1528029071a088c003835d0c42246446089171146248c00d872d03fe1afc0bd85710a521f5c8fc83d127c21f3c01d9101208d043e19d8029044a088c13d8007071e0e341c08375054e052c16b8331035e18840488919124a230448b8921065e1cb40fe8d0102f6180413e82550fbe043c3eb414b805209ec0038381054e0cec11185650ada052c2e7832505f9052e014827b000e0e0419f82a6821f1afc003835d0f9e0d14310889500520e741088d3720520cc4491839903b219ac087814a864b0854108832506150d0e1218e3685fb43dc17e433f8422024469b433b84ee001a19cc8a308da2472197c21104260c769f893fc85fb2474235892085f7173433c92fe85f33a041218ef485eb36e41218de285e707a419d42ed8962257a0acc74102b10a06320854e84ff1b249c1422b864e1f320e8c5832941069605294ec80c70554031417f8c2210ca075c02304f600a4075413d872644c2070c589261502fe25c941880fb060409e407b81e24eca015c731017d006e003835d2361001e0d280e1045600ac00d873b000e434415282a3042609e405989530d8605fc30e86d900520e74455893b1132239c06d820323621f7c3eb877903b21f3c07f9097068e01f403d8893021e095433d85f88037074400d40e181c20746109890b000d038600386e901c2001c45981d10626001c10a888083a306940e88029216a1f6c3eb87c90f6609fc1158621123509fe06d82230506218c19b870305f508ae6f9800683a3001c6f988aa834b001c0ca8215042600ac8bc857281c30a8c00dc02b000e006c39e82fc81bf0e14153401b805209ec1534007863a006c301821304f20854109802b22f2001c00d80df06be24cc07084710be1038610a8213005645e4066892881bf0854109802b22f2001c00d80e111a1006e06f800706720854109802b22f200a415182a504f217c400d81a503a2230c45c833704460c543f187db0fae1f243d982fb0e06218a0e8c02906be237411183150fc61f6c3ef87d70f921f543d9927d08da218c497892b10d21c04a65851f045506961528213005609e400d82a30c3a037c0038339042a45e436c8029004e0844462892711c20cdc1118e990bf2213442b906d0f3618c474994ed088e3a5474b851d186d037e06f81a50546246419185dd1231069606f831d0c05038623888c7019a17c206fc55b042600ac003821522f20d7c35d4007842a084c015917903a2001c48b88c101be246439b80e10e7609e405993e10a2e147437c86c9123d0386290891a81bf0a8415188a308e22482003c32f06720854109802b22f2001c461827f01be249c15082a309f9037e10a8213005645e401480df0446237206fc215042600ac8bc802923620bcc3ef892903aa036c07080df0f12069213fc215042600ac8bc88c3067200a410886010c0e09fc499892b05460a944938279236202cc00d87df0f1221a45ea8eb30457108c4984007867200ac36c8029042a084412b822b1d220ab414086051d7616242fd885110ae001c94f4281842a08441158e9106720d0419f802904ae0cbc1ce82f906860a1c3dc82f703b21cbc14082ed05460bd474e42f78f721edc0ec82f70e090d0e10880290672038c01586d9004e084c13c8ebb0b1217ec426885720da1e6c6198631043e)))) (q (q (ReplayFast.packedGroup 6 0x328c65c858511262f749bc8c55012e176438a854302d2301c048803b13ce327c42280b7197a186c26683e707d244e430a42478e2a1c342a1871b0a8a2db427894c316dd02de38a81f10a86078c2a2935f08fa329c05b8bdd1126328c2418247080a327c3dc84cd02e2115c5b6875309e62dea3dcc47d1959091e23e848318fe04bc09b8247195a1c3438d86b70f71120e9af847d194e1c540b48cad180e04345bb804125921df43cb848308fa1c546568169180e2ddc9af8ca7021a4b243bd880d080a327c5d582cf18d9120e09781370486087205bd35f08fa329c38a81f10e3632b444b8c07016e101464f82d502d2120c18687c323421fdc3c58c2c8ea702f420b85410cc21d4a44bc47d197211f46568b7726be329c086911a88fb02f420b935f0e2a1514201804b25a616541f18407025e04dc9c08451112e02dc01d889b1132330c6798cd100c2175c2be861f0132115c23e8b7091371c5403c8b85199a338c20ccc9308ae10643fa48998e2a02f420b840726be100c969804b0b2a0f8c0979381112e01e444c8c3d04b2332244cc715017a105c203935f08064b4c025859507c604bc9c08897016e00ec09b878b0ff21e0460c48978a8615145f48bf117c22f945be8bde8c6718cc6794895a6be3302449c0bd082e15042a28b9690bb1e4c82c931a8c672fa412c8cd0856b18cc15a471590ba02f420b871503e21c340f1854102de050416b82db0dee14e2448c40b0b52173a447c28904f122362b085ce91032ddc4408cbd183a12749b08ce691032ddc25a849f171a301a434c29f226d217e2368a7890bb07c40f1817490b30c6c5114851a3a60a7c8b7484587860f1464f4825806e0f5c8778824907b01a41164825806e016c1208084901f4dd463d47b98a862aa43dc448398fe07c438d830d18da468424183c88fc716a41ff47d188a24d1a3e6c33711ed1ede999843e8f1713343fd47878a86150463b935b19c51e164c6851b130d198e138829889370c6c57c40bd817a1e1433185170e2a1c348d786f8817b07c40f187b702de1e1c203812f026e090c24d80bd0a821e2a3dcc54312de2a8a3dbc7870f0a145c38a870d17b11ed652284f114951ebe13b844e8f17281c28e8a9e89371e1c3c285170e2a1c3437c878b094e126c16e8c128f171e1c9af87850f161c5438685170df20b74607478b8f0e4d7c42247878e1a1c5428b86f50f0b02f43c3878518c11e1e28c85410a4e14945294785817a15042948a468ef311b459547758a861504084810d0926339a05ec38d01791d762788b94817b198c28b81e303d602f23a6c9e90a4a27e2331c7150cc61c3428b86f90e99198e33183930e9b1504394c7290a4a14645b246738ce628ec28d8a348e532d6c28d8b548ce714742948b648cc7150432bc6570a4e4f8a32bca350a3228c230dc62b0c5a1856653937518d9181e279916c89b71c6438586150c2206b435944cf8ce6136a19cc32119524e8c18687071151071e055816b0c3506b6331865d0259051631685850dc2176432b885f20d21ef443340db803600a445080db028a001c1c6838f07020dd445c88ff11c223744818d0102f61f7c3eb87d511ce06b4014839d0c42532c46c84cf11dd06b620a8423239a23ca0cbc6c9255d002e291800a828b001c1c78007071a0ce40a2801b114105160038375000e0d74014839d042a084400d874d0e52237445c88e904021cb40d6817b0d7e181c3ef87d7185620e40a28669038e065a3a6c01b11c11ca600d88fe8e0b075c0b7406f80e601ba374c5cb0b8a04b2366c1910daa45ac24a83568d87081c8ab81c08d77457453e468b860a1a1a342c0f1005d19ee191922a8ceb080c9e6467186f209a4997812c801705f48cc882125650006000800b026519be14f92e08c9f4c041f7456d8ada16ac2d4864b80ee00ba301c6c90ded17d61c981c8806b00d40424023804630522f8c0231639178601185e08bbb008ca5245c7804653822e0c0230d9915e601194b8831f008c0c7405f8046017a2b9c023243515ae01194848acb008c2e0455b804619d209cc0230271153e01191ee8a43008c2e3451f80464fb227ec02327e5135601193028867008c9e743af80464efa1a2c02324390d060118c168117008c04540e58046039219fc02324ed0cbe01191dc864b008c89742ff804647aa17ec02322ed09b6011826c85ef008c87f42878046435a12bc0232095075e011904883a7008c826402f804600ba096c0230af1043e32b8557101d03f602092a48037001c07e82d9021e001c07e83b7062609dc00d835d042a084410982fd071e0b5c0e98e9b1b863b8c7478e190082469c08585890bb21e443cc879520d21dfc85492b5025a0ab41a0819f03ae252c4b5897883af00a433681d7112e25343c687270c0a21ea0ebc00706ba00a41ce8731075e25ac3eb946f0be9074e08780fd000e0edc17e8375071a0e3c189801b06ba00a417b8325128225a44b6892d1136232c39883af0cda193c32586bf0fb61f5c0e987c90f661f3c08582ff23fa075c12b82870c0a1d743bf92c8864b0bdc00380fd076e0bf41ba838d071e0c4c25c84bf064a194446a894d231624da192c47f12950bde00380fd076e0bf416b838d062609dc00d82110426385c6d28e070bb2469c3c8879520d242a495a9327064a0cbc4a588d3272a) (ReplayFast.packedGroup 6 0x51c2481c985138e4d544f748ff87f216d247bc46d163d1d363a685190a3627ba479c6d3025923be23589de91d349c45f948e788b644ea470cddf0d1e378a46ec53f1606113246ccb950a52292a46bc52514ad235626084bf1fc1234e25b84b909663fa2468c6830cfe04b2467c1d703d523362e088cb831e144a464c5e903e1231e5d18fe482db077c0f6878102d9231605380f4918323044628fc90d263eea462c6910d2e3efa461c207038123067a78f4b0d1e3d1a358c4210e221ac21e3c3c5078e3e8245fc0070e76148437b48bd8b62333a44ec89d1bd922e639c86f6916f079c45ac1df038922ce0dc81b503d522b6245853891571d9c01a48a9857e00ba163c2c70259229e16082e0914b16048e448a382d6058c2c548a182d6058c0f5489f80b61674991489d8d2237c244dc57303d5226608d802e820b041408081ea912f13b4442922909b122560f381ed0251224e39c8881850e1bd23fbc5c10fed21be0eb90ae8a9b15349464861831e144201dc03b0efe1dbc8ce4845a58a0b8a0e6c19f0b120732407c5890b1a39f2406c1d309c9202e01e8112900b1c7438786b2900302b405485408fef17a421f47eb8b82144a10bc5850dbe085ca5a435186a209ba3f2c09907d11f4622b8bec8e47063c21580b0831b06340c4802e836301340af81650b161c8c06b81b1082d1f0e056843c82ab055409447b981ca041a3c7c3a302a207aa3c3d35727791e0609d814301d51dd62bc86a28ed70c8c9dd433985720db419c4753a2b21132391c0db0b16013419780d68e3f0c9438dc0eb05311c56038806d03d518460f390e5206e1844233470d98ae09e236ec58f23091a9e99584948cf319e43594659815607aa073c6bf06c6039a32ac589043101be54a851b1535004e009806e838f004c0e346358026317a319c0130ed518c60098c8a8c37004c36e46178026185a30ac01327b913ae00984ea8273004c09c458b80264e922aac013292115160098634847b004c11e454380264d122a0c013211513de0098c668957004c88c44838026483222dc01324cd1146009920e882f004c8a6429780260a5a1edc01310dd0f5e009914685ef004c83b42b380261a9a13ec01305ed091e009907883ef004c84941f5802641d208bc013022d07c6009872283d7004c0fb41e395522a8a0dfc1fd06be53048be4137840e30e40b8412f863613cc23f40bd88ae017440584728173003c00280b880d7154c20f40138026163c13e806b002606fc05e8bd326ca2fa205ec06b00261c54449812f080a02f46058c0908ae4ac43f2906d186609cc5fd40bd817a105c2a081bb0a721b640098045026e33cc5d990ac826f1c541399361025e10144498013093a091c6718ccd18b2115c2eb809d212104be035878f26c2004c09783d30e2a07d40f881e303d605a48fa8243049a04dc3cf8c84837f2ef4009406b8026010c035810d0956326c1eb406b837e1c5403584050026010c1e983db0b0e44343f2906d08a20acc9af8cc1199a115c2eb841f001e120c5bb8d9c85671144009804307b644343f281bf19b2339c159880e88a3004c02183db221a1fbc3cd81bf112611448d38bf488a3224c009804307b644343f7879b26be469c5f243db837e34149af8ce28567042c0df871500d6101466584570fe21ef48368c9307b6313422882b287b7155c2aa83da88a30ba48d043db883e00241f741bf8026162c02184c107b61fbc3cd8631002501ae22d812f048601ac20a8013008604bc5d287e92152160409b81bf1a0a20041f3c61f216506fe097806b26f2004c0218ba50fd242a42c0845b07ce06fc2dc868f19e642cc62e41bf8026010c0978ba50fce41642c084510b76444c30f862d0f0d01ae0098043025e2e943f390590b0211440358cd70c3e16ec0df813718ea33620dfc12f0486116a035c12f08b606fc121806a837f004c021812f174a1fbc3c087e50fe211446498457037e00041f7448399ee4d7c66e445ba3ea004a1f3c0130952160486e87ef0fd61e0441f80130982010c05e84170a82421422d93f8848f004c1e98881093a225205bcb4f08da276a009c3e7017a105c2418447088218cc1f38715080e004c123849f016e1c54386871b025e1abc3478b6e848f004c1f380bd082e120c2208715080602dc38f870d0a8615146658d0519b2133422b8407025e189c30f8b7880270f9c05e8417090611042238715080602dc27b8ccb1a0a2fd466c8ce7078a115c04c93612676091c60e84070eea201401d812f002601840df44f787ce02dc38a870d0e3613dc9b08407025e1e3c357868f09722dba27bc3e7017a105c2418441088e338c666825917c9120e24183e70e2a101c38680b70e361abc38f8627025e151427b861f1a0a1a3c63e44f789060f9c38a84070e1a02dc38d86af0e3e189c09784030a8a2d9c3478ccb176e33645e5937126d61334673448387ce1c54203812f08a21c7c3868627080602dc2a0854509ee33dc6618cdd19e60f14315861f176e33449bc843718ba174424143e787ce32b2241c659109a448a1f4d1a7007a4aea1f3c0b7110232f430d87150e1a150c38d83e7025e1abc2bf868f0caa21840489059207a11c43e843e78e2a10141f383e888fb168c3c643e9816e220465e87150e1a1c6c63f86b30d262dba1f3c0b7197a327c440824708ae)) (q (ReplayFast.packedGroup 6 0x189a55fcabf134d2d8e510847112f91de63bc89c693fb27f44f2c46b08e22792586cb0d23be2d8a357c6af0aaa1ba266bc58d2049334ea23944a99a31fc45ba4b1586ca2c52667c2431f8116b62d68626999b090c7624ccb896a127c7ca4cc9823e09b2662cf2b1fae3f3c1148f089987288c5164cc19222087a65ed02d08c932ee0be84fa9973537c29c4cad87ea10940964c3d83ca30f2648c18f0a292fd62e0851094ab29549494b838e32247a4fec9fd08da2e0a08fc11f17e91ae6648856f0d7132a62f285e9056608c25d5c73d175523262f288c88eb71d6c21f482b891620aa653caa108e2266a5a6c441209d276628084928c2f438c4ec846d16990a5e30b923f052d24262a189089917118c230926103be07b49d849dba372276a488c04519150e8e1d18910994737dc0ce8e6c993f14c40e44c9b86964c2416447538ace157c2b78752992f1a0c8eb40bb8dca068c05d4c8f9fc639bc260901a991700f40208daa990f1c4438386ae98ff31fc9704c85a05a537c9704c7fa9be4222446c569111931ee251900a954b29ec5528365140d29364ea847116ad28a696e8f96943f287c5268361145131de23f89c698eb07840e04c71a5ba3f8251fca3f08da2622636d2d7152e11c496b4bff8cce4adc5ff4c678682119a630ca8b08e2265a62fc7110e2616d262ec46b145d316618d89e298ab44fc58585b9164931365de8fe2987b07740e0423da3b208f21f3c57d07cd23b60ef88ec80bf001c02f4139840e04e25eac70917a9235625c88d4985b1624955469d8e621a722f8cc2d0be129d63678a74953b07fc878476b82a21daa303c72f0c0d190e2228a9c869f190c1a74c37854a036a616c29d01b530ae28084410abe10f40128561092d0f5e11083d68a4716c40f843d183f60f421e0c523078130862ec8cec983b06248d64c17824a5262408c36310210d1610a83448117001c045433fa7320cfa26ac00709a9305647b89c295bb2ae453b822315b9304e7888ff11da2178c7ff4c0f964e2ca43288b20976303d40f542c783120b1a493c4af124d2b865a3846d13a9008e2f687c30045234e57088d317612ce6103916710dd2b867f08fe7097e394a496c2a501b624b224dc49b15c20c6459c4ab7956e2c9a0e3c0a7038d302e191908e924f12d4493495b92b611325ecc63b17b1302619182e084af0c349cc8256926b24d41088308980f450428a454fa732153a5ffc67d09c529965518a6514f52fee1c78420858f001c163835897eb048c0f54a7585820d52089c113242a42ea1d8d25d0761039600380e4942b28b418c8a1494d704ec0b84a0382a6494c38e89da9403280c5004a0d94d6297418b8a72940751241b2835f14e928065068a0114052fce15f8352858f09a4163835697e315bc2f5893f03e12fb6970856322b12fa60e984e697a72f4c892492d85fa24b25f2c5c123d115962b2916497c302ac13744f58cd613d25efcbc9192e340a4a9c45b0c65112e22585250a4e28ea3aac75503e10de639d83790d96459437c82cf12a6450a5eec73b0df12f6631c812897ab084438888d105ed2f4e3888754979f1c5486a4bcb8c720b925e1c5c902592ede5de8f9697670504a634bad8d9645925d5c6c903e12e9638986f8972f508c1278cf0972b4b746b14b8da62e42ca5c2c24b047e34ba5becb7d049a092c6b74b7d9e96093c6a84a6994d2093411f8eb896f334741208e0a92471c444914b7782862dbe09d802e96cb255411f8b6487ab161c1ea85f68f8b1f1442b485590aa1fb49584b6592aa09045d64b5ba1ea354a58ecf7f049e356257cc55d20d52b9e95e821e9553092c11f8d32953f45ac24a891c87af25541eb4a9592be05ba53ec5c1095529e67689013113e3f82534ce9d04863d2a1fcc3f907f62332531d279140d294e24a8888869f0d3c09182c88f87063c3e147bb81c61eea525cd5b049e3e12523c223190d291615c890a946b149c2928a0c93cf1cc49f049df8a8a199a4edc4eb292604b247fcddd07923732340c68111fd261e74f82431eb125e6126823f1dc125de74282431e1525d6531831714f1055615d815492e71cec3138713281525b650589ff062e280a4b4c70f0e42189a4b0c51914a5257e039815307fd22963849352913f01142ce824311490926124889e92bb15742b4866692b710fc284845292af02b40c7843e91e723cc28f4953832214da4a6c3fb005d252e7568f671ede178e2f1809d08ae4c54649494783ae00bc08b8170928b0e8c09688d109064e6a404c24b1b2911ce22b933b101211ca4a1c21302c2045c02881eb00ee02ac017494194d22a0c18b8ab2927f169c343493d8a8a120c172493b8c860b8249bcabb24162caa49ac8d1061924ce46891e4926307b40ef8170925f2b9c23689ae847b083c1cf90a3223a08f2496c5ef02591236647848d20a524ae36986cf0dd124a627b90d291e701340b9435b86b61b3c479492791a639da11ec5ab0479241e38c870b0d6507de1d081f103ee241a492c71d03de13a2491c5ef0af12486367835a923f1c442f788d0923b1b5494d491b8aaa44ea48cc4270f41245e6fc86911bf9078e4b781e2922b1c5411a4913a6961242488c8d103e1243e39c8542921b053c03b485f90be2652485c32323c924261eb823a920f1b3c09647558eaa1a04096490583ae) (q (ReplayFast.packedGroup 6 0x13b45bd4485a07a0f5627984ed13e506a674881a902e5085e74b81730b8617243118625053e0a9406d840b089a1124949827704e603542a781f70276186c6c1848505c100e60b985cd0b920a8c2db8039042e46a4152840b151a29dc4cb8731216a1f6c436846d150a0fcc544866b09e21a8210bc21700723a5c0b985cd0b92188c31282a501b618741ea840109fe13ac0f143d587aa00e40b985cd0816114c06980c71d02078c15280db07f62dba1eac2170882102c01c8e9702e644742e185cd0b920a7c30e814110aa3b6c0f180950c95085e01c8e910c461e8410b82a5198d085e01c8e971d2205cc2e685c90c46189414f82a501b6187410b853b080201441ea453b8b8617243118625054a036c226827704e634f42909165090b151449643d589fe078c0d4cb3b1a2d00e60b985c30b9a17243118625053e18740d48039090a36e48d4840b25260f52275c15314064cc42758429229d1216748861d053e189431185c90b9a170c0d480390a7610048958e9702e6447415280db027613fc3ad86230c4a04ec48d829f10aa110c13c82d105ba2d1489b82e90a8e3d8c7ba8f891e3e1334679848495cb2e0423684f116d91d6e5019331085210b43ad485584e22fb229dc40b08a64a4c13983d48073187431286230b92170c0d4911d054a036c3f582171cee3a443d0840b12be05d41038e9702e604ec31986571f0e3d5c6ad8f7d1ed63dd401c849d1905085e2e1911d054a036c2e487eb1d2e3a440b986230c4a0a8c14f861d089e1124069827704e60354063840109fe0a9406d81d703ee187409d82f1005e01dc89b8945123e4e6c1ed82d50a76085c7a6453b943e33cc4b08f88842f3d147a482171e9d06a60b985c30b9a17243118625053e0a9430e853b0c8606a49658db908163b6c9498b5b10aa509413c8b050db206f461085d916ca2b949f58e0e835305cc152853b0c8644742e185c90c46189414f80db0c3a1104205929316b606a4a12803f0b0e44343f490a90bee42cc2e88b05025a09c4228866e8c97170c2e685c90c46189415280db028604ec4a68d830ea914ee7488173223a170c2e48623053e1e8432592cb0816257c9498175040e14ea47fc537123623c229dd2cb054a036c30e88550db22f9429d464b8c463a443d08173223a170c2e685c90c4a0a7c15280db0c3a321c200839509fe192c1748095128a40e42b791411b0617bc6fb82710db245945fb82d511fd360e2e185c9054a036c2908d818b8214e25fbcd5f1bca3de47b78f6701f62fda47fc5f9109a215c3de879b234e23fa325c17300a2100474b8e91223a170c2e685c90c46189414f82a501b608dc68b813b0c9609c45f8812d09061514170464b816210cc3254d1782a6280c929933100ee248c08e826b005d321e205844d2526321c36c8854817b02f484c8d94817b42646fd90031a2e3fcc07d80bc9a2336546c48d911b2e085e2528216901320241258d811a2211cc6c14db9a2b219bc81692e3090633f227fcd591f023d846dc8f7d09fe409c6ef80fb01763d1c1388ef10b1208962ec822489ff3df47c0844f1ed209dc13984571e8e3bc437284ff186536e622384411bbe36e47b444af8b1242ca039c91f061e07b40398e9487ab50946ee8b0516b621542ec83d50db212bc25a8b651f113b7613c835d10bd153e0698273018e111448f854e9db73d546ac8f8118423bc2740d1f51ea934f6151827704e6035422281f7140247d47a141f7854a036c1d081f70e2224b4241835490ab50945ad88550bf125362b7842d129a3a22582ce81048234f2511ca2316092d965b289de990f09cc222942516ca37745ad942b07aa12d44ef8c869b57007c6d54ed39eda1a3c7b84ecf8bd61b5a5e7c3d7179d138627088e69d97083c28f4eb38b2a4ada757c15318de524c11d4e9d842634ac0d64e9783c207bc0ba4e958f421f8a748c1df22e53a26096893f1191238e47189a290bf457442f4e8787f601da741c5c10c65399e7338d0a9cef46a40b94e69847e34c2733c24f1bc539568f38a9c9ca34b747aa4d399a7238b425c8f5c9c1f50941ea8b5a9bef4bbc2274df389ee04b26eecaa927e9371e2c9916e998718646e34b1d963a09346614dc781e60a626e1d32b03da43ac341830e9b8348140964a7d8c46189415280db0c66137c53e4db981f611ca6d5c01d03261c5269ac547049608fc69a4131833a04c269cc4b5096e38ea699c5910b9d34b63748d2b8bce17ac1234d138d4e4b125fdcc6f17f534260f382989a0b047c1644d03a526102a5a2c54716890fe61fc914e99ff4b542744cf3896251e2470c8e11bcd330e1258d92990f50446b04bfba08a4b54a3e44e3a102411427184e50b624b525a2cd5b04823aa259dc095046a4a4c11b815b29252ca61a08460963311c44d14b0f9402288467985b916092586293852512c12c166618b0506c62d121e7c661190e2fea1e6d02b079e12cc1e644a39ca6398c2518e6c924f249c4694b01894e3f5a51dcb0f16520d7c51d4a1f9632287c5808b3a99fb247413894de99ef4f0c9624cf3940228842dc8a2299e33ef430f8fba99a73ebc3f28dec90373b3c669881a96332c6450f4ced8a4250e2673c5830486338e2ce8cb499c3090c10c4cdf99be403c2508e7a99bf127c25c8e6699bb127c25c8e0e9037206c7674cd9875e) (ReplayFast.packedGroup 6 0xa9a6e0c08f1b7302340174b6d8e122db2448c891082536865de8f429af3080c9c34b45968a35e26cbced31ed1363e7c48f7d0d1e3e126c5c0eb054d270618d8319135925f69e8897d13820d7c4c645e39f4a3eb477e85e31d6d03c6232929301e136261a087a09b0b128425c8fb69b0740bc0174d4b9cda405c25690089a7b0a4c11a4d35823a203262fcc5f025934c60f3846712ad348e3428466923300bc3428918938b27144e645dd8d0a17742314d1981b632342ee43b987721d1268bcfcd0ff63b1a2bcc57924a5322e9708c8a99db24ac1ab48b59b2e12a46c4461188ce184445a4b1199da075c03d4ae595ca00ba531c47108da2c4251aca3514c5236655985291415235e46c852711ad332e248888888d3332c2344d11892a2f4c1724cff96b213c45a94cf38186033c676c207065e1c12078c46308c203c4a024cd9a2824d742b487ea97631c541818bb0998b079c0ef81c08eab449438e8754995736841208ee08d17093c1218d3a89c7138c3454b63848634624e2c46b08e227122b6cb6313f90d4e1a981e50ad91a160768684990f3ac41208d6299071c2c2da498394524b7466241b788d6260a0d9c1b7036607aa63dcd4904823a4a638cd31048635ea634c9c713de0d944c241d38162074a623c2411a8130861b0896a97ef0b943c3888897db1a3c6174be58d9232625edc71b054d2f4e2aa9140951f362c6a58d6d1a8608a46c24959940a14ac54742ed92b20bb25a2cd8f1aea12946bf495992b22f4c25d8b4497a7256463d8fe697a30a64153475582a6139c38487548c834d5c9de864085db32ac1768fe9093a4032320c35506a6190499c434fa5e60d3a38fc2bf0e3d2f2e6bf82411d8d1d5638887190ea90d3e11b8915069e0f5a5b7ce8f04863c5a5b6c7110e321c743aa4b65a4c241146614b45894a3f5a3c3c78725891d763ae8b88892f4ef45e58496961346848228408931726fc1af898a960b0ae4522871106a927ce4f985f695532aa43614a6586da04d250cc5d70bd128562e0851492db28544b6449b8936299250aca1506360c5450c497594ee2a3c5028a8706ca460a228c9751531085e34986971c050346228821701a12b960eb8076956f2344847456d97a20d4c0f3856c9553033c06181d722892166293847e8cb321644a640a7814e1962542c16d053103462288dc0818b034406281d68dc74d047c786e31f0d0d361a68ece927724ec0d44a7d8bb217a2260cd230982365a53dc99518d22692513c99512f60d944d24a038c1a528a4f9d0ab07b125c615280db0e7633624a6c46d144d251623f8a7a91534e3c45483549243079448fc1e700ed246e7ac824f1aa523fe14f929290bf0b249628bda807300e420948098b16035a3c7c2a501b60a1ca1c475b815203d23a6ca3116420d7c584464b8f3e522a2f4c589188e087a2e9d06b003218ca2a7c54529a513ae7df8f9709523eca1eac269278502f605e80d68763287c2798a22842f09a409641a985c24bdc17340bd814a09ac2f7407398de33fa037c5d3076100e63118625053e0a942e485c302e600e42ed807300de36e44b891a908164a4c2e682a315da45d4168827880df01cc15185cd0072176c0b98e971d2244742e185c90c46189414f82a501b602f42008443225613ac42a81a903c6085c4a2842904f20d741c7885f00de11b43a64217853e2154311862505460a9406d8e8912da120c362892112822804294885e83530a9406d86250c4617240b98e9700e602f420084eb1d2244ac22184410b9a00e488e85c3053e187409d8855123614ec13c82dd0c9502f603985cd0072176c74b8173223a170c2e4829f08164a4c05e88550352078c311862505460a7c15280db042e25148ba85e905a20ae416a8a2922ca280210bc1e30c46189415182a501b63a244b684830a8a1b14170894104ee46bc29491551db906a614f81731d2e00e4039840b017a4a4c2ed911d15520a7c2e485c310aa173415182a50352114c13c82d1071e45d429c849b084607de27f83d48353111469a40bd8b8617342e486230c4a0a9406d8095028604ec4a68a7d17a501ce0b985c9017a46a42e485cd0b8600e405e81a90c463a443d082a30bb63a5c0b9911d0c4a0a7c15280db08164a4c3f1801f15da251403987510bd6301c47f865718e22adc0f1831b016d06a6151829f012a2bb205ec5cd0bb605cc2e185c90c46189414f82a501b6085c2a780bd0802014422781a904ee09cc06381e3054a036c0eb86250c4607dc88e87eb1d2e3a440b982a3053e187409d82f1005e01dc89b8945123e17449cd83db05aa28046888cf51f79176e0a08172817b172410b8173072a153c15280db053e1894311840100a206a474b911d1b0617340f185c30b92188c31282a501b6187409d891b1bee1b1409685d10179153e15280db053e189431185c9042e10040b9805103523a443d08039223a170c2e6861d0bb61fac227827704e6153c55482f1226e247c9cd82d50c97092c68845db854a036c14f86250c46172410b840102e601440d483d300723a5c748911d072a192c28b86230f4204ac2e68625054616dc15280db0c3a04ec0a0891b1b0637dc2558ced0d8a19a4324893f0f1e07e4404846d0eb62ccc5c087370bb51d6e18d86990ef1192e31187a10b9a153e152853b890a13fe2368ae509e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ac210408b8b26182420381b90716026c1c9840104f2022c153826504c6498433d86c28d3f1bbc37585451be519ee2c986090726001c8d480510a66431c227877521124864672408b811606f429992ca8373164c3048393037209e2304c0d5019e41aa0dcc09b080e0e4c13993110372092496588c483730b6c0e486ef0dd624a204dc393000e1cec29086f922ca254c04d92d3080e231204dc1b9007206e42e68393000e14842e185c90ed618242b789530e76026c191869f03e106e633d829f03711dae1c980070d8a04b233dc9530e760e4c00385210df2459433d92d308023b9233dc3930e760a8c9e988cf000e14848b286f90a2e254c14f867b0c1a173404d84ab0a8a1dac34fd4e7127d19ee32485cd054a16dc03c84052256329406c81e703be07cc6628415291e12ac05986690cf624c4189869e8ee71cc434d469f8d3e1dcc3bb82508ee729dc3b989968d3f1e9c3d287d510e22c3434f869b0e622b4a3bbcadd1dd61dce10080ff0ee61ddc40f87dd189e2c324a9c73b0726001c46785210df245942e493d3235206ec13c8623053e40b44a981b9080a1182467c533119d260e9a88cca82ab1a1c248815492a70b6c01c48cf8726001c1d7c73b075d06e639d8393000e06e41d7c5210df106e61c982a50e764f4c00383af119e101c0a0809b0372177a467c407080a0cc419182070282058c8b38065119e026e0f4809b0166230a467c631040e22cc4a982792662295c13741d5976224520dcc2a5037206d406780c30072019446741ab83aa03e40d544e189c207aa472d4630e9122e6a2d824d1db11f8e3f184128fcb136c23347b98ad622e212fc5d904bd1c5696e8f5687530ea468046a78e162e92090d13b228204840b84603806e4a1229ec6a70f0d0d3629981c880cb019407a433b83ce3c0a182c305046d0a4e14981ea86131c5445e42ff88fe29fa124c5330df508a63848b1a841b08349378ca2841b390c6f4819f1f71082622386fa837b082447241af8c3e0922083d0190fca37e2080c483069a07c2060c26b04f1024604880c081cb06f407281b2818303040a080c1019603041068107071a3312060c091041a03040f781f301ee041c13b938b0e1e1c5c37b8e97001a0cc44aa83a1073e0ec45d793ef1939030614e80c10202101c106833b02ea03040808593080e083419d816f235203347a24101812204020d3c14d14d5040610681010662030420582a51a0608340d7888d04620cec0b7813b05ae0b340a187b9019a09cc17f807b07f610ec8a082a518fa260c78892a88233294c17141058612325c8f240c1812208340608101867605d2060c20d08261044150829d25260cec0b7812b1ee202cc08280cd018209dc0808273023246a48d18007066215ec2af856105fe0b3402a807b07f610ec47381a7032245e429e8c1d0cae50520d3c179054a03dc0c981a7183a0c749fb8b0f0e9e361c6a682291b19069e18982a50df6180c28b8725183a2e5c9d381a714e93dc6209820d067605bc7a2c05102760b5c00387b8867705340a7833b27b11f963f290009af7127c6ba41a783fa069c91083b4968b092c5a24c1d854a507a2f5c6cd25c10ee637883b886a30afc60e42f3849a092c6bd40ab81560bcc2f5835091e3122c4784f27892a0b8a282c505089105de2c781769a7b084403a802e98bb4d5c415853896971bec8bc93fe949734f45254b1f8d924d2a21ac4350a6d29d662e92a88f6f41bc53a450b847e3b0a005cb4b163e002c5a84125824a02b428587b697072e0c4854f1f9f0a38dc0cf8de29db33b64a2d433b86760bfa78bc69727413c46278937a99af3c447dc8f37202a40242ec87cc94eb29d40964cd58436335466b4c5f8e2e1bda3e0c00706ae1f0462f4ed9847e3b624d8c66d13613c0e0f681290d09247e28a891f1921340e8ec8d02952b2a542054f018a4251a277ec62511913bee23f89c29dd726bc11189a68d03182c3404ee5998a44aa598c3f3165127164e2847116612a6e2368a9a931b290c236898c9dbb050429f4edb93fa194424c40b1a23a3a440584ed3811a1c12163c025058e09ba767c65d0dd1320e3848c829d6f257495b8a149d2b08048d980fe9013059c026816102822022291c2370b5e445429148c5a242230a149c29311891f8e3f1840a9b3b34741278e46999f333c75b44ad9f7e3ecc2568e428f03077c0f6878102e13666510847112f9360e51f8c6c9427284c1734d3d849609346cc4d19942a14e244ac299112a1c6a67dc3f518cd33860548c66993708742c19208858b0b146c145bf8b064bf42df4c07989634625f8c58319c12f160558c9a975701b469e43d58da60f525cdc39f175520ae1b98bc482af055c4154899842a22624b1c0db054a258a4a1c169128524162bb890495af1704603448d8ac21232327c3c50c9d248e38c892294af179c5f84961896e3672338ccfb0ce10f060fe83c091d30c4c47448ef92c24d6224cc49908e223ba528c619147f0fdc48c49ab9736295c28d8a5087ef0fdc691471f95ae11c44d541d383ca07b40e941b7947e11c40db41a19d1e068c0d08da6836f06dc51f42c185821c7a749cd3718d92e6e294851d17353a3e7158f49033e3752744d0311eb9383e0698052997b32f46614dfba76e270a33fc5690cfe4e6a6fbc08d00bd04e60af808d0272) (ReplayFast.packedGroup 6 0x90477141bd879e18dc1af8091138606f42388b0a837b07340de8a3b06ba45940de8a3b06ba001c78041cd879e18dc1af80911386073489f874d0e961d8c3af8607053e19a4381882915724914605476396160f3c31b835f012211c44e1474b8e96073489f8a170cda1d7e0de8a3b0e9a19241e781cd227e41542db89708e970f3c0e6913f142e19b43a6864918aa415231bc6371616024423889b88d631cc418d92808c6f1d2c2db835d037a28ec358913f079e2bf40fe88bf164a192418d863727951d2e0de897114751ac619885650d6119ee330867b0d610f3e1e7809113010f3e5128201037a28ec1ae8007079e25c45928565227e1cc418d83b50fb621b478085b706ba4594324869b0cd219b456a84aa8acb001c3308564879f0e5458541b983720f3a31bc4f30e990e560488471130107360de8a3b0cc20d7433d83ce837b06f450d8a24837b0d944f841afa24e30144844083816e305418d8cc680b7162441b4035806a3cfc0d78e9b0486167402d8d4f13ea3d043c99059213d016e7a0805b006a3cfc01e8dd3008238a40228f2f012231e40d884431e6641742018f3080b700d479f81af1d36090c2ce8583196a00d479f861f1e8100d601a81bd1e6100d60d78e9b0ed6353c02d8241006e07347978593006a020c3af874b0fe21e4c6498f33204e3d048798dd2806b07347978593006a1dac6a780fb1ba60e5479d81af1d36090401b8f410b1209cc13b821b1dd23ca43ca85d90dca42a42fd41cd8ed61dd46a741bd835e3a6c3b58d4f048210048fa8f2e806b38a401a81bd1a9e101c79784b71e7106f60d78e9b0482016c3b18637035e3a6c02d82411c52073479987771e76111c0de8dd28eef38a401a84b31e7107360d78e9b0482110c0e64637806a38a431b8f330eea3cbc2c9906b002e006479c84b309423cec35c8f348eeb06bca4e8e9a8c6f06bc74d805b048218dc3b1cf2f0b1e32ca31bc1af1d36016c1208e2908023cc464988ab0ff106f607d81bc839b11046e98f411e7603ec0e64035806a18dc6a7876308023cba3b1c1af104a3a6a31bc405006906f60208763101500d65de8f2f037a3cc42038d4f035e3a6c0308e29006a1d2c3c986370b123d0231bd0e71c5106f60d78e9b0482101c6a741af8eee18dc79f81bd053e0a747a087751a9e06bc6e982771e52162442d8f2f0b26371c20092610cf6421c79d86e513f91dde7a087751a9e00dc2c48c288eeb18dc79f876b9e82101c12a8f2e835f18dc0d78f3e8c6f3d0431b8d4f037a0a24774827b13ea1e44834824f0b06176412e80090c0518de7a081bd05123ba413d863708e62f8c6e94637837a0a2413d81691dd211cc6e9863184ee0b92239ccbf20d221341f341bd837a3cfc9498f3108e6353c8eb92990b62242a308c58310ba439a239c5830417093c97241bd837a374c2d5823704ee30220ded1d91a9e06be7a08589037a474c0d780551e46092c3ce41bd9e8209ec14487691dd106be0488f410b1206f40d783b704e20a9c774861d17f242ca0d7c0b304f24a4c79891d3003e00540488f41042207a4153861d035e31fc07d84731e6507a62d58327046d06f68e9801f002a4a4c2d582370422026404b8f331dd209c463f81af03770c9c15341af8c46348a0c2c0fb035d04e62c389f281cb1b1c8f8409b813603942ca860881cb039404d85950726001c1a681c9198a30f48358279002e012c61181390c620e4c0de81e903921bbc13c8185069a01ec00381b30bfe185a0d9c3252755061631d854524b60a349d541398b2a1e842328341275618ec92d40e58136165403d8393000e468c02880d50a664f1c90b903320760b5492d844f04f217b405792e10512039420181391622422209cd1a30a66339431b91632431039623385b5211218dc8ac409b87261bec86381392352157c028809b04f2503c03d85ff036607b40f9903f24b6046c072818483670e4c37d90c7027246a42ae809b04f2308ca07807b0f4206cc0af895f082106ce37d81b3206a317a09cc393281e026c8638279198a1bec611807b0f4217fc065c0910c2d026e1c986fb0376431c065807b12e6503c86486090abe432c30b808b88c21e8420191da80f705041c9807b019e04e4061800701161aac437408b8726026c045807b019604e49948591000e08c49cb916f0d3e082c448443b8c2210ea105c0cf0726001c10581c5011a15ca105c0cb03be082c361c27317a104e61c9809b00f6032c06786fb0376001c06181d70cf6035486482312196503ca728405027115ae38489488273118430b407b812201ec1c981390b221bec13c855f0136001c9948185036615ac131813f03ad15ae03d83930272164437d809b2652157c13c818503660a9c0b0838a830b0a2c3b5407b872601ec103808f1bed01ee1c981390abe30f413c855d0116014c4618185000e076c2b98be1051201ec54a41398ad61b0c0b4809b0d8615ac0488393000e0e2c09c46c381361b0c2e785a90116102a3b5d03f10560a9a361c09b01224ca41c980070f720e4c13c80070cb634b233dc0070f7115ae1c981c903d230f46628c9f069a022c04d8007084219ec2e7916f0ad616a402980770ae6230a33dc393013607240f4842106620b9a2b5c4050122173c44685a7130629320f4c1e918e9108637786eb0cc213dc2e741b9800e)) (q (ReplayFast.packedGroup 6 0x1a3c5b346b9985641ac00b80190d711c8e2c4821e8db70dd43b64027804e1c8a246c56f09191696003875e87ef179c2d241b3842606ca184c71d0611008601083f6836301240d8455980da1b6a1b9c3730ab106260c48bf28d03170c34047ed82462f123e8c205012235e23c6c3a51991008e10980228bbb059c4a142c1842a0b0227fc0470bb9138e2d884e281ef03dc27f40d1800e03423b6c00711511c8e00e87228aef24944ed448d8aee12321fbc01507ed1cfe9f588b489470f342514717a996490c2128b6d0b92229236ac1910daa4f0a37ec12d085224b221ec6490f1d10de21e8ce1086d1abe2528d208ce72e14a1941a183423a3c6f0819d1c6916b639f85ac8b3b19cc45c448785462bb214ac0bf1a9508b68938c050bdd075619182e282b31c5c0ac81d5101634a42008e5f00ba203c301415983aa202c694829503aa202c0ac420b806e086c3b0879108de33420eac1d51b6639ec1168d290b06100c0488e5f1ce639f41e48e61088609cc71185830c3e082c859884f0fe6115430b43c98c3e115c85c87f3109d075673d822d1a5239f430f85830806397c0ea8e72845b08b473e4099813200cc07d806b24a909163b68849048908b673d822d1b660d6e12789f506531e4c82c86fc845b08b42ce8e7a860b01e40b9422d9cf609cc73e8e230bb2093c67a420b845a39f41058d29054a18741828e23065236cc019880f04361e643ca876f2152452c07d81950bf21b641518271144e392a194c825060b39f42ec822d041634a430e8cf4845b082c694822d052b092c71d422d845a39ec10581599a5205641208e18845b082c1278d28841702344058e7b0b0618741168e5f041639f473982951b6607560ea87f310e10a561168e5f10160a7c73e8e7b04e6388c2ec9319049a090c71d8e19064608d2116c4031cb647d44058e7b048623fc70c420b90160f94204415982b20a7c11641599cfa16ac11b8301006a474c00e83291c960c1414a820b02b20cdc2af826f1c450c162d58237060200d417491d3003e0c14108880b1a52306c3118625095600dc2c4821f0f221e643de87ed079244347358e5b0b263a0a194c80b1a5209dc1388db31732388a116cc1b05220a247118295066a08b401a83371c9639f413d880b1a5209dc3b48db2852b39f43c691d3003a0564105855f04de388c44886af1b65082e0ac880f101634a48e980552526397c2d582370b9e0ca415380f70eae202c694820b1b660a543e88e2325c239820acc80f101634a42d582370602474c02a92931cbe084445587131166173c0ac82a701ee1d5c105848706b609c467648b39cbe164c40591bd1a5122ae4058d292526397c60d88ab0b2646f2455c5ab0422173c49582b29123202c8948d288f1b0a24711827b101634a401b8e7d101e176410f910304b508b6180822d2292007c30d86ad0c4a45ba14ac80b173234a2149cefd1951075601e84571cc211541e283e5183616dc2cd92070c3e1ddc208824d00363864048804b1c7601a4438905902d6058c2dd86950d1a0a4c891884d20d21e340ea8e23197e4ad436087ba83ab01a40b581c7052a0a242f68d3103a90a4e60d85d10bb2255c1498e2290e300f43c9821e8fe7166c3f9905907da13c42dd47d18bae1f44694880b1cf6051c89147d1807a03ec3e8420b901e00dc1398e23043e39f4407820b1cf61e643ca90a90ede1e4483682411c32306c129910b1b6642cc30e86af19524c84730485d8496180a3e6c593210d1abe3578dc70e2d1abe2d58c2704221ba435685cb0ab6388c60d82910d5e120c73580351cfa203c2ec87cd04ee392a37ec5830c3e1bf45a4482584e6388a405c4070e2f4b7472d459d8c3e39f21f7c59d193501c61108955189601b403888b280d741b43f8805d08ae01ac1f744a992963bda1cfc39f1d123e221cfc39f1eea12a47ab439fa06212947a940e58c2603920f9c35f12d90126024807f874a0e7c061404992d2012415284070b26036c4aa822103de07cc200807716ee031c8d44049809209dc00680b3002201fc0bb82e1008a30a40b4910d17bd0126048804912aa088439081f30e1e0e7c31386c28093024438b8405124a0b6c13b80488e2f0b6c74b40c381220a9a024c39f074a0a9c90c80070e2e1c7402680c302760034024801d018e029483d8c9112aa078c29b8657047e3222024c007009236e2061c0070186023419746e38dc63d3c7a486df1e99201604880db19e51fe604894cc8fbb0cc40624383840e024406d88c324d237048904181840e024406d81c5039244840508181008e36e2062c09101b6081c0b88173011e075c8b3820702e205cc1c186b5180a325404880db011e075c0f68387018609c43fc84331612031482747b981b6360c630438387061aac3dc838d0bbd1ee604880db040e0e0c355817102e6023c06181d687072ecc3dc8207192a46843ee809101b62014103808d011e251c48383830ff30244153826305311f7604880db011e02342b9820702c64ca40f547b9866224c2062c09101b603142208c388f4f09cc1ac47a5849a261a2d2c28d0b491e766238e848eef090c8af47758bb24274859476b8c3e3d623b1c03d185d1d7e0c691328e9b08ec2b48d04886b10b421a474ba65e2342381c2bd0cfd18de004805504ba09ec86a43cf8e221c241eb8304839b) (q (ReplayFast.packedGroup 6 0x1dc425d8e6c829305241cd882d105220743ac937f099d28762c885450259286e0818c06942f311499d49f3870e0a9a182c1b1019e0c124d7c09101b626a6047808d065e21ba49bc9af08e22baa494c28925c112b605c8d850959230e10086b090eb005400e8ed290d7081c04880db22ce1c121c1c04116c1060e4618183070507061c69166827f024406d813f02be1c3a0a7c14129ca053c8908207071a20140e044fd808e23ca0f7c86b03de02444d488fd08da2b1a0f7c86b03de2b0427e8091216a1f7c4188a59135208044358acf005211b4563860d0e2e2b2433584f111661ac428b85b70c4e17fc9248ad10a362b2a27ec86b03de13f45674671871e1d445828671148921ae566809108e226a2363c8010bc113f618d8a5886e700bc2458860869b1aac2c9840107c219242db834d0a2e14cc379852d08821bac377800709ee24a4652865f09fa04b4496837303e11a8e4c2846d14790dce3348253054a001c18982a3053e09a413586c706e6219c3518a2c90cf1f4434c46c786e64154363480d8e62534443346c7800e1a8c5bf89ce8d4711fc85a81f713f61f7c40687d508ea1bfc589846d137d0dce5c0872f0d3621ac43a87b30fc242d449b434d8b2610041f0840705b2485c003844f0d561a9c16d8279015e1a8c1a6865f052604b42e183730122476c89082a719f6106c3638485118a341c4e2849914c6278c07d835f13ce12cc05c46c7841a27ca1b9c29b276a0dcc36349f38122476c46246ed8b12470c10d46c78d8e1bb490944a5894a02fc7328158930f087466a46afa22e05643578d24894b02fc6a58159094a398a3d2c60d19f10bd64ef82f48a17261c3d2850a93e308fc1268ede93bf08fc1268dbe93b736941218db08607192437d400d801a0c0a450c00d1141270e0068d048e9b00343a64293801a0a4a451c00d11452006006880089c3003427040a7801a029a34fc00d0d3d10860068420835f00340d745d3801a174a404c00d1011040600681008a47003429149b9801a2f4a4c1c00d1a2124a600689288a9f00342a74969801a2f3a4aac00d1b55254e0068e9c92970034695411f801a047a4a4c00d1951239e00688e69193003446445dd801a17724a3c00d13bd24f6006893c928700344a34915801a2452009c00d0025071e00681c68c6b003431a4633801a18ca30dc00d0c35185600686148b1700342c54555801a15522a2c00d0a8924960068bfc921300348304541801a150227bc00d09ed12ae00684aa89070034241445b801a116a20bc00d082d0f6e00683da85670034159427d801a09f2123c00d048d07d600681f4822f003408b41f1801a07c20f5c00d03d523be148944c91ab0a7c8ec48d18a72111464844bd91de14742938529171d12ee25e84ba84df0034053826e9137302c576485d801a228c9e247a98122270a38ec65f0cca04b2387c00d040e226a314c9ed08e22e422b9ccad1b110c1604880db16710ade25a84b702b1082e31593010f1504462b98110819b081c02f40b9819a38f405c8e430416111c2a38e4484171c3c72380cd1c7a02e415b820b1c92390407884011c7e115c2c4809104e63874619906d0c2e213461242b78e1e391c0668e3d0172164c813420b8e1e391c0668e3d017239242c48e0b080e34745bc84011c7e09cc70e85d9041633d205cc70f1c8e033471e8da90172101c68e40b99c92469c03c8e49007a033471e870f1c8e164c2c487910f321ef43b780fb25be1ea488580b91c82002470e875716f20c142d5828922b244dc970862905d20c0419a82b71c491c3e38e8d1d13ea16dc38e8d9d1c92187c2c487950f2642a482c90b3214216f4387471d819a38f4724885d11a211042238e411b5242e4426906d08061c7499d48d19c8a151c721485d819a38f42018e431c92187c0668e3d0096162471f859b10ba16ec347889fa09e056242ece490c3e162442390a910ba42cc70e485d819a38f4025885d0486382c1448af923ad2176724915f04e636a2367c61f113d0b1e003812d04de1b3c16344bb89760562066c2551c9103262c980c9019a41aa390c59320d51c7622b8e3e8e1f382c71f94b71c390e9614891d283df0a8c55d41e1809e01fe04880d680931a440ac40118dbe30fa006c00d009200440f781e1259e234202dc0910d8500360068bef00fe016c4aa400d80fe01e400693108743162442e400d80fe03ec03f807921be00440f787210e1e1c7431384010b9a0034274848480ff0044390870f00fe1004201931280ff004403f88d5174101fe390801107421c3c1d2890925c22494203862700fd24964aa8bb5177210645e44909921207bc0f08e9702de0b5c13c49098022235620388d192d201fa35cc4410d711d8e347876280234b7400848cf8bb204e2462c467036d0f5e37586ef07ad0d0e1a18e08916b1a1423148b389e2517a2a9c5530b7522ae6b684411acd22467e090210dc2407a1b0ca4306c22872438c539089d129e1408888852b3f943708fe6817f0a5405f84bf094e402a433c1fd189d1dc646988d5124e12f480b43c98afa0f221a9c18906a51d9e07d80330ece1dc4040d33d0101212637085850bb24aac4268825a0d21ef4316886688fb0f1423e480f88823212327c4570bae193a181c3031229202e0038f0128711db62b487510475026602e80988ebf) (ReplayFast.packedGroup 6 0x3e0404b8f8321061b843ca90a91859025e00a8f810b1209cc77882771e8e356401b92d31efa1b94035cc2d253e215a00acd59002a10043a48ddf012203ec06d8f81010e37742d5916f17f615643f283e904b2025c7b48ef120e20a241389089088217aa00ac0151bbe3e042c484011ec218746ac874904e63bc403580bba04e3da2035d0bb013a01ac42640159f0200547b48d590066187407d8589022500561528d590e9203ec2e680bb132e377442880150e4102ee7c08d5901f600cc30e84411efa02ec7a3858904e22e34778464f8b123d6a326c1ad06622ddc35a840502e517ce398872d173915d6020930f0109148e2868c3b0349143e1de874486a711c45b44329a526505209fc32921e5032647189c1027d01de06480db0802164c813807724a609cc4914077809e101c06d8593257e031c1a98609210e09dc104902700ee17342e294c706620a9c5bb911d19d601543f59437097a36647a48d6d250e3f121a9c32d1d9501de06d804f0b264afc06381d704e6182484382770412409c20384010a461c14479813b16ee0b3419183530aea143c0f385f310d201da287ccd90a1d15d625e84930c9a078c4aa83b124690d4e1a987b68a4709cc2c98609257e421c13b8209204e036c2038401009e076c0ef85f30b86188c312829f01a21fac25e857510a2148c02a83230c9e3df46c89287202d193e1d881e31ada092c7a445758aea0ec491a81e28c9b405480b858519ad17ce2c98dc7272e1b0a2bacc13097a1fac49088cc8a374984645441f82b20adc36e42c385860b9220ec265054d04fe4d189cf062a26d2066c13f0199002620f8e2d001202062038172801338dc0408da7083e38b4004841f1c5a38dc71c861f0102369c2ba8d1b04e600dc53e8e1a8013110c22380088103146c71b80811a3638e420f8e2d080638bc20e85751c6611041e48e308a37020468d841f080e38b2040ce3901f600cc8d387990eca1dbc040441f84aa38e220ece350a8e38ca004ce351c7238c4224844f0bae00247178403083a346c01b824f0dd9107637282771c55002630f85d70afa115c20e87f5104e002420f8e330fe61ff220ec5d70ffe42a420e851b0be5186e9c689348aeb38dc2018e2f1c6638e41e48e311c5e0244719861b1b4e38dc2cd83c50c3e15f42ba82711c360f9c3ba8777109a213c83490590fe632fc95a85bb0d821a3434a87ba8aeb012c2ba889e8c3709dc1828c068aeb1924173408981121fd21bbc3770a7d127e35288c91439106614e81a4810f03ec2c48086876b1bac37781f0872b0e542ba861b140a0ed4519866b054a260424f8a25083211b4517860d08fe080c35885b70bfe112a30dc3b5146613c42ba4419872a186c20c85748c370a8c51243b5893e0ed22bac3950aea28bc47e8a388aeb0a942368980876b2894048898102a60ed4502846d145e536451c812f1461127e1518394876b28141da8313063628e417d8394876b02444c0820102a611b451794d924861cdc51c8669076a1f6c43684710a8e28dc35085b71149106618d8a04872b0e5451b434383b615d2105ccff09e613b45af41459a6e012c327904f028a06c64bc8664828b051469b804b0c9e413c35a81b105ea41ac472820b047e09344f8864d0d722d6424f8ecc841734dc327804b20d6239482783430f0905162c68d370096193c82784030c361dc4a328243068610647b2837b05ea0f142d1827304ee3bd453485d9028a3c8429e820b1eed186e3499462883334dc025864f209e100c83588e50d260d0c30d92710ee23d9420c86b926923dda3c2c6490d6a193c5ac41b18c9234dc081827703620b9a3b8ceab1a6e012ca32904f0c360d0c35a8b588c9f34dc201844708820bd4327837b08323aac7508ea3028f051c85c464f93e2193611f824d04b23b2220cc2431eca10647b643438cca163469b801b096a12c424f84b90d6a142c45c834306f6012c20187711d563ddc7b2811d0d72168c03088b51eda193c20c84570c9a0bd42238b4e8ee334dc25a850b096222e4025840306f612e41a1849f00361a3c1218ea51d42047435c8ea3116a115c5a78a17088e0bd2332d45d1f19043e36f84b1021d186e1218a0e8b8f09c46614565851e047a270c0a70b1609e226ac20f02a22ea2267c4bd149508b6198822d035910d630d82e4882f0a9406d891887871cbc35043a387860f147e543918f2e155c84d438b806e47ca1bbd1a50a710d9e3c285290a3a27e2192c5c10a2212242e34215814e064a0e4cad726c506d61b38654818303040b988bf09aa06d490b87110b22001c34f808f011a00bc03d826b086a17ba0dac4d503690306060856b22ca2eb4605893a8183159426a80070b22197c0da92170d3e169c16a91750d0e054c00381c91d2200e474392d301822dda0e4c711080a02340b2933116ee305c60684e0836b1cec003852103e106ce1c98665036601ec4b841b38c7608540e485330dde1bac16a82cf07220e2c1039167036606d40678273082e00bc15d82a716ca185a0d9c20722ce0854662926504f2270c0d982a704ca0e8a0e4c32505aa0722192c63b059e0dda17ec2a501b60bf200cd04f00324c32014c27b00520c921c8c00715510dde0a082070722485c8a888b706ee454c2c589c3008e0cfc034830e8977012c82742579132095a1cdc92711a6)))) (q (q (ReplayFast.packedGroup 6 0x3c411a84670b6202a412b84d4828b100c02580db04ba05140f688ed09ca082c3c14145a4c20a9c1c4820f01b6119c23189430e1610c41df89f3028a167212ec4b704be468c2ca825d02e512de12f91a30101097e1a280510e421ad2106c20d0729097620194b28147040c9e280a3008e2174050809f0a82413c96140a3a5ba028a116c003096e0022051c2770206312c9e28093013e02842a0822d191a301c42e8f5b1fca028c7868fd304be39647ce87ad1e5a191496184ff0592152412e827b012a4c322a4d0690f2207447f5840518de4c3227fd3571821097e72c80410a923f7460c810d0ef61534834823f049a09747628feb04f6474a116c103180e21749e2822d014650ac04f80a10a820024020825f25ba1dac2f4425f820621749e2809f014215041168009008216240518093180e10141ca92dd04be087a116c103278a027c05085410146024c6038c4b191a036c1ca822d080a13fc202858902064b7412f8655043e08fc0208e0d11aa185a12fd05f0f221e54834906d215217ec2df825f06c609dc2cc45bf9e0a4c7c78345999df23e4c9908f90845b0e542c48103278a027c05085410146217460380db25ba417c1168041043e17a43c8879520d242a430f8f0b1fa209dc9968f9a845b4b7472b8e53049a1a5c54685bf0d6a1664116474d9aee35ec6bf4749929609e2382c17b07a11bbe27989be8ddb170c5e146e58c7e12aa36ecd3900051b06736901718ca3f82358c8c71746396425c8fee8d4309a41aa46958c462872074c0e901b622d22bec685005e15f43d0468d90022dda332c0410011183e020803d1b5d182631c89128bd719a445285b71019179e8e994050c4d1796944857d815a07aa27ec38f0cf51386a1b82611a110ca6194841087d31f7c3ea86fe87af183c3069376878f20e441443ab8e5a536c1d5421da52616bc233411186020f1a072cb2908c618e431d833a800b001404dc331043a026c2018091080e001c08881e32662494c0b4832d0e121c4438c82e50b2a4adc2ff82a701ca1be2088c08d0136101c025800702d205ac172859502220f5c1f48bcd11de17fc4ae43e982d20b940b1800712e2138495b802f29d612f429c8cce87af0244196821d08060a9c930849909e6278a072c5952662494c35c92b701ca2db210ec09b0646100c203804b000e0874a278069179a05a447782350aba15a48c080b905ca4984147816b0cce239c08885ff07ae0fa210ec40708063e8c7dd858302d202e4020821d0f264164678931a81370c8c203804b000e0b3416780b9011a026c25684fd1f663eec7df810d0afe4ab41e3944e89fb100c02580910646023404d9331090a13f493080f689fb012c203809106460b3c046832d059a026c25684032662078c00383c71d7a05ac153897128ae1d7436f8ccf09c200bc27e9377023d13f66528441041513860e388a304f10f1e046816b046a0a3c45080150e99026e0038787024e071c0174005811a100c04884070096001c1e38595209e001432e8c05224e23d4a748135054e498404d81af05121c2413c8443088e031c304934b09c1026e5348c6c800b012c2038403078e413c0468091013629a42ca8007000a31b4640926116ee0a9c3d88a12800b29a42ca88a524a6078c00293df12e6300204dc04b080e100c1e3904f0b2a023404880071d5e23bc3b68667070a17fc153828924c2026c13c8443088e031c90b8b1f09c32ddc86180b907d302440db8fb509310f1e046800705ce0bae5bb816502be1382002c0031d6a3e8c7dd8fbd1e4a0f1c850920705d6155c4218005183d0f1e7d18fbb26323ef21a2c0810d690cde00b84fc821f05cc00385df008e21ba04ec24b170a0c4c5be8b95013a164c1898e76813b0cdc686809d088206146b8409d821e164c1898401013a16ac2ac8007089e09e41a2915922561f944464345889e09e41448c7e866f043c96982c59ad6084e2a38d6c821f35cc08780771a19043e6b8858d234e1e5c3ca883f2152043c6b68441030b09646b3410f821e35aa04ec09d05aa02e402085ab0b22001c31d812d0ba235c40c2861d0bd106162c480410b22001c31d812d1a66091c6b586d1043e4ef43cc88bb1ad1027616a80b9008216ac2c880070c7604b438c82390bce0e942f28d7100e634fc02a83c71ace162424a809d043e488c6b44097800e495c3874015811a023c0c64003800606147be4003802a356472884071efe025c13b8f4704e63bc47c086e5185a213442b885320d21e6c41f821300060104832825f001209ec19b8f1d02360b547c194bb17e23dcc7538645167644ea109c09704e63bc47c08c2d10ae1e6c39141859ca2025c3a49086812f02442be82c50c3a025c7c085891bbe00f41f482c5053e18740c28f810426377c01e80151ab21d2403491d72532159c49983450cde28647b443e99efe3a9ca328ce2858b025c0c28ddf007a00546ac87490afa0b14a3283e908063a02162c271042601a414482a723ae4a642b3820f02a224cc1df82c504dd15f600a8d59009639421f4cf7f1f02481c7b04185812e3dfc7788ddf007a3e0405dc61f14f9025e00a8d59012e101c7aa409787a6394200ace51012e3dfc03c8014812f3e042db807908261d241ad89f51bbe1e5485490b9017500ce019857d030900566ac8037002a09dc1398f471de2) (ReplayFast.packedGroup 6 0x282419982070282459c55081c51556146427982ff0626043a199c043070e28220e2c091008628240c381c5194214bc63041c5808628240a08207038a2ac41ae833306d629fa199c35d1542010c504809113420dc453886bf0cea04f419980c486d72a840218a090122050410381c5156214948ae84ed151631b491c8aa6838b061c29881c480872a8447c8043154e0dac09e84ef06da130c538436d80862a9c1b5813d154213bc04889a1032a0f445588cdb1556209c1b686cd0cf253721e8c3851542010c553836b027a13bc29383d125d60bfa1b5c043154e2a84048852709da131c532836b14fe299c8c7882d103a22bc3ff8aaa8cf314fc2118a96898f29c45508043154e13b447c84c39caa2ac41c2918b14fd010e0218ab11542130c279813d066219e2261c04315620e1453f8aa10a4e463c41a87e1098619e426392eb2169131e0218ab1070a29fc55083d1231629c2261c38514fe2a84293918f106a1f8418990b48087208454e88350fc2010c189832d256629fa021c091134220840fd88f91caa29c4550909514ce010c23a883b027a49ec975820f06da538c1df4043a12a299c54e8829103e1ecc41688151542149c04889a103f64f545558191104e083c532836d121204f49ab80d90ca219b4129828b0986131c34c8a5b0086240414148279542149c46d8a7e90432a840a9809109e604f4a6c8c6c90130dd41308b04826f050409b40c5828203123ffc62f054d1ff6543831b16b11fd6548831b16e51d6e4f689c70636266a175c08d05d517861ba88a689d70504a724469812214ea20fc4f309da293a117c46909d506be047808d0122036c0eb85e102e106768d081ae820b041494c41118bca113204dc75b1f1e05a480e809b080e3fbc0ce841f1dc620f401a409b8eb63e3c0b48159203a023c046816b0122036c812822f1fde0674771809b0222228c01a802f021603f425084b32022408c22d90870aba1562117d0250eb63e3c0b4901d0122036c20f8ba3006a08bc0888ee28eb70c4c3ad902506121ad43c5c24d02791d6e20392dd1fdd06760b1816902d602340ac819d1fde1ac411787f5204908be1218864833b40740488403080e3ff481287cb048606743c890e6833b1fc43df8b750ff6324c3c5822f08aa132c803901104f604943ad81ea813705a40ac87f50f96409404880db1c0a40743fe84031ffa044401a810b02d2056401e821f01fa0e0c3c884b309420674836809b2046404413886b91e32310c80347fda03a3fbc204841f21d200d23fac4071fde05a43588bbc8fe70c243eec6b502791f2e2c494008f770f841bf91628e7b064c00946f18c4a1bc439e80910f6f223c15347b1849a092c68a40fd8b0603f23d6c6bf184115ce2b98c668e73493c3e588b28cf31ce4330867883a3166c2c181d0838b0e4c0e247ab9a0220848e647a582822aa23c2c3230f551e0e8929331080222923b8c09101b6075c04680650e1d1dbe191833e8ed712343aec5cd02951d361c681828e9736dc1218dd08bbf05042ef41838282060a39fc40b00ee1042385c28f25251bf639f874c8da7009469a4181871a0602350c4f124d645c4459469f8122036c43a4683812231821c3c32d0282081c1c3816fa2ce043a067c141040e05bc43580cf187919c636f875c8a97109c2264309a4e223a400140ff8a9620bc07f429786120a5a1e8c3d11489105e3068416891b05043ee415b82b63a1a081c10310b900360f2800c817f04ac05f4027802e009a1bfc67d091906ce1bf81b28cab1b4c35045f38e6a17ca1c5c04507150fde31183f68043007c01043d7854a0f5a310c09101b509261248b4a8bf730dc37e45818b02318a0c5c18b11e116fe3108b828b63535475b4297852e25a22cec0070e950dee4f8837a8b33164434f41ab83f606aa082c1510209153600387b68a930244404402d805a2942286c4bd117112de004824d047e3852243c50d097908ee1088569090e08ea0e8c24d24120742243c56f0c7624ca1d5c76d0ccd0cbe4e182e48543083c4af8174827b04f425b88d91566282c54682a115020cbc1d5848715590a8615089a308e20a8c55744b7865e04f45058aa30a4e0a8c54084b7151913fe068801522390f463418670827b04f4559809116322abc54682a315022a8c29284ff07a104f609e829f155e0a7458c413d8122081c2a482a70e7604f22a4c73d027b04f454643d1954614941e844ff896e2acc1d3835d06ca316c50580d50282465a25bc3d106ba1cec15289a311f611b454c8f010c1a443c37c916509ee14cc50e8a0b084a0d7c2f7826914e50f468ae82a5134611b454c88fb0e2e078a1d5c17d0e6e0a944d1820306ca0eac8ae83d109722a8a243c2a51346121c559836522ba11b454c860d084611841f981e2890f0a944d1852d0d921e942368a98865f2abc2388091134506ce92d82a503662eb212fc25f0802229412e88ff0546226c001825d04be100420188ff054a082c69b83f3198d097e15281450b26101c73b41ed9d2244aa0a2c4110806036c12e8145151a318466388eb2256443c9138a8903be07b407687430e7613c40b8832f12e90516201825d028a2294929820b04ba012c20188a501b6000c12f88ef0c4e1d0c0418aed24da348a12fc00304ba423c24341458c2e100c93082a7009602340a288ef23ae)) (q (ReplayFast.packedGroup 6 0xb6c32f809101b61bb42e1832307b61a1c09783a9139e1c5c5bf43a981220a8c2db86490b220c4c35582d905b6197c06d86ed0b860c8c1ed8687025e19a40f48517075214dc38b88670ef10ea606d852d037e3052097c3db0cd207a404880db025e14b40df80b70fa20ea20dfc42f166104be33485170122036c29b8717025e08041d490b50fbe20c48c787d50e6e27ec5c0846d14822c4c0df84a10dfd0ea63b99193189d04be23f83a90bd62614097897a8753262c4f689bf13ee02e48d884a107d10cee19d912a87271624573437d8d560c7a1b8c88d0842199a18fc59112ba2b6c18f85ce866f08040fe8988855b19b43358af0853b02444f1424990ce2af4433915d156a284210ac21510ce4574520835f162508565968aff1666073c59742118fea2caa0f4d21707b5075630b9261054e11845cd843682470f4c96e8d5281af163c3274071871e048c038859301ae092406981e90ac2084417081a905ce0aec0ea8214849309e4494844c842b013469e840a83d30074063870c824716ac2ac86fb01ae01ec2fe914905ca01c4296816703d6045c10a8279018e0922038c12305c201c414d81e880e3048c17082e50df6035c2af809100e20a242a4827880e30dc400e80712425048e06b91490712035c8a4856103520ab404880d70abe048c3db8279053e4ea462b4123a81e01ec8f18c4b2946474c14f861681af0df42d583930d961bec378827324fe076c1aa8123205e164c03d8d03053a035c06985a51a7a01a420540d78422312c06b9337066d0e4e365837d0ded0cbe190832e855b0e3ca0642a98662136c010926108ca0fd421384250c9907ee495912683570ab4876877482fb05f45c381ab1722010c1d4831907262e4c393809113d60f0452481fb12ca14a427886a10e72314c72a864905520cb41c08b1719721b8a0bec96302a605f4196820f07024364175817082fb0f045248393172606ac5c88b371a021f7c1e8817d17150ea657b83a906722c5c107832307262e4c0d58b91078229244b2838105360efc3848e55211e13c459d8b8687530e4c5c9843d0782292459b804303562e4418d8af70e4e02444f581fb07522c5c1ba845916090ea668087d910821f5c3e787df0f120d9435f83a90f5a47f423d8cb121da45ec3e290b2891b3d24153827104ee09ec7798f87220a378221ec3c10a5229221c9c393035706ac19e8b3683570f0452481ab0cc200ac263916909a50e4e1c9802a82fb02444f583c1149207ec28e817d098612621e8c43d00550f060158307871a03540c141ab97261cac04889eb06ca06ac3ef9476835714a404889eb005612644b1830b06622e1c26d81ab00422e2c18380ed16ee24c20d5c36510621e248c781ab07810e4e1f78a4907a214741c943d19722024424c84c707de29241c28b3713d607ec24687df1062463c45983d129962e1a246cb91070a123459b44c787de29241c28b37012227ac0fd85170a5a2e2c0be8499043a2e4426187df0919130e41887d511662e1c1f994cb2662105423a84fa891b154402143ef8a660fba1c9c393171510f6048923909310fbe0a080d50be90e4e1c9802a87a31094213896309e22e1c0a983f30f7643eca43857708121c442c886f4872702441c9842309310e4e296934d0d9202444f5846d16e248e49248609032d0c1e0489043093107560348b770b5646840348bcd067e0c1c0ea4371854e474ca0285fe86db0a9c1db827886d70e6c01543339bf20fbc6de432592f614a44d2431f8c4a1a5213ac261198508d60f381db022e048c17241ef82a613aa015c02b164202441518a4c805708d45ac809113aa08043fe8c4f0fae1ecc3ef87d50fb61f2454389510056293457092270c1a09d423f820b2302054ca6594532906521c1f991bb082a2ba40f7933103ce03b4111886308ea23ac9ed870109f22ddc2e4854f05522d541928c410a7d09d6015851708961ca40a08207030e259c9d6402b8122293418f8ae9046a2d6404889d504021ff462787d70f661f6c4368a8700562d1c33b829f03dd00ae33687310056082c8c09243114a16dc2e4843d0d3500ae306827500550c7e11a809113aa1ff42388b5701222b8439d8b5913aa080462787db10da2544a29820b16a611fc5df85170c923c0437a42ff81222b8211ac09115c223f452640cd811a023c066421d866213f2094c14d025101b611a806d04390946063844e838b1884376416f8282081c0b741bb8122185c202926123b2023c63081c5012231840dd89370c2e101493082ff0446036c03c85b704a21e8c3e3927d063e0ccc998815311da46ea199cb5d08e2275a18fc0910c2e101493087f9012231840dd89370c2e101493082ff044647642039259063e13cc526431fa5ba3b0217fcac308e2269a0ddc0910c2e101493082ff037649848ec859f18de082c00142ff8122318404884070c2e10149308d03011e071630b92610626036c15381c5126e05448ba84d5063e046c69141c586320cf492c410f88861182021c0431412043c0e2839315610716087835d038a2aac0218a09154202444d086bd0cea123409e410f9542010c50481c51556146404889a1040605041998a7f021e2ac417f813d110a13cc4588651105a29c4436869d0f0a299a17fc043091a2822087c09100862824087813d0cc2431c630410f8086) (q (ReplayFast.packedGroup 6 0x125468c412180e610042038e9102e6164c02883e308c604ac88e80910b9a1714a7480c50a2e036c09d84fd0a72170428a8ad7048e038c4dc85e107021c943dc81b7012727140fe835d054e0ecc33187db0fbe08843e4878922fa07c2039c6b50126165416a9191180a23d402883e300e6024474884110f424114749407381261ad42ca805107c60504893809101b6023420194e92432324403940938d6a16543249127180a145c048834302e624c4201804b097653a423383e32962024c29685150c721254090919105be07e4107835d054e0dd4331822105ee1c944fe89c518da0ecc3ed87d90f92210437386bf03e31c7c531831524fa26ea049cc050d6a52c4062807389ae19ec29c401b8062006c8cf840b11fe4114039824f00c20e6c04986ad07725032049c23900ea22f48228073049e0184444839b03e20a0428194e7065614e4038916e80e70e846bf8d1f097235da018c01b233e00c42d98bcc8063006c018840880c3323c15b8b9e8063018415b8031285101860308031230d018676380318b562f3200dc22104820e9436e86b100360ea4018944302b20104030840500e621dc39140739f9a22241cd82211a2e2dd42658fd5094e024a030c8890c3a188c31285550dda17440ac80410bd21ac2018c22104820ea400d86b1111205dc12180611ca6395c03980310c4618942aa861d0dda17441598be704e229f470f42b38dc20e4a018c01b00622444451808d005e049c31840739ca61ac41cd8177037601cc4888405088a393472784570566414482b40738d62394c0dd809111120e6c39187910f2e1e543f8883f21520acc727850110062524713862d07462fac370865309de101403943a3876e05ac0b182a70bca171c21f42b3837610542eb910917ce09dc22640938a024bd44ec8949111a00943fc82b30c3210fa030c6b111120e6c25c8041191e0f0424a84051e560e8c7e5810b0c5a01841d787910f7a1d1c23e9201012617442ec85d7066a3c247e792e10a024a2a1e0c3c1080a3f2a1e0c5a300c2132c1d783f10f210ebe8d586b0875335dca0b8bca874b095435843a1856e13021cfc23f1a750df629f837c871708bc0154349896612c40ac41018dae04041a482e486fb112ca0a4371968a0e7a15ac11d07f244ea08ac11505690d3e034807508210d36220802a863f32e41d84301a26e2cec33f913a855302441b6427d86020eec1de834e84930c0494c422da532024426a82a6842b0edc09a42118c5a419c412920283d302448f1419d938a3164636418b8f62399a071d219092a0b8206fc38b043d0306131871a817b188c9cb407b95ea0c5459940739c9a1fec706406380c60504048818b04e6094c05e91a30b2201cc16a812f080e3a4488e805108020f4c09586490b6e01ec06f8271228604ec28d819d0a2e1084375852d018212ac14f82210cd22cec29d800301c606fe3ad846d0421038e12484c9042a038c4098282833b024406d83af089e45bc0578ae48317018c039818b00f60b740ce8278817b02f40c5c07301bf0e1403d40bd80e6018c04880db025e164405e80df0276050c0df80c10316173c15385a905d603ac1318ae4837f16448b7829f1a05067604880db028604ec32f859104e6062c2d5916f050e24b432183ae83170244097859101824e5c5ed40df85ba018a05ec07300f7024406d831e80e71a9435485cd0b8a018c04880db025e164403981bb00f623240d6407ba346102c0a0807b09fa14fa03dd11d0122036c3f5929d14aa01ec15382dd026901ee65e861680e717340318091017a037c13983cb04ee0a9c2c8809101b61714352807b009a031c0eb83cb025e3a4488e86a90b9a050476782d507aa2ddc15488c90c2632dc18680550bde411403985c1193214e425e8a8f0ada3d241d08fc281bf018c04880db1d9e0b743a440bd8122036c0468407017a1a3422640bd8122036c0638b7680c7024406d812f0b2205cc046840700c617142e686a90d4a03140dd80bd033a0e942a1849f04fa360422440bd825e018c4988091067a17342e282a7017a254c14c40bd8b221974014407b8cb600a413e4063825e05cc0478407011a24c404880db0b220c7c0df807b017a189431185c30a42151450e915909560e1413589a9005e09cc0318753127e00ac576818b0cae08b429b8f56817b024406d831f0b2206ec11893970b320e14361845280f704bc0b9808d037e024406d831f1262164403d93970532037a03dc12f02e6023c04880db063e164431286230b8614842a28a1d125a01ec1c7827917ba111405e41bf8b2221420c0c04114f904be2c886ab025e0dc42c886ab025e45bc04883130c9216dc16c85cf04624e5c2d385a923020b3c4ae890b05b60cb40c082a703d206fc06c91db051603cc03c808f04f222540598be509ee1c944e289e3036e203474a89b083d3024406d81db03ca448434f92cf0376023c6988448837f04bc04886ab065a16448b793970d86173c4ae85a9114206fc1a6840a837f04bc04886ab111a16449cb85cf12ba16a42d38231037d075620f87b4837f036c0ea412f825e024406d837c825f01ec32f809101b60b3c16c86ed0caa1aac2e1865f0646024406d86ed07b61a1c16c81e905b60a8c18985910c9216dc09783a9139e0f0429b81bf16fd0f0615185b70c92164418986ab05b2) (ReplayFast.packedGroup 6 0xa1e310828683af18840eb40f5812203d2017c621005d0ece048899c875f02444c743a98122265a1d2c09113210e8e048897a874302444ca439f812226f21c9c091136d0db60488992825b188409643678122269a1adc09113310d3e0488984869b02444cd4345812227ba195c09113d10c8604889c68633024424242eb8122273216dc09113a50b4e04889a4858b02444d642b7812225fa15ac09113910ace04889ce856302444ee42a78122267a152c09113950a069ab84bc848b00ec127805c8427017430f8bc6839b3db430f8f6e830b28d4500915c80e3018c03841479a6e018ca08839f1ac102760e68da2810f1914601403b810e00ec6b1809d1aa204bc6b98bbd096a35aa04ec09d007647d46b1403b9ae2021c0318d730076021c0a385932352018c6b980b91046084c3cc403b828e34342c4803d010e061405c88230f324b7c01d88aa830b06140434147810e018c6b9864900ed021e02e8147010e09cc08a8d0c810f35c46b1805d0d9e34bc0a38273010e34320a3cd711a7e01742c1861f0bb217dc0a3884d10ae41a43cd841100ba160c949827b220d051e02e85830bb217dc427905927ee16f4697400d85120f3c153832107760ef45d585af0019045601e85830b6e0014122813f06b6187c5be93f7050235942cd81471ace0a942ec8d3f05124b8419a821f0f221e543c987bd215241642fc85bb0db21a2408a8d73296a19441a68d6c822b00142ca82cf256e351c08a8d68854b187c01e85e885034a4ca5b827b08e634fa122c583000a43046b8400785b601742c180070b2a4b4c81380510822044c1408f4d1ae23ef401b824514aa3aea140d2d30b2a409c1408fab0a8e3eb2140c05d25a62df4162861f0bae33d2109c0b91a1a09646b3803b1ada110435c802b00c612b201dcd0d033e00ec25f8280830b35ac109805103090a060318d72830b164c3e683e3030909f603188a481b70a9406d8f0084ab0954031897084ab25c413b88be848f02bc5c08779118631da11cc2770df108a66af92dd0c3e09646a98d5d1aaa11049654221897a14e4a0a421b81224962089c6390569021e1e980b304f252dc206405d80ba001411c405d9f8e08a402e93f70226091c048827d0b1201749fb8d6f006e086c3c8906d0226010c1238eb91f5e1d842378c3304a901761148589022635bc01b80910442010c04382731dfe176410d879120d241b402e875708de30cc7d7827d88863182043c0871bd9088611481131ade00dc0488b7d044202e41408ded01f60ac47e0827d1dfe27841b6427d81220a24153827d101e334a158c5890562220a140c2290b12044c6b7803704e63bfc10f879120d241b4140809118663ebc06781a48503024422a82811f5e20cc22b827b25263e9a140c4430c2d08a62c48d6f09a23e6a02ec05d0c6e16cc7d341139ade18747e3858902263e6c42d87ef0fd242a48598eff04e608a2089cfc70b1251a46b7803705020acc14f8fc70c3a02441398ded01f6044c7d7866f101e4f0467e8fc117ba0d9a159cfc70c3a35bc01b8a7d1dfd0a067e38d6f050237b41398eff0c3a00dc53e4281853e0a047a582b327ee0d3c21c42b38166091a140c0b3013a091a12ac2731dfd094646087dc848f3f1c6f68247000a021c6b74247a3ea3e6a110c22104733f1c12a8f9a84531d9c6f642219ade00dc9fb8fc704424a4ca5b827b1dfe1da46f681410e4610643c890c51f5d08860028410830b0614686421d81b6011c13988a883fb2d4423689dc83f72cd423689d083f3114403dc07b06320c6c56f41f1871a05ba0cbc73b032d07ae1e6802a83bb1814a3b8c310fae16841cc41ad85d24dba006c00d015607aa0bac1412759031674894bc815f2a44236899a8127019c0ef809101b6024c2ca91a30cba15cc0b2821d040e059c0398091036e27f424c8c6d0a56018c525409380ce059c0b280730d6a100404881db040e33ac2c980db0b8a224c0ef890708ce1cfc0288721089e53a4095820f03ba02bc288842901c626e430d83750e4a06dc63689fd093214ac04940af80ce059c0b280730d6a100404881db040e33ac2c980db0b8a224c0ef890708ce1cfc0288721089e53a4095820f097a42249e1827905a206dc63689c513fa4644396809280cf0cc4033817502e6012c34f8073080e024406d86b51262250c128904e80cf05d40b9804b0d3e01cc20391270122036c0b88153029a1ad498688611262100c6028467128603140339191082a0694057827906ba0e3c1c084bd091a1ee446289fd138a0c543d589b315e611bc57d4175818a01440ba8091034a06b435a81f101b6023434641f18122036c28f80af05ba09e20d6c09102ea014403380db0b2617142038e9121b2147c390842b085a18542ad86e9035a08a4359417580a201cc04880db02ea101c28f82510e4102c613580b082eb1ad402882dd0122036c8d180730242094428f41218122036c175406780ce014416882d5066201cc04880db0d6a241c20385930e4201dc2e281750a3e447413c844f02a24b5400b885480cf0cc4090863b192a024406d817102e624c4033804b13860b4c53281fb0f1a0a9a090c331068903062c687ca80db49840364017804a005c06040738662024406d80730b9a164c20085c5080e0314a748173223a01441f18063120e33ac0909191121e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b607681038b92170c031878e81ff03b402f8103007204bc010802301fe033c29f844b0d8103fe13b802b07361d3429f40ed80be040c209402180be040c209805f004600840b9407d8c4a120a010c12f00be01f42e485c30f1e008203ec5c90046476c2b640218c1a008402f81030046383c07684f880bf040c011860d011e017c202912b194a13ec498812f00fa10940e2862101db0b0c1c6827722c101f6011805f080a44ac498812f0b92170c3c781030046017c202912b126204bc03e853f06d501f6011805f080a44ac498808f0c1a13ec0ef8ca500fa04bc202912b01da09dc45b85070a6a10bc0e286e505c9017e45292430c1a17fc04781030546008c47e802100be181427d84eb0a3e05fc47f94bd08a210c44508535092607ac44d800280bf18343138725114a490c2ff808f00f2040c151802311fa0084084810f02661e8423083e501fe0e3492b820b029a077c0b8831301b251a445b805f24ae145c059933f08ea00ac2a28e9504062c9c44b8b2281ff18343d080d90c4e1c94a3485ff00f2070c28b853f22c202cc13b821d280e0834a2a84a70fa203fa106c1e3076251144b080b8838718342ff861d08920832099c10f029a009445292430c1a17fc04781030546008c47e80210c3a04cc22f857306ee070c8d7820d8896082c53c41c3a8d218342ff861d038613c410e8423097a29e40f183b1199d070e8b0820b041904ce0818408821f009414f88a50c1a023c010876f2531040e011860d01160abc0478407080613ec2ff88a50c4e0a7c895814d1262040c1ef8423038612f40878559049215a4861833a821f100c89583df084a1104306810f03ce04242038c83025a2f64099819502b239d46d787631c2504ce30e813306ae0ccc7fb84b91fe10d5e80984b920410cce3088243287612e476841338082215409982790efa1e5c16c88230e46026a0cacdad1ce2397473787771c21040e01182af080644ac498831303be101c306808f09f6042447585ff01160a8c47e94b3209e15742bd855f0ab20d5c08182770876065428b833307060562199c20b06650d5e047904f0626100c203820b06ae0ccc03e844a86af37f47fa809b1dae1ddc80d433388fe303a157c60d0042008c04582af054623f430e817323b60c4c895902907e610042ff88ff0e9a0ccc2208423097a50540f1826c866723f401182a30c1a008404582af23b644ac200874d11fe17fc1f981730c3a40a4189826d06fa078a136cb97066609b426942af900a0692136c0fb1b2604fc6ca41ed8bd24052056c61d1b3629f46a1403f91fe0c3a011c60d0282050c1ec82af0c1a00840f6873b07b23b7401f8743015a050c0a08707089646a43908561082e06f40c6835706b2046c15c826d004613ac3d044179bd6045402e43d98286183401083d8807f050c3068021007e0f6609d8416807f07b439d81430282183476e803f055f528c03f403f83da1cec3a180ad02860504383860d0042154c157803f037a0b540c68356807f37ac7cc8fc30c4a00fca138587232a01743f78f490f362f5a157c1ed0e76154c3a180ad0e12490c1ec82ae8aa7050422543d9828206f4366802b26ba0bb2157c61d1bd63e647e28fc30c4a0abc01f83d9232a01743f38f490b0241643488552815b1834010854301da52f4306802104e2150ca5182d7015a20048e0857d84be00e20f6c60d0c4e00840f6814302ce05843068021027615f20f6c1ed007210142d08ca483db101c20081ec8c4317241a7c5c30f1d0cae1a7834506421eac1954617889a17944ad46138c7a12aa304c4a70cb228022f3c73b23aa179a048c04100d50036048800c8c0b18846e042478122091a089c62102250876048821c8bef024449741fd812207f20fdc09103f502be04880ae866f024419b45e18c422fd219dc621067506fe04881be833b02440ce432581220c922e3c6210da5170631087ba8b5f02446c545ab8c421c722d4c62115c9169604886ee8b43188434640e58c4203920a2c091028915f6310857c89ff188427f459f81224dda00ac6210029148e0488522883b024420e45998c421b1a0e4c62103910c1604883048b2318843d243738c420dca2c7c091170115e604886a28aef024431445738c421c3a2b6c6210ae5156e31088d0810702440414551812223120c6c6210319153e04887b88a8b024477d45438c422dda29dc6210fc9019604880648a6f1884440453381223b6a298c621123d14be048898c8a4b02444e241d38c42074a290c6211195147e3108a3e8a3b188464845198c422182280c0911bf513f6310857889f7188469144f98c422462278c091278913ae310868489b718843aa44d7812231a2269c09114f5032604880c883ef02440fb44d18c422ada265c621142913260488a26898f18844ab44c381222afa05bc091016d13060488cc6897702444f244a7812225f224fc0910ef1126604889fc891b024465341b7812206da242c621124511f63108ad688f7024424c44738c422fa222cc0911829115631087f688a318843e1443d8c42250a21cc621119910de0488c6c88670244481442d8c4221ba210c62109b5107e31086e8883318845d3440d81222f021fcc0910c69069604881a487e318848b143e98c4217020c7c621031d0f46310851e8783188421943b98122312a1a0c6210681) (ReplayFast.packedGroup 6 0x11ec36e85990c9501a67ad80d70376031c023806304e609dc7ae8eed1e861764370821100d63c6c0208009011a2262033c1230032019c05d8f5b1eb2187c6eb803d00d209c453e8eec80d3019c03480bb01c209e205dc0a304ee0c12034cf591eb6187c1778e9f0a1616f409f88471bae42a413984af1dd9019e7ad80670a1601a46eb80bb1dda0386a5b8408817700f405d8f5880d301a47ac861f008e09cc77680e102ca031c204870b087903860c0800880cf3d647ad82ef027e375c30f82731dda12bc2ec80e1109e4c6413d90591ea216f49498e9e8033048c00c80670006039409b8443088e038c07884470886100c203814502a60354074415381aa054a078c4030006101c0d08f6a81d31a24234896f08ca03c40744153888e100c92987090e2208e425e41458d12012c92083df08d2054ca49808d0871038e0728137088e110c2018003080e51a445281f104aa494c0a281a1097a144c291834304ee038a0d0cf8507923d8a0a2c6891b2e3dac7598486826f101c082c40302890396082825f08061a240728407020a229492981f128d2000c0258441011a0f7c4b781d5026e179c1d5827d041a067c25e80090b32146209bc1f103aa101c17a88b9033e0682082c0e50806000c203810502a6139435c8145026e054c20184e50d7213a433e871918de222c203808d07e2166421284290bda24c421b829901d104162018689080e11a44b7814500db100c930808d0096101c2208423084a109c1ef813701d201b48eb8bd504ae24c4a5f40e99172030c1c484bc81cb000c08281cd0806101c072844f028903962ca84030d1203948c08bff070a1bcc1ec85aa81cb16542018689009611a4074813b01c90736344804b080e51a40f8825f089e02340e68eb30a3a14e20e6c40712e10416203827d04b2365a033c0190246101c114840304fe019c0e68f6d1ebe376c2c4859b0b761204425406780ce008420388a525fe04f40f88003016e11041ef858f011a04142f383ab11ae3e2425c81a18b420022082c8b912e2235a033c27f080e0414033844100e608ea033c003026e0a740db86b50cc2024c23d80670c92126400486651e3e0684259820f0c3e0d7429285e90baa25aa082c40324c2012c20380c3070e083c1c48067027a086c2208423084e26ac0eb88b902e201a444c810484ff012c13f8443143602941cd427f880608a420381cd1eda3d7c2c4859b0b76211c854827321663bba12ec8a520f60972114c003080e100c11482591bc60f246ec423b84be31f2114c2770806101c139822902420022114c5d700821c8c2f487910c3e41b47b293211de9022636f82288033048c20384031ece000c00c8f6f011a08ec35a83090fe60dec757808908821ae47bc84cd16bd097601080b68477012c5a680898006151c7c340198246101c001841508063d9c22b825d06f601a475780f10112002419980191ef21334a7a401980d208ec2ca834308063abc00c8495092209fc1d582df00e61eba199c0030246101c04d86b5061212e45b94089880601a47578f670006101c04486b506122dec2668f790eda4502044c4071f16100c7b3859b24320b547bc8105099a0a241f680891ded09762018f6708ae101c7c584150666121475684a904ba09cc9924485880e1fcc2018f67000601a475780f124322a4c2668f788667101c3f9859508063d9c22b8f8b00061054025800901ca010454884f3268509762c192e7192508a625f83328247048c6ad85470005048e24280090246354c1148d5508821ae40158d570942000a114c1231aa6097411444858246354c114859500a20f8c6aa825da5a6342c12c8d5e8453048c6a98d5f1ac208a422392c104be09740018d5d0c3e1d7a114cd0b007a048c6a981731abe35842c28259043e08a46aa8795088242a412f825d005617e43288b668907112c29f8a4a87ef093c76140ab911e09e41e783f70155117e33086b488a3104c0978888886310c43d4443b81522282218c8f700421402217c313003510b623f8524882f05ac03342af855e0a921ecc41d04f10f5639786a086f3023c3b8430581aa0c120d9c1b306f106be1ba81ae87370504216409b8136368a1c8c55b0a7d0dfe1c7880a86ef150c4824305860a1642163c025058d0dae1f485fa8477158411d4353a53248ba19dc35305610cce2c491a70722471a194c13d14be0e849cf8a82830f061c6504097829e04bc0a0808d011e058c2038573065205040dd838d012d0ca601082fb25120a7c03242fb86260bfc01884c085873d3c2588f4880a7050c02942af88ee0ad213ec8e1042e245a106cd8f1e2e4084349901283a732ec15241c3899614e2036d04500d906be2b183d5025905fe1fd8473115a00ba099d261086d043e330838f05c10126024800881ff12f429c8021038a10fc63580a9053e2284194409d8c3a17a404e40ed815e13cc09e40b183a6533c49640958d0209cc0d2805f0982028c1be405f809e0f7c063837f1259008e2e482fb053e2cec011805f1d2200e40ad805108021e0c92984fd0b8e4adc3848719005e1c843198077085202c202fc08d080a0594998925309fa06bc2cc826b0909008e14f80950b9205cc1a184052662494c27e871104fa008c1388cf705c5008e91d88448043008c47e805f004203b4087820b01fd043e0a991db2375)) (q (ReplayFast.packedGroup 6 0x54c0a5852d07d2008c30981c882a700e400185cd0042054a0bac039080e000c0b984010b9a008408e814b02a71e0c234414ba6ba525c8a7411d801600e4220829f080e4474748817308020f842e185c90bc210ac214811d271a0c042d440e58726073c1524039853e002c01c808d00c6001c226802101ca0dfc047800b000e114c22685c30b9203e446e853908560fa421485090c0a075c25581c50a8218fca7541458b9a0084064846d03f104de1218cde81f3001c3a640dd827a126c4b6917f141902de0cb800a80cb01944504095800e0a7c63f8278810714e428640458d1632aa005c09501060c8c19882a301f20c4c00380210862002c0228183048a1f441ca81bd06ca06cc5b58b5115de0ac4627829f04f203743eb8ac504a61ecc1118282808b020c005832301f248b404182d90016053c04a80f906fe0df2005c083066204dc07c800b08062294929820a8017001c3a6814501060c8c01085f7066202dc07c9469011a023c0b482a30862025409b8313008a1f441ca8c4f0fae1ecc29f81eb0a4211d40058a47053e130a0a2c0f912e104de04182a308620c4c0038137028211fc28b81750bea1ca209bc083054610c407c8313072a4d54010897103f903e604180f905ae04bc45f80f91dba03e4965813701f218943118083025e008417f82ed0aaa07148a786d10956137c0b4840a826f03e43128623010604bc01082ff13720bb207cc08301f204bc04b837f0a7d03e609b802105fe164c07c86250c46020c0978045094a15542e981c50da2448428941398c3a07b209bc083025e0c4c010813681f3020c097840700420bea041c2a300421d7404182ff000613cc05b4045804201141988323000e41c413c835d053e0e3c1ba819b05460c4c3e88431072a0eb43ed87d70fb21f243d987cf108210c430e84c1098617dc05b8a4704461cbc4a782db16a22c1c9ed85290d7e47f40ee81ab25210116151857d03e21f4407c814b01060112092c20d027903e62be807905460494037d2dd00d101161518459053e130c260807900ce0f4c12e84090e62001c838827906ba0eb43ef8807008a105430e83e511fe117417a837b05b603e4467806f027104fe21d8604824b173404140f584f2001e0ec8277000e023409f80f50042018c1738125000d04fe13b80f5027e001c04681f1004209544529469043a028c0468047018e0d0c1bb82df05ce0cfc509885f12ba1654983413f800e02340108125808e05940af858b053e019421e40f584ee001c4518021024a001c451860502c605ac151808d064603d4a3488a50042011c12a8273043a0a7c03283f92532116c492823508e6257456d8391097a0ffc26385e30762304a092c29f06f103d613b8007025e228c010804703ae02340b58605046a0a7c1fc40e9927a0cba003c2a3000d03460fd8cef0a5d017e2c780af0af2127c21988c30cd615c45c44007828a04fc003805f01ea170c2e4802104aa102c0749121024a114405a80af02a611242f080a5186a12f4312827701a2287c91a4153888a070a092c0f5028a017c0108255024a14e428181530fc6007c309913a82a7051412a805f01ea049429c850302a6102a092c0e9027e03d4205800700be04bc2e185c9004211240528455024a054e26f84aa824b125431840e9827e03d420580070042059c063813b0a860fec00980e90926049428240e9827e03d42058007018e017c2e68021025e0514191854307f6015416b8177062609541398153045e1bf4074874e82a7017c2e485c3000e173401080f5028a04fc20583230276059c063854300260b3416b82730a9a064c1f484ab02f20fec822831304aa02cc2c780af0af2127c50f8bb70e5e17ac1ee86712465051606a813f81ea001c02f812f00420c4c2a481378982006c17f40f580be001c03bc12f00ed017e09f805f04ee095409b80f4827f017c0a782550a7d03d607a8007064648b4a0a41378a2e112c0c3872881eb008402f84c0812b0084260405f812a017c13b824480bf0354a348021000e0c8c19882a304aa0d74069827300be03d425384d70daa0d5436d86410a720b3416780550d5e03043a740f5862603a202fc27301aa51a48c08413034a017a074c7d108da03c407b80e881e3038c56f8b3524f6127a074c7d108fe145c25e88d7153e0ab458a8a1f18a214ba04ac0d5004202bc003832306620a8c1898255146a0254062c13d065213cc8ae4095804202bc0038331027a51a4151825506ba13245008a9b012a034c1398651032206341aa86410a72015416682cf0d5e15d40ac4095a8d21e9a003c75d04aa09dc13982a3012a03a401c94690b22069407a8447018a05cc88e835901e21824003825081eb020c50181e081e32df452582810c1103a60748038812b00e404a80e980c601da04ac411053e4a4c69b803928d2095400181e303de008404a40e5815203d2071cb7f056501fe052807e81c302342d040d79892030a05dc0f708e200840be406ba02a3cdc0da900880d3048c00c806700d218740358dd71eb6018c7ae803d234e29f43ca8eed215209c48588f4280d701a430e80d71eb610147a883c5053e476474f806304e609dc2d18f5d1dda3d0c2ec8775042218ac78d853d1ea501a603480630376114c226800300d6030c1c38389160645843cf847a80d7018c202808d24c2) (q (ReplayFast.packedGroup 6 0x4f444e803280cf009400f851701f2008430484a708fe2532032c00b0026009407c801f0a72110401381e329ba0ec401bc0050489009e07c800b003e14e41ef83e1002622948c0878324a612240bf826b0259006600988a5004e00644858037004a03e4005801f0a7211041ef83e1004209c4234803f802651a44528007230202c201bc313006e0c4c1ae8025003e145c07c87d10042034423f80f101c611b493d82c4806f007c28b802108fe127a019c65101a1006601382e30026229407c801f121604ac1ae80250a7209c448e803f053e017c1a994090031009e005801301f2007c29c844107c251a4452800705a20b2c13883c102e2076c0ef8515004e12540bf9252804b01cc00fc00b07be007c012865d0831009600f800b07be0f840099469256e00dc16c82dd0066146404680248067007c005895d053e0f7c6008667006e0b6433f823700260dd432480f90042001c25e8083015e00e400c8ea91f0a37840198f86807304f407c896d1282283427980e6806f002c003844f003e0f7c600802101290096009946922ae144200fc29f003e002c003844f07be008401282d104f24224337834b035e460436640258016004c01b801f004a04ac003844f28d2229401091e5007231fc1aa806500be0064033806b1bca379c6ea8dc510923732035c0f900421b8c29780fb03460d1416180d080cf004c003861d1f0a37847c38f891de615fc112406581f228d450080dd1e9100e601b801f004a004c07c803902ca0d4c69b8a35024900e6138801f06ba04ec1ba83530071017e01080c908da01ea01fc0f9004202bc51a803e807300dc00f80250256002c003844f01f2004c0108039100202a40138d37097a02bc01fc0dd018900e600583e10c0a0f4201bc01f0016001c2278021059a0b5c04a40258026229446f401f8026229446f8013114a008400f8313037e009420184a524a63c9a012c01f062605ca00fc01f006e00940108013082203bca3488a501f205448908311092a12942888221015d00de1e9801300f20c8c0334025803e00942018c6e804b007c0ae8013114a104401f8323003f001c00f80252052009400583e1002651a445280f9000e1874929904507f609b401b924d06e500de00980f9004208840764025802622942019252803f002c003844f07a6004c010801f00f2019c0b58025211203d401b8039094a02ba01cc007001603e425e860f089e008420a801328d222941658037094a191c19580ff0ba203dc09c40378042124c30a829f0b3d0096046800b07c2004ca348021249a063c011c29f00c9007e00980f9000e18742089045205209b418c81e303aa0aaca0a804501f6235c0cf868f1a4d004e009840700bd004e01c80250c4a004c0e285d10b920bf4011800b025e17342e180f90042001c01b805f2052040c29c84bd089e04e48ac806b064624fc3c1863301da007c45e809d0b1a01f441b8e1280fb001c0058023025e009407c8103097a004c0e285d10a72017c01b90290272008415185cd00720c8c49f878301da18942e482fd0c66007c45e809d02124ef42e1844f22b201ac20a84b9110e127c2bc858f06561dec07d87bd1b9e279c49c406b800e40a4056405f8046172409780f9004a002c0038453069e14e201bc039004a008c005812f01f2001c01b84530a720b5c45f4039804a004c0e2800b004603e4003829307b621c201bc013004600948a787830b9a0c8c49f40258026071401185cd0b861724005800707d210a4255844d07c21004203802502c200dc2718530806f170c01185c90026189401282cd00160dac13894df02ce04ac00381c508521134203840107a6113c28b83e9095619a409780b70ba20a8c2e680f90c3a11d460b829700720c7c01d80370bd23ec49198def01323ea201cc02305460c4c2e685b701f2008412384c5102e21cc1e1813d144650d2012c00b000e004c0e28429089a101c20083e10b92170c1f484ab06d6008c097862505fa476c890803904ca09c41358025079e16a2012c48b1305004e011800b0042001c2b7801302d2101c0468163011e05ac22684c70bca228409f843f091e0f5c03e81288027008c00585c30b920084003802500260f84200805f0c4a188c2aa803905ae079c0c780ab1219017e01285c90026170c1f4800b2242184c01cc3e90a2211042654013804604bc01280b70ade0a8c00583130b9a17242db80f90042001c22684530816237428484db0fc6004c0b3845108d2017a012c56f00460a8c005812f062617342e485b701f2008401c806b082a10fc00e80250c4a188c31984db0fc60dfc22084a500be02ec195406b801603e4003844f0d8a14e201cc00b004604bc07c8021000e0dfc16b82cd0a720254227402385460a7c01181450e06172417e800b0072036c08e80f902a612f42208023054617342e185c90042189403584ff0c1205d47dc406b801600e406d811d01f212f4200840702e6052c22082a30046051417482d102ea01ac1258d9082eb00e420082a30046051463785cd004207dc0df4153801600e406d84410b86172439d80630a6d036e01c84010546008c0a28c6f02a2101c88e81730016170c2e480f9000e113c0a9853901b61b140e2892d07b609c4031856a82a7132c23e856f0c35008e01c8407223a05cc200800b0b8617240038175089e) (ReplayFast.packedGroup 6 0x20403bc12f0b26101c03b80cb01ca0edc1de821504f202f403d80af013a169c27b91db01ce20ac0e5810081cb101c0a980e50802008c93080cb00ee0c4c2c9833100fa02f403d8663230204940588469286a03a6937812881cb032c20391da819701dc200805105ae09e4006832d027603dc2ee4017802e008a064c54302e5022e23280b680e31b841b44065851234da02fc18105cd00fe179891a806f0c4c0a08207006e07044d74025819600941988421007e05cc09d81430a3e10c201fc331011e00fc0ef81a709d500fe198853b080a31cc35a865d0ada10c201cc52d28cd00de18985da806701c403e40258192019402f80390862032c07f84f30c0e20b440e8139006e009401f88af01c90096a2987510066181c4148cdb02f200949dc834080cb03242188039019603541c680650626177a032c0ff00ca080c27983ef004a4db4416886d011603960c38032819303240a48471056616e4218873301ca0b14336832101d20c1c15b40e989e60fac30340e58192052423882b30b721ccc065945306460ad406e83210bb613d415b887300461f5407440c988e20acc21880cb0192514c15a8321004646fc40480e4830f520c0114181a8da0b7a0bfd1051e1505f6223941482f311dc2778819103e136484683e5082a11820bac42f05cd05c62e5841f005247c20a4c3a1022f11c40214115911e008a086c0f30c32045c28f410580d6251a074c527019610c42329483237e105415781d281cf0b9c1de83bb01d1022e33584ef2721022628b830280db449c0318cea80c320b440e84dd07ca118c23080d90e26052201ac0c70a95004666180f8801303740368309001201840258403006a022c80d80e707be004413e8259011240041f190128023037418484030116406c020844708860834008900081cf0374036810500c1022e348861f03a23fd201ac0dd00da0c24030803502e209649618216806b0374036869700c2100c3498ffb00120104060808b255a261c084810d02161e4480780350f7e19140738ee1035a33a2073c1250229022e06e806d0d26018420181b1022a4984056406181161a4c34b8061177a3fb2045c0e7049a1a448fa8fe680db037435a806d01161e2c073c0611899035e13b827119821e5496e90a91fca3f8c1f38f0881171ad417383810806035c041406d82ea039c06e86b505ce09dc1c0813d096e040c477809500da022a0bac0e701ba1ad40ba878b177a395a0bac0dd0d6a05e2073c0dd0d6a0b9c073817502f31e2c030417580f212e404d8349008203043c58cdf06ae09dc35c8e03295a4012073c6b501cd05c6349869719be0d2480286b92041056665f8381027d037603c806e80930d8c06e40098012056402486931cdd057635a8907080a119c0564111818e04420abc443088e082490b86a70cbe16d400c4137826e02b2068c0d10105054e04b85da8297099465b414582e6050c1e8413f84f6008a09bc0b10a56030a005c1370ed602a4099830b0016010c23883a105a606e405d835d09da460a09bc76b008604dc23883a0826f010c054830b001604cc1b291b7026e1f7a09cd1bf004504de4188043153a11c4276834c8267010c23883a281af498401140038006035a036c00300d904b600184168253000c2164125800604ca006c0030019024e0018092823b000c19b4115800608b2081c003033903fe001817c81f7000c0dd40f980060aa2021c003008503de00185ae81eb000c2f940f180060cea077c0030a1d03b6001841c81cf000c2bb40e38006154206ec00314c5036e001854e80b7000c02d40d1800614ca065c0030a4903160018b0e8187000c24c40bb8006123205bc003019502c600181b6815f000c44640ad800611ea055c0030d0502a60018436813b000c11840998006288204ac0030435020e001829c80fb000c8b7407b8006173a035c0030e89019e001839e80cb000c175405f800628aa01fc00315c500e60018b40806f000c59f403380062cf2013c003158500960018b428047000c061402180061fe2003c045000e2e5a00fc73d005d006614385ef0259004e0018a2108e2129a005c003008611c41d94007826e3372001c01312e20a8c07c800b000e006422988dd00262294892844d0a721424215801f0042104c204808d016a16b40128023004211a4001402580262294189908f00bd007e00f800b000e0064229844d002603e401088dd0a7202bc2158413111202342a1401f8016001c00c8453089a004c07c80210a72142400f88f50c161d74209930702ae04fa00fc021001603e4003801908a6237400988a512ba4494983401981f21f440058013114a00841ef801f0a2e110429c80250032192495b85b1180247b40f28027015e04f450080330f06242c35d803907a900ce00988a509ce078a013c00b07be009407c801f0a72110400c85b103ca076c95b91ed00660ec4013403380160f7c01280f9003e14e422080190b6207940ed92b723da019c013d4c9006d006601280f9003e14e400c802726ae00cc01b83b100cd00ce00583e107be007c22080f90a72009c01f801926ae009401080af1402078c0198005007603ec1d1836d23160e8201bc013006d009e00c806501f2002c00f85390882009ca6e406580320194009806700ba045401b803380ce001c00c8df1004a004c07c8021015e)))) (q (q (ReplayFast.packedGroup 6 0x92c6eb8f5b04e205647764013800a343c6be815904e23502004c03f000b00240098093000a008413d816502be04ec302858b014e02342d0813d0086005c0b4812105ba03043f9827d0432187c01e910525be3c3a009c00902d2017c0048169000a004c07d808d024203740058025027a168416882dd04e20c5c2cb85bf14c1004e03e8009800a008400484030249002600291f500120cc409e8323002a2c24204801301520fcc4b740139fc64ebc7f28ec10c3e339a004c00501560024201800500250026002805f00f201bc01b808f002a002400580210686501c8fa8409015200b48df861907e60fd40f180bb029a4a3c24881551fc6035c5148351008e0ed40624047879a128c5808fe080632ef424d8068802b00142028013824a0082002c015004600c4002801300f201bc126804725ba09ec024850a808f01e40378023009a10149308102806300141918b09002a05a418980050026011c13c82d90062008c66180ac808f00540118013000a05a4488828904e201741728063280e4b746609441008e50f48cd879880bb071c00a8023051605ac08f860480930a247f5817f1be90056196805e800b00141c08023000a100c00b801300f209ec00a8271009201bc0b4812d004a09c4024835d071a0e3c16c82cb00da03d43eb87cf00ba026c03080671dbe380473c8ff91e7a00f4a1040678486385c74c8ed5021612e407e40619e2a090c746405d8182012c02e806716de00f403081951c0e2fb471040679cfe090c7734061a34e1e643bf87910f7a00f4900819902f60d1c8fe85d5238d01764ed943f1b9236d46e5804117d9012e01285d9220a276ca1f874b1046042c31687910f2e0e0c834883f04b621fc9f040498626277c4f8910501010056201926104f60f4c00b801300f20a2400a812d00e6117c034876b049a04dc7898dff220a407a00ac40324c2040c147807900de2284025808d031e005403c806f000a0e3c5e68323222a01ac17b40058026001408a888f00c20d4a002c05d070a005c201801300ba0a6c13c80050092099c3028015030604d403383df0b2a03c422580950a7e2244a1d82430dc24742033c269058e15a415f87c08093005c13c8253030604d4970851b016e020c05880ad089e145c1c280d1009201d4061881100cd01d602480830b7212ec40885a5020d017600284030026008c13c826305160174189816902d604b493080cd0c0a116c998846901d202c202ec01700260dec17a91a7007a1e6400b82f5000a466c09084b6808f0014a22401380ba01e40378047011a058c043805d00f201bc4518605021205a403b806304e609dc06a92dd065a0cc41918189004a022403a840307be00140ab801280eb501ca20807512ee51141c1836501210226011802500f201bc0b188ef051e222c822926108d2038c42c80ac80ef022406a805d00f201bc4518605021205a40b5827304ee02cc96e832d046a062417280250046228403b81271986036405180990e6e3a52051c01702ea02b204cc0c10132010410f87990efe4b2440d8447017d026605c94410412129a044c05d00f201bc0b1808d008e021e05183870ae6008c07980b680eb33347f5406d875a4da408e405d810e0934189806d00ea009401b831b062a09cc13b80a30242017416f80c70c0a062415d81f315b101d6189805e80db021c12683130ed6028c1e583130d6a01b43b5845f011a0094011827700ba0874639865d0f0215b403a40878626018c07d801700fa4b0a03bc5650491012602480c280bf0e0402f806182421352010c023003b0e1c0998385010e010c399801d0c020e1c030874114ca008402686b50d6e1924334847105a60c9443d836c80c307fc02187330c020e1c107839d027a045c1698325074a19b41d4807710521ecc1cc883906da1af41b782a726ae06441298285241603641ad890908460ecc2068060810f010c399801d0c020e1c107839d064e0e0419e8339077e04f43848c0b2526494c09981ff022e0b4c192836d076622cc35f866b078d01de44280ba806b08143368317195e022423f40279c2a0904693401d80460cb4011820f004e01dc00b8381077e1c2411e908f00be051486d801d006a1f8a040c2f9049a08fc74540778102008c03b805f841e0e041df81a70c0a0484817805e80ef021c69b8076810f008c10780812532447448a40818046083c013815107020ce41df8709061a0c3c15d90a323ae159c1378279018e1812013c36708e2009a03bc117075d0136026808100ed01360408017009a102a03ac09908d62c541b0404d816a01b409a8023010e02040318017017a032c03a888f208a013415e8899014a05c2065c90700da008c2708d130372004c1178673017502f603182e0816b02042ed408782e6020603180fb002e0204226827702424b0a040c0e100c6101400b94e9126204640ae407d82ca02340af81110a8501de00b840b0b8a05cc0318271120e01dc1c082d1004646445b2407784ee3a4415080b7004646bc2268663208a02d40439190802f005c2c980cb00fa02f40408077080e0e045428022819701dc203807a810309c400bc40700ee005c03dc09302e5005e2c9807d00c601dc200840700f60144748890d002e22641704017880e01dc2c9807d017a3a4404e84d1015e018c00b820f077e40bc4e182e080f7) (ReplayFast.packedGroup 6 0x4c170806304f200140168065000a00041708063001634da016c00105c20b7c13c800500420a6c447828b051a098c13281050b5604ec2a183fd0b51004e002802d20b6004401892dd0012018c0bb8013043d002e0058022806300b41c6838f22c202a2016c01704e200440168381027e003a016c005004205cc1f08027827600b405440118662004200fc0050061004600f801104f20004002832d00a6008c076828b04c6075c013812f05ca059c086861703e9009e0028413003f0f8400b801104f20034002832d004603b4130828b051a098c0eb814f003e4fdca0e82ab234e00f43cc919b004e04ec5cb85c1005a11a200fc32d07be007c082865f0ada02a200fc32d07c2005c000800505ca030409d854302ce177402a801f0c0600ec01c8a008023001400892dd04e203e413d82d720520b640bb821f0f2241a400a83b7004a0d74189838d00da1f6c3e487d706ea0c8c41b8033249600d6002879d1d8a32fc6dd4033906e0e5c09e86032506015c02c820124e61d6452e817b13fd004600b801100530c8c82280050821004616b82d904e203e41db8011005100c618e941d197e0aaa014c005002e030413d8025071e03d400080a9063a012ca0e4019800200146a48d7d1a8221246bf400f800a062c01880290245002e002911d041e00d2003c65f27ce0062001ceed197e3d6a000c001065a00cc000c00b000e00fc00b80050046009413d827300060b34167800100be003c87480448003000c011800121d20492000c00b000e005c00182cf018208643cc87650efe0b3400291db224200fc067832304e6016c389940f2786013496280410001011600b8410801f00140228027283a2e5c18e84b90082208c2ec87910f3241a43bf906304b6003c23c4003800e09cc011800b007e005c00285db02e6046c16a809300a20a440278003041207a4a5180b68007005c0028b1d00be120c1d884470006133a027c023002e09cc0288291009e036a028c005223a176c69b8a8504a21c4ca0793c31401001e003832d000e00ce14d820f000a00cc88e8035a1462452019c00b002e001469b80208003280401d84ad00020212003c023007e00cc13c826106464b1400282cf029e0cc416690290016005c060821f0f321dfc1468115062601442b586fb224a145c01a805f004e0aac0038130806b04f40f18035095a2512028d2c5059e0b3401f800b002e00140778435021201349648007095a0ec4034404d8172009c5004033806e0b540058051004a008c01f8017000a09e444780c101da019413082631132024c0a08055027a01ac301803b2862048a018c005049a092c6a291051b3d00a6002818b049e3e2c8828ef4803b0014542400b8062001400590e90815002e014806300620b34005803f02ea2ef4019800502ee037c3cb883f0f2241a400e827b008e2f2c02e887d0aae18ac02692c5066a098412d879c809b00146ba82411d7d00ce1918031807e00a403182e700160074002829b02824474018804d015e06a4001841b05e212f429c837109361c52018c02900c600fc02680310ad600cc60540318052002c01f801d00c60b9c14d82b9009a05040188233111e150c06380a5011500c6002867307623772005c02900c6007401f800500160b340bb80df065a0c8c19880970f2e0094057883f2242476c0188261286e09e45fb87110e26016c43290e90bfa13a40334031807e4b141648889021229bc50392ad06be02e2005c02900c6007401f800505ce05b40a0806f223a0a6c00580af035205dc3178261286e0bc413c871300b600c41dc904080170a6c005406f807e00a403182e70282050c08d801d000a0ae4851800b013a01ac14880da80d74cac60581e30b3a01a202fc0050489009e00280268053001401482cd059e00fc02f8175177a0184874840e80bf007414d802500520b3c1669407007e00140218323019e01ac444834d140e103c874846f00be2a441af827514dd01ae093849718924b12014c00500520b540b94035804a50bc01a8a0080d306140124029803a0a6c01f800505ce00a40b7814300d201ac0328009163a1e1c25a849d0c960934807406b8d6a0a6c012813d04a2165c207904500d64b14a1783170c9501ae13082c080d3001488e816f0d6a00945de80690936002420d8aa51b4100a601f82e70236007415e82b902de050c2cb802900934b74004402980520a6c00282511402103c02485b31a7a0a2444780a5003101a65de800904a205bca164067859e078c24a8fe71f2e3f5c14a93f880c3018412083f680c300146384027804e093c5b1405f800a00ec9fb886500bd007600e832d004501760028d7d04823b12023c005190d007600e803f02dd007601f802300ba001416a806100ce09cc0349137026a02bc0d4801d0f0e31740238371177901a601192dd00120072033c0610046017416a8177074e00fc002905b04f2087c3f687970fa6019c89b8135015e06a419a801d000a50940a380710ce5019e0308023000a083c48a8d37003901860118005214500c600280c70192015430186fd0061017e41b8eb080bb00fc02e800505ce008c3249157041e24540a3801c80bb00141158022807f0b4401f40499b86052c2684047800a2d6c87a8e68807f0b2c01b40138f2241a40094037800a05ca00acd0f1afa32fc6a040138026)) (q (ReplayFast.packedGroup 4 0x47fa007c3810045003600680130022003c00480010036007c0978018803f4b74030401b800a053c009800d00120ee40028323217d00662a482e4801b004c008800f066200140a78279001a00640578001025e0b9413c800d00120014196816702c2014c09d8023014e00bc075826102b644ec0de838a80330014a0e82ab044e0182009c011001e004c0048019000205045dd82e48033002400081e1013e02845dd81f505c9004e0048279002e017c00280cf065a008c13081bc80230b5c00880170626003c16c801b000a09dc8148177043e1e4483483b7004609ec1388bbd002a090401a8017000a0c8c925401185ae001413b800f076e008c13d827120520b64060821f0f2241a4014801e801f0024055400b84e2003a004c001000a002c13b80d300220b7c1708063002634dc96e8009088e110c1ef841102262952009c001001609dc00882df01a6009c01040118026002c13b82730022006496e812f0062001419190450e7d00c600080050f3a017463d804710922f2a00cc0110016031c1398277000200148fa8013025e0b940bb854300aa180c00c803a8027004400284128023002c0028017088610440088017000a0c8c822817d0a8e2e5a008c02108ca02a2005c001000a004400982e100c6104c008800500f60f7c1f080010022) (q (ReplayFast.packedGroup 3 0xdd41c68381004a000c0218735075200ac1ca8a6d12b21c12001c005000e005c006800100c60b8413b905b02ee087c3c8906904e2003c13d92dd001a001400a824b0006375a003c011002605040a180090016468c16e800d0002001488e8021053621e400c827300fe006c50085f1000e103c2d9801c8037004c0218009001600448d182dd000a084a00cc279000a003488e940700020a6c43c826301920154301803b1402043c9f3802c80270044006800b0012468c0244011801a00da005c001001a0b8400482e304ee003c13d800b00860e04012873506ea0e3c0a0835d0d6a1fcc09e83a904fa51dc88287d70f9e) (ReplayFast.packedGroup 0 0xd0002001c03182e302560b841ae8009071e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33838 : (runProg 6 (evenMask 217) (s33838,get4 s33838 0) p33838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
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
  intro h18 h38 h40 h48 h76 h82 h84 h86 h88 h90 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33838 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R Z7809 u108 108),(R u1 Z3 1)⟩,⟨(R u15 Z766 15),(R Z5061 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1847 100),Z6124,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2815 63),(R Z7034 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z3879,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1145,(R Z5266 u84 84),Z1145,Z1145⟩,⟨Z2096,Z6460,Z2096,Z2096⟩,⟨(R u127 Z3061 127),Z7295,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4251 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1369,(R Z5656 u106 106),Z1369,Z1369⟩,⟨Z2326,Z6708,Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R Z7442 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4759 u38 38),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5835,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2544 49),(R Z6851 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3420,(R (R Z7680 u108 108) u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,Z7850,(R u65 Z26 65)⟩,⟨Z917,Z5135,Z917,Z917⟩,⟨(R Z1896 u38 38),Z6242,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2881 u24 24),Z7079,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3982 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5295 u84 84) u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2140,Z6538,Z2140,Z2140⟩,⟨Z3096,Z7334,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z447 65),Z4458,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1421 90),(R (R Z5718 u38 38) u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2355,Z6742,Z2355,Z2355⟩,⟨(R u127 Z3261 127),Z7575,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z690,(R Z4781 u84 84),Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5954,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2609 49),Z6882,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3506,Z7697,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3774,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z973 18),Z5170,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1955,Z6280,Z1955,Z1955⟩,⟨(R u113 Z2955 113),Z7120,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z276 86),Z4138,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1268 90),(R (R Z5474 u38 38) u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2156,Z6580,Z2156,Z2156⟩,⟨(R u63 Z3137 63),(R Z7357 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z4526 u106 106),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1465,Z5750,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6783,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7632 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z718,Z4848,Z718,Z718⟩,⟨Z1659,(R Z6010 u108 108),Z1659,Z1659⟩,⟨Z2678,(R Z6930 u118 118),Z2678,Z2678⟩,⟨Z3559,Z7727,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3843,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1051 86),(R (R Z5238 u38 38) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2024 u104 104),Z6340,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u90 Z3004 90),Z7151,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4210 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5601 u106 106),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2231,Z6664,Z2231,Z2231⟩,⟨Z3195,Z7396,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z594 76),(R Z4654 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1504,(R Z5808 u38 38),Z1504,Z1504⟩,⟨(R u113 Z2527 113),Z6828,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R Z7655 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z745 79),Z4877,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1751 100),Z6072,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2718 49),Z6978,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3619,(R Z7759 u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3690,(R Z7833 u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R Z5070 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6136,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u127 Z2834 127),Z7056,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z3885,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 Z1156 88),(R (R Z5279 u38 38) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2121,Z6478,Z2121,Z2121⟩,⟨Z3071,Z7303,Z3071,Z3071⟩⟩,⟨⟨Z406,Z4326,Z406,Z406⟩,⟨Z1388,(R (R Z5673 u38 38) u106 106),Z1388,Z1388⟩,⟨Z2330,Z6715,Z2330,Z2330⟩,⟨(R u127 Z3249 127),(R Z7448 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4765,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1541 86),(R Z5842 u106 106),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6869 u108 108),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3456,Z7684,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,(R Z5141 u106 106),Z934,Z934⟩,⟨Z1905,Z6250,Z1905,Z1905⟩,⟨Z2912,Z7106,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z233 65),Z4008,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,(R Z5301 u84 84),Z1235,Z1235⟩,⟨Z2144,(R Z6549 u108 108),Z2144,Z2144⟩,⟨Z3108,Z7339,Z3108,Z3108⟩⟩,⟨⟨Z455,(R Z4478 u38 38),Z455,Z455⟩,⟨Z1427,(R Z5724 u38 38),Z1427,Z1427⟩,⟨(R u48 Z2364 48),Z6747,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3266 63),Z7587,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z694,(R Z4806 u106 106),Z694,Z694⟩,⟨Z1618,Z5968,Z1618,Z1618⟩,⟨(R u113 Z2623 113),Z6890,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,(R Z7703 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R Z5175 u106 106),Z980,Z980⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6288 u118 118),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2965,(R Z7126 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u86 Z285 86),Z4158,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1287,(R Z5488 u106 106),Z1287,Z1287⟩,⟨Z2162,(R Z6596 u118 118),Z2162,Z2162⟩,⟨(R u127 Z3153 127),Z7374,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4544,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1482,(R Z5790 u38 38),Z1482,Z1482⟩,⟨(R u48 (R u40 Z2471 40) 48),Z6808,(R u48 (R u40 Z2471 40) 48),(R u48 (R u40 Z2471 40) 48)⟩,⟨Z3318,Z7639,Z3318,Z3318⟩⟩,⟨⟨Z722,Z4853,Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6022 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2685 100),(R Z6941 u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3575,Z7731,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1058 86),(R Z5246 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2029,Z6402,Z2029,Z2029⟩,⟨Z3018,(R Z7161 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z335 79),(R Z4222 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,(R (R Z5618 u38 38) u106 106),Z1341,Z1341⟩,⟨(R Z2240 u108 108),(R Z6674 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3201,Z7422,Z3201,Z3201⟩⟩,⟨⟨(R u76 Z605 76),(R Z4666 u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5815 u38 38),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2531 113),Z6833,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,(R Z7662 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z749 79),(R Z4884 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1783,(R Z6084 u108 108),Z1783,Z1783⟩,⟨(R u113 Z2743 113),(R Z6987 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3635,Z7765,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3704,(R Z7842 u118 118),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5100,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z6150 u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u127 Z2846 127),(R Z7063 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R Z3907 u84 84),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u88 Z1162 88),(R (R Z5285 u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2130 u106 106),Z6490,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3086,Z7321,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z423 1),Z4358,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1393,Z5684,Z1393,Z1393⟩,⟨Z2344,(R Z6726 u108 108),Z2344,Z2344⟩,⟨(R u127 Z3253 127),(R Z7479 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4771 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1545 90),(R Z5850 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2569 113),(R Z6874 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3488,Z7688,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨(R Z941 u17 17),(R (R Z5158 u38 38) u106 106),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1912,Z6260,Z1912,Z1912⟩,⟨(R u49 Z2930 49),Z7110,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z244,Z4028,Z244,Z244⟩,⟨(R (R Z1257 u17 17) u26 26),(R Z5311 u84 84),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2148,Z6556,Z2148,Z2148⟩,⟨Z3119,Z7343,Z3119,Z3119⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4494,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5729,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2384,Z6769,Z2384,Z2384⟩,⟨(R u63 Z3271 63),Z7604,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z702,Z4832,Z702,Z702⟩,⟨Z1629,Z5990,Z1629,Z1629⟩,⟨(R u113 Z2635 113),Z6898,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,(R Z7710 u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z995 u24 24),Z5185,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z1975 u118 118),Z6304,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2977,Z7131,Z2977,Z2977⟩⟩,⟨⟨Z291,Z4178,Z291,Z291⟩,⟨(R u90 Z1320 90),(R Z5493 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2197,(R Z6612 u108 108),Z2197,Z2197⟩,⟨(R u127 Z3164 127),(R Z7388 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4594 u38 38) u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1493,(R Z5795 u38 38),Z1493,Z1493⟩,⟨(R u49 Z2511 49),Z6818,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3323,Z7643,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z728 15),Z4858,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6030,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z6968,Z2700,Z2700⟩,⟨Z3591,Z7745,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3862,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5255 u84 84),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z6430 u108 108),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u63 Z3036 63),(R (R Z7165 u108 108) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4232 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1350,Z5626,Z1350,Z1350⟩,⟨(R u48 Z2248 48),(R (R Z6682 u108 108) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3219,(R Z7429 u108 108),Z3219,Z3219⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4688,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1529,(R Z5820 u106 106),Z1529,Z1529⟩,⟨(R u113 Z2535 113),(R Z6837 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,Z7666,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z753 79),Z4891,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1789 u36 36),(R Z6096 u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2755,Z6991,Z2755,Z2755⟩,⟨Z3642,(R Z7787 u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R (R Z7846 u108 108) u118 118),(R u65 Z21 65)⟩,⟨(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),Z5125,(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26)⟩,⟨Z1886,(R Z6164 u118 118),Z1886,Z1886⟩,⟨(R u127 Z2852 127),Z7067,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3939 u38 38),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1181,(R Z5290 u84 84),Z1181,Z1181⟩,⟨Z2135,(R Z6514 u108 108),Z2135,Z2135⟩,⟨Z3092,(R Z7330 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z437 65),Z4426,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,(R Z5692 u106 106),Z1403,Z1403⟩,⟨(R u48 Z2349 48),Z6732,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3257 127),(R Z7488 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z683,(R Z4776 u84 84),Z683,Z683⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5867,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6878,Z2594,Z2594⟩,⟨Z3495,Z7693,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R Z5163 u38 38),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,Z6272,Z1919,Z1919⟩,⟨(R u113 Z2946 113),(R Z7116 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4122 u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u90 Z1262 90),(R Z5455 u38 38),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2152,(R Z6564 u118 118),Z2152,Z2152⟩,⟨(R Z3123 u108 108),Z7350,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u76 Z486 76),Z4511,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1454,(R Z5736 u106 106),Z1454,Z1454⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6777 u118 118),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3291 127),(R Z7626 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z712,(R Z4840 u38 38),Z712,Z712⟩,⟨Z1645,Z5998,Z1645,Z1645⟩,⟨Z2665,Z6920,Z2665,Z2665⟩,⟨Z3542,(R Z7723 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z5215 u84 84) u106 106),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z1989,Z6328,Z1989,Z1989⟩,⟨(R Z2991 u26 26),(R Z7135 u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z300,(R Z4202 u84 84),Z300,Z300⟩,⟨(R u90 Z1327 90),Z5596,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2210 u47 47),Z6628,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3177,Z7392,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),Z4628,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1497,(R (R Z5800 u38 38) u106 106),Z1497,Z1497⟩,⟨(R u49 Z2521 49),(R Z6824 u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3327,Z7649,Z3327,Z3327⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4873 u38 38),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6054,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2707 49),Z6973,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,Z7755,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5260 u84 84),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2086,Z6446,Z2086,Z2086⟩,⟨(R u127 Z3050 127),(R Z7170 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4243 u84 84),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1361,(R Z5636 u106 106),Z1361,Z1361⟩,⟨(R Z2316 u47 47),Z6692,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3227 u118 118),Z7434,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z618,Z4730,Z618,Z618⟩,⟨(R u90 Z1533 90),Z5825,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2540 113),Z6844,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R Z7676 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z758,Z4897,Z758,Z758⟩,⟨(R u100 Z1799 100),Z6108,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7028 u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3651,(R Z7794 u118 118),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,(R (R Z7810 u108 108) u118 118),(R u1 Z4 1)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z5062 u84 84),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u100 Z1848 100),Z6126,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2821 63),Z7035,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z164 u36 36),Z3880,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1150 u24 24),(R Z5267 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2102,Z6470,Z2102,Z2102⟩,⟨(R u127 Z3062 127),Z7296,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4252 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1375,Z5660,Z1375,Z1375⟩,⟨Z2327,(R Z6710 u118 118),Z2327,Z2327⟩,⟨(R u63 Z3241 63),Z7443,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4760,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1538 90),Z5836,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6858 u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3427,(R Z7681 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R Z7851 u118 118),(R u65 Z27 65)⟩,⟨Z922,Z5136,Z922,Z922⟩,⟨Z1899,Z6244,Z1899,Z1899⟩,⟨(R u88 Z2892 88),Z7081,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z226 65),Z3998,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5296 u84 84) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2141,Z6540,Z2141,Z2141⟩,⟨Z3097,Z7335,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z449 65),Z4462,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5719 u38 38),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2358,(R Z6743 u108 108),Z2358,Z2358⟩,⟨(R u127 Z3263 127),Z7577,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z691,(R Z4782 u84 84),Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5958,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6883 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3508,(R Z7700 u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z974 18),Z5171,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1957,Z6282,Z1957,Z1957⟩,⟨(R u113 Z2956 113),(R Z7123 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z281 86),Z4142,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1271 90),(R Z5478 u38 38),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2157,(R Z6584 u108 108),Z2157,Z2157⟩,⟨(R u63 Z3140 63),Z7359,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4530,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1467,Z5751,Z1467,Z1467⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6789,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),Z7633,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z719,(R Z4850 u38 38),Z719,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6012 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2679 100),Z6931,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3560,(R Z7728 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z113,Z3847,Z113,Z113⟩,⟨(R u86 Z1052 86),(R Z5239 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2025 u104 104),(R Z6344 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u90 Z3006 90),(R Z7158 u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4211 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5605,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2236 u108 108),(R Z6668 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3196,(R Z7397 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u76 Z599 76),(R Z4662 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1510,(R Z5809 u38 38),Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z6829,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3353,Z7656,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z746 79),Z4881,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1763 u106 106),Z6078,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2719 49),Z6979,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,(R Z7760 u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R Z7836 u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z787 79),(R Z5071 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6140,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u127 Z2837 127),Z7057,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u100 Z174 100),Z3886,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u88 Z1158 88),(R (R Z5282 u38 38) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2122,Z6480,Z2122,Z2122⟩,⟨Z3074,Z7304,Z3074,Z3074⟩⟩,⟨⟨(R u1 Z414 1),(R Z4334 u38 38),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,(R Z5677 u38 38),Z1389,Z1389⟩,⟨Z2339,Z6719,Z2339,Z2339⟩,⟨(R u127 Z3250 127),Z7450,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4766,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1542,(R Z5844 u106 106),Z1542,Z1542⟩,⟨(R u49 Z2549 49),Z6870,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,(R Z7685 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z5145,Z935,Z935⟩,⟨Z1906,Z6254,Z1906,Z1906⟩,⟨(R u49 Z2920 49),Z7107,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4014 u38 38),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1247,(R Z5304 u84 84),Z1247,Z1247⟩,⟨Z2145,(R Z6550 u108 108),Z2145,Z2145⟩,⟨Z3112,Z7340,Z3112,Z3112⟩⟩,⟨⟨Z459,Z4482,Z459,Z459⟩,⟨(R u76 Z1430 76),(R Z5725 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2367,Z6764,Z2367,Z2367⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7592 u108 108),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z695,Z4826,Z695,Z695⟩,⟨Z1619,Z5972,Z1619,Z1619⟩,⟨(R u113 Z2624 113),Z6891,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3521,(R Z7707 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z984 18),(R Z5176 u106 106),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R Z1972 u104 104),Z6290,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2966,Z7127,Z2966,Z2966⟩⟩,⟨⟨(R u86 Z287 86),(R Z4162 u106 106),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 Z1315 90),(R Z5489 u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2189,Z6600,Z2189,Z2189⟩,⟨(R u127 Z3154 127),(R Z7375 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z536 u12 12),Z4546,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1490,(R Z5791 u38 38),Z1490,Z1490⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6814,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3320,Z7640,Z3320,Z3320⟩⟩,⟨⟨Z723,Z4854,Z723,Z723⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6024 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2687 100),Z6943,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3579,(R Z7736 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1059 86),(R Z5247 u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6410,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u63 Z3024 63),Z7162,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4224 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,(R Z5622 u38 38),Z1343,Z1343⟩,⟨Z2241,(R Z6676 u108 108),Z2241,Z2241⟩,⟨Z3209,Z7423,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z608 76),(R Z4668 u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5816 u38 38),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2532 113),(R Z6834 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,Z7663,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z750 79),(R Z4886 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1785,Z6088,Z1785,Z1785⟩,⟨(R u113 Z2744 113),Z6988,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3637,(R Z7766 u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3708,(R Z7843 u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5115,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z6152 u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u127 Z2847 127),Z7064,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z194,Z3915,Z194,Z194⟩,⟨Z1167,(R Z5286 u84 84),Z1167,Z1167⟩,⟨(R Z2131 u106 106),Z6492,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3087,Z7322,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z424 1),Z4362,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1394,Z5685,Z1394,Z1394⟩,⟨Z2345,Z6727,Z2345,Z2345⟩,⟨(R u127 Z3254 127),Z7483,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,(R Z4772 u84 84),Z669,Z669⟩,⟨(R u86 Z1546 86),(R Z5851 u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2570 113),(R Z6875 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3489,Z7689,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z960,(R Z5159 u38 38),Z960,Z960⟩,⟨Z1913,Z6262,Z1913,Z1913⟩,⟨(R u49 Z2932 49),(R Z7113 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,Z4038,Z247,Z247⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z5312 u84 84),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2149,Z6558,Z2149,Z2149⟩,⟨(R Z3120 u108 108),Z7345,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4502,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u76 Z1439 76),Z5730,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2394,(R Z6774 u108 108),Z2394,Z2394⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7611,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z704,Z4833,Z704,Z704⟩,⟨(R Z1630 u24 24),Z5992,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),Z6900,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R Z7718 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3814,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1023,Z5186,Z1023,Z1023⟩,⟨(R (R Z1976 u104 104) u118 118),Z6310,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z2987 u26 26),(R Z7132 u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u86 Z292 86),Z4182,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u90 Z1321 90),Z5587,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2198,Z6616,Z2198,Z2198⟩,⟨(R u127 Z3165 127),(R Z7389 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4602 u38 38),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1494,(R (R Z5796 u38 38) u106 106),Z1494,Z1494⟩,⟨(R u49 Z2514 49),Z6819,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,Z7646,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),(R Z4868 u38 38),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,Z6032,Z1712,Z1712⟩,⟨(R u49 Z2701 49),Z6970,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3602,(R Z7746 u118 118),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5256 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z6436,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u63 Z3037 63),(R Z7166 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4234 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1355,Z5627,Z1355,Z1355⟩,⟨(R u48 Z2254 48),(R (R Z6684 u108 108) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3222,Z7430,Z3222,Z3222⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4706,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1530,(R Z5821 u106 106),Z1530,Z1530⟩,⟨(R u113 Z2536 113),Z6838,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3392,(R Z7673 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z754 79),Z4892,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1796 100),Z6098,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2774 u38 38),(R Z6996 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3644,(R (R Z7789 u108 108) u118 118),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R Z7847 u108 108),(R u65 Z22 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z5129 u38 38),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1887,Z6166,Z1887,Z1887⟩,⟨Z2855,Z7070,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z211 1),(R Z3947 u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5291 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2137,Z6524,Z2137,Z2137⟩,⟨Z3093,Z7331,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z440 65),(R Z4434 u38 38),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z5706,Z1412,Z1412⟩,⟨(R u48 Z2351 48),Z6736,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3258 127),Z7568,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z685,(R (R Z4777 u84 84) u106 106),Z685,Z685⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5868,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6879 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3496,Z7694,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3769,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R Z5164 u38 38),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1920,(R Z6274 u108 108),Z1920,Z1920⟩,⟨(R u113 Z2947 113),Z7117,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4123 u84 84),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u90 Z1264 90),(R Z5457 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2153,Z6566,Z2153,Z2153⟩,⟨Z3124,(R Z7351 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4518 u38 38),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1455,(R Z5737 u106 106),Z1455,Z1455⟩,⟨(R Z2398 u112 112),Z6778,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3292 127),Z7629,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z715,Z4843,Z715,Z715⟩,⟨(R u88 Z1649 88),Z6000,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2668 u36 36),Z6922,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3543,(R Z7724 u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z5219 u84 84),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z1990,(R Z6330 u108 108),Z1990,Z1990⟩,⟨Z2992,Z7136,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z308 15),(R Z4204 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1330 90),Z5597,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2212 u47 47),(R Z6654 u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3188,(R Z7393 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z556 79),Z4638,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,(R (R Z5801 u38 38) u106 106),Z1499,Z1499⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6825,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3328,(R Z7650 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z742 79),(R Z4874 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1736 u36 36),Z6062,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2712 49),Z6974,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3616,Z7756,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z147,Z3873,Z147,Z147⟩,⟨Z1129,(R (R Z5261 u84 84) u106 106),Z1129,Z1129⟩,⟨Z2089,Z6448,Z2089,Z2089⟩,⟨(R u127 Z3051 127),Z7171,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4246 u84 84),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1363,Z5644,Z1363,Z1363⟩,⟨(R Z2317 u47 47),(R Z6696 u118 118),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R Z3228 u118 118),(R Z7439 u108 108),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4751 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1534 86),Z5826,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2541,Z6845,Z2541,Z2541⟩,⟨Z3412,Z7677,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z760 15),Z4901,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1800 100),Z6112,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7029 u108 108) u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3661,Z7795,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,Z7816,(R u1 Z5 1)⟩,⟨(R u48 (R u15 Z768 15) 48),(R (R Z5064 u38 38) u84 84),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u100 Z1854 100),Z6130,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2824 63),(R Z7036 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z3881,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1153 u24 24),(R (R Z5277 u38 38) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2107,(R Z6474 u108 108),Z2107,Z2107⟩,⟨(R u127 Z3063 127),Z7297,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4318,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1376,Z5661,Z1376,Z1376⟩,⟨Z2328,(R Z6712 u118 118),Z2328,Z2328⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7444,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4761 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1539 90),(R Z5838 u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2546 49),Z6859,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,Z7682,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R Z7852 u118 118),(R u65 Z28 65)⟩,⟨Z923,(R Z5139 u38 38),Z923,Z923⟩,⟨Z1900,Z6246,Z1900,Z1900⟩,⟨(R u88 Z2903 88),Z7096,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z227 65),Z4002,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5297 u84 84) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2142,Z6546,Z2142,Z2142⟩,⟨Z3099,Z7337,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z450 65),Z4466,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1424 90),(R Z5722 u38 38),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u48 Z2360 48),Z6744,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3264,(R Z7583 u108 108),Z3264,Z3264⟩⟩,⟨⟨Z692,(R Z4783 u84 84),Z692,Z692⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5960,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),Z6885,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3512,Z7701,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3794,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z978,(R Z5172 u106 106),Z978,Z978⟩,⟨Z1959,Z6284,Z1959,Z1959⟩,⟨(R u113 Z2958 113),Z7124,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z282,Z4146,Z282,Z282⟩,⟨Z1273,(R Z5480 u38 38),Z1273,Z1273⟩,⟨Z2158,Z6588,Z2158,Z2158⟩,⟨(R u127 Z3151 127),(R Z7360 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,Z4534,Z512,Z512⟩,⟨Z1470,Z5752,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6790,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3316 u112 112),Z7637,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z720,Z4851,Z720,Z720⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6016,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2681 100),Z6934,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3561,Z7729,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1053 86),(R (R Z5240 u84 84) u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2027 u104 104),Z6346,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u90 Z3009 90),Z7159,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4212 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5607,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2237 u108 108),Z6670,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3197,Z7412,Z3197,Z3197⟩⟩,⟨⟨(R u76 Z602 76),(R Z4663 u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1516,(R Z5810 u38 38),Z1516,Z1516⟩,⟨(R u113 Z2529 113),Z6830,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,Z7657,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z747 79),Z4882,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,Z6080,Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R Z6980 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3632,(R (R Z7761 u108 108) u118 118),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3697,Z7839,(R u1 Z11 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z5072 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6146,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u127 Z2840 127),Z7058,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3895,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u88 Z1159 88),(R (R Z5283 u38 38) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2125,(R Z6486 u118 118),Z2125,Z2125⟩,⟨Z3079,(R Z7305 u118 118),Z3079,Z3079⟩⟩,⟨⟨(R u1 Z415 1),(R Z4342 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,(R Z5678 u38 38),Z1390,Z1390⟩,⟨Z2342,Z6720,Z2342,Z2342⟩,⟨(R u127 Z3251 127),(R Z7451 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4767,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5845 u106 106),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6871,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3460,Z7686,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,Z5146,Z936,Z936⟩,⟨Z1907,Z6256,Z1907,Z1907⟩,⟨(R u49 Z2921 49),Z7108,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4018,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1248,(R Z5305 u84 84),Z1248,Z1248⟩,⟨Z2146,(R Z6552 u108 108),Z2146,Z2146⟩,⟨Z3115,(R Z7341 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4486 u106 106),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5726,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2382,Z6767,Z2382,Z2382⟩,⟨(R u63 Z3268 63),(R Z7595 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z696,Z4827,Z696,Z696⟩,⟨(R Z1627 u24 24),Z5982,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),(R Z6896 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3522,Z7708,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z985 18),(R Z5177 u106 106),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6292,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2968,Z7128,Z2968,Z2968⟩⟩,⟨⟨(R u86 Z289 86),Z4166,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u90 Z1317 90),(R Z5491 u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2191,Z6608,Z2191,Z2191⟩,⟨(R u127 Z3162 127),Z7385,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4550,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1491,(R Z5793 u38 38),Z1491,Z1491⟩,⟨(R u49 Z2509 49),Z6815,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3321,(R Z7641 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z726 15),Z4856,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6026,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2690 100),Z6959,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3585,Z7740,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,(R (R Z5249 u38 38) u84 84),Z1063,Z1063⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6412,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u63 Z3025 63),(R Z7163 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4228 u84 84) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1344,(R Z5623 u38 38),Z1344,Z1344⟩,⟨(R u48 Z2243 48),(R Z6678 u108 108),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3210,Z7424,Z3210,Z3210⟩⟩,⟨⟨(R u76 Z612 76),(R Z4670 u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u90 Z1527 90),(R Z5817 u106 106),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2533 113),Z6835,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3376,Z7664,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z751 79),(R Z4887 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1786 u36 36),Z6092,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2745 113),Z6989,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3639,Z7767,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R (R Z7844 u108 108) u118 118),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5116,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z6156,Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z7065,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3923,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1168,(R Z5287 u84 84),Z1168,Z1168⟩,⟨(R Z2133 u106 106),Z6494,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3088,Z7324,Z3088,Z3088⟩⟩,⟨⟨(R u1 Z426 1),Z4366,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1399,Z5686,Z1399,Z1399⟩,⟨Z2347,Z6728,Z2347,Z2347⟩,⟨(R u127 Z3255 127),(R Z7486 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z671,(R Z4773 u84 84),Z671,Z671⟩,⟨Z1553,(R Z5852 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2575 113),(R (R Z6876 u108 108) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,Z7691,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R Z5160 u38 38),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1917,Z6264,Z1917,Z1917⟩,⟨(R u113 Z2940 113),Z7114,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z268 u22 22),Z4042,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5452,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2150,Z6560,Z2150,Z2150⟩,⟨(R Z3121 u108 108),(R Z7348 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z484 u26 26),Z4506,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1447,Z5731,Z1447,Z1447⟩,⟨(R (R Z2395 u106 106) u112 112),Z6775,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3273 63),Z7622,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z706,Z4836,Z706,Z706⟩,⟨(R Z1631 u24 24),Z5994,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2645,Z6917,Z2645,Z2645⟩,⟨Z3538,Z7719,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,⟨Z1037,Z5191,Z1037,Z1037⟩,⟨Z1977,Z6312,Z1977,Z1977⟩,⟨(R Z2989 u26 26),Z7133,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u86 Z293 86),Z4186,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u90 Z1324 90),(R Z5589 u38 38),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2203,Z6620,Z2203,Z2203⟩,⟨(R u127 Z3166 127),(R (R Z7390 u108 108) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4611 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1495,(R (R Z5797 u38 38) u106 106),Z1495,Z1495⟩,⟨(R u49 Z2515 49),Z6821,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,(R Z7647 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4869 u38 38) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6038,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2705 49),Z6971,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3613,Z7747,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1110 86),(R Z5257 u84 84),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨(R u127 Z3045 127),Z7167,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,(R Z4236 u84 84),Z349,Z349⟩,⟨Z1356,Z5630,Z1356,Z1356⟩,⟨Z2295,(R Z6686 u108 108),Z2295,Z2295⟩,⟨(R Z3224 u118 118),Z7431,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4722,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5822 u106 106),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2537 113),Z6842,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3393,Z7674,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z755 79),Z4895,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1797 100),Z6100,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2775 u22 22),Z6998,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3645,(R Z7790 u108 108),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R (R Z7848 u108 108) u118 118),(R u65 Z24 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u26 26),Z5130,(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,⟨(R Z1892 u38 38),Z6168,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2859,Z7071,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z213 1),Z3978,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5292 u84 84) u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2138,(R Z6526 u118 118),Z2138,Z2138⟩,⟨Z3094,Z7332,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z441 65),Z4438,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5707,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u48 Z2352 48),Z6737,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3259 127),(R Z7573 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z688,(R Z4778 u84 84),Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5872,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6880,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,(R Z7695 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3771,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z969,(R Z5165 u106 106),Z969,Z969⟩,⟨Z1922,(R Z6276 u108 108),Z1922,Z1922⟩,⟨(R u113 Z2952 113),Z7118,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4124 u84 84),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1265 90),Z5462,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2154,Z6568,Z2154,Z2154⟩,⟨(R u63 Z3127 63),Z7352,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4522,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1456,Z5740,Z1456,Z1456⟩,⟨(R Z2399 u106 106),Z6781,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3294 127),(R Z7630 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z716,Z4846,Z716,Z716⟩,⟨(R u88 Z1650 88),Z6006,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2670 u36 36),(R Z6927 u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3553,(R (R Z7725 u108 108) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5235 u84 84),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2003 u47 47),(R Z6332 u108 108),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u90 Z2995 90),(R Z7140 u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4206 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1333 90),(R Z5599 u38 38),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2214 u47 47),(R Z6656 u108 108),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3190,Z7394,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z557 79),Z4646,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,(R Z5804 u38 38),Z1500,Z1500⟩,⟨(R u113 Z2525 113),Z6826,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3342,Z7651,Z3342,Z3342⟩⟩,⟨⟨(R u79 Z743 79),(R Z4875 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1737 u38 38),Z6064,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2713 49),Z6976,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3617,(R Z7757 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z153,Z3874,Z153,Z153⟩,⟨Z1141,(R Z5262 u84 84),Z1141,Z1141⟩,⟨Z2093,Z6454,Z2093,Z2093⟩,⟨(R u127 Z3056 127),(R Z7172 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4248 u84 84),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1364,(R Z5654 u38 38),Z1364,Z1364⟩,⟨(R Z2318 u47 47),Z6700,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3229 u118 118),Z7440,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),Z4756,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1535 86),Z5829,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2542 49),(R Z6846 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3417,(R Z7678 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z761 15),Z4902,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1801 100),Z6120,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7030 u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3663,(R Z7796 u118 118),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3686,(R Z7817 u118 118),(R u1 Z7 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R (R Z5066 u84 84) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1860 100),Z6132,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2826 63),Z7053,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z3884,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1154 u24 24),(R (R (R Z5278 u38 38) u84 84) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2108,(R Z6476 u108 108),Z2108,Z2108⟩,⟨Z3068,Z7301,Z3068,Z3068⟩⟩,⟨⟨(R Z401 u104 104),Z4322,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1382,(R Z5672 u38 38),Z1382,Z1382⟩,⟨Z2329,Z6713,Z2329,Z2329⟩,⟨(R u127 Z3248 127),Z7445,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4763,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u86 Z1540 86),(R Z5840 u106 106),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2547 49),Z6860,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R Z7683 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z924,Z5140,Z924,Z924⟩,⟨Z1901,Z6248,Z1901,Z1901⟩,⟨(R (R Z2906 u104 104) u118 118),Z7097,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4006,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5300 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2143,Z6548,Z2143,Z2143⟩,⟨Z3106,(R Z7338 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z452 65),Z4470,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1426 76),(R Z5723 u38 38),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u48 Z2361 48),Z6745,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3265 63),(R Z7586 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z693,(R Z4804 u38 38),Z693,Z693⟩,⟨Z1606,Z5966,Z1606,Z1606⟩,⟨(R u113 Z2622 113),Z6889,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3514,Z7702,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,(R Z5173 u106 106),Z979,Z979⟩,⟨Z1968,(R Z6286 u118 118),Z1968,Z1968⟩,⟨Z2961,Z7125,Z2961,Z2961⟩⟩,⟨⟨(R u86 Z283 86),(R Z4154 u38 38),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1280,(R Z5481 u106 106),Z1280,Z1280⟩,⟨Z2159,Z6592,Z2159,Z2159⟩,⟨(R u127 Z3152 127),Z7361,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4542,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1471,(R (R Z5789 u38 38) u106 106),Z1471,Z1471⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6807,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3317,(R Z7638 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z721,(R Z4852 u106 106),Z721,Z721⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6020,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2684,Z6935,Z2684,Z2684⟩,⟨Z3572,(R Z7730 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1057 86),(R Z5244 u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2028 u104 104),Z6348,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3012 u106 106),Z7160,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4218 u38 38) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5617 u38 38),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R Z2238 u108 108),Z6672,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3200,Z7420,Z3200,Z3200⟩⟩,⟨⟨(R u76 Z603 76),(R Z4664 u106 106),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5814 u38 38),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2530 113),Z6831,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R Z7658 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z748 79),(R Z4883 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1782,(R Z6082 u108 108),Z1782,Z1782⟩,⟨(R u113 Z2739 113),Z6981,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3633,(R Z7762 u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3703,Z7841,(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z5090,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6148,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u127 Z2841 127),Z7062,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3903,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u88 Z1161 88),(R (R Z5284 u38 38) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2128,(R Z6488 u118 118),Z2128,Z2128⟩,⟨Z3085,Z7306,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z420 1),Z4350,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1392,(R Z5679 u38 38),Z1392,Z1392⟩,⟨Z2343,Z6721,Z2343,Z2343⟩,⟨(R u127 Z3252 127),Z7465,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4769 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5846 u106 106),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6873,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3465,(R Z7687 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u17 17),(R Z5157 u38 38),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1911,Z6258,Z1911,Z1911⟩,⟨(R u49 Z2927 49),Z7109,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4024 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z5310 u84 84),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2147,Z6554,Z2147,Z2147⟩,⟨(R Z3118 u108 108),Z7342,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z481 u12 12),Z4490,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u90 Z1433 90),Z5727,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2383,Z6768,Z2383,Z2383⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7596,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z697,(R Z4829 u38 38),Z697,Z697⟩,⟨(R Z1628 u24 24),Z5986,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2633 113),Z6897,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,Z7709,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 Z986 18),Z5181,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6302,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2976,Z7129,Z2976,Z2976⟩⟩,⟨⟨(R u86 Z290 86),Z4170,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u90 Z1318 90),(R Z5492 u106 106),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2193,(R Z6610 u108 108),Z2193,Z2193⟩,⟨(R u127 Z3163 127),Z7387,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4591 u38 38),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1492,(R Z5794 u38 38),Z1492,Z1492⟩,⟨(R u49 Z2510 49),Z6817,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3322,Z7642,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z727 15),Z4857,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6028,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2695 u84 84),Z6967,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3589,(R Z7743 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1075,(R (R Z5251 u84 84) u106 106),Z1075,Z1075⟩,⟨(R u40 Z2040 40),Z6416,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3031 63),(R Z7164 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4230 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1349,(R Z5624 u38 38),Z1349,Z1349⟩,⟨Z2245,(R Z6680 u108 108),Z2245,Z2245⟩,⟨Z3215,Z7426,Z3215,Z3215⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4684,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u86 Z1528 86),(R Z5818 u106 106),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2534 113),Z6836,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,(R Z7665 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z752 79),(R Z4888 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1788 u36 36),(R Z6094 u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2750 u118 118),(R Z6990 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3641,(R Z7768 u118 118),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R Z7845 u108 108),(R u65 Z20 65)⟩,⟨(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R Z5118 u38 38),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26)⟩,⟨Z1885,Z6160,Z1885,Z1885⟩,⟨(R u127 Z2850 127),(R Z7066 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3931,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1174,(R Z5289 u84 84),Z1174,Z1174⟩,⟨(R Z2134 u106 106),Z6500,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3091,Z7328,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z434 65),Z4422,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R Z5690 u106 106),Z1401,Z1401⟩,⟨Z2348,(R Z6729 u118 118),Z2348,Z2348⟩,⟨(R u127 Z3256 127),Z7487,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z682,(R (R Z4775 u38 38) u84 84),Z682,Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5854,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6877 u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3493,(R Z7692 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3765,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z965 u84 84),(R Z5162 u38 38),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1918,Z6270,Z1918,Z1918⟩,⟨(R u113 Z2943 113),Z7115,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4046,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1261 u17 17),Z5453,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2151,(R Z6562 u118 118),Z2151,Z2151⟩,⟨(R Z3122 u108 108),Z7349,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4510,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1452,(R Z5735 u106 106),Z1452,Z1452⟩,⟨(R (R Z2396 u106 106) u112 112),Z6776,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7623 u108 108),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z710,Z4838,Z710,Z710⟩,⟨(R u88 Z1643 88),Z5996,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2647,Z6919,Z2647,Z2647⟩,⟨Z3540,Z7722,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1038,Z5192,Z1038,Z1038⟩,⟨(R u40 Z1978 40),Z6316,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2990 u26 26),Z7134,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z295,(R Z4194 u84 84),Z295,Z295⟩,⟨(R u90 Z1326 90),Z5595,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2204,(R Z6624 u118 118),Z2204,Z2204⟩,⟨Z3175,(R Z7391 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),(R Z4618 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1496,(R (R Z5799 u38 38) u106 106),Z1496,Z1496⟩,⟨(R u49 Z2518 49),Z6823,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,Z7648,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z735 15),(R Z4870 u38 38),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6040,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),Z6972,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,(R Z7754 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z5259 u38 38) u84 84),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2084,(R Z6444 u118 118),Z2084,Z2084⟩,⟨(R u127 Z3049 127),Z7169,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,(R Z4242 u84 84),Z353,Z353⟩,⟨Z1357,(R Z5635 u106 106),Z1357,Z1357⟩,⟨Z2300,(R Z6688 u108 108),Z2300,Z2300⟩,⟨(R Z3225 u118 118),(R Z7432 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4726,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u90 Z1532 90),Z5823,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2538 113),(R Z6843 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,Z7675,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z757 79),Z4896,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1798 100),Z6106,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7027 u108 108),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3649,Z7793,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7849 u118 118),(R u65 Z25 65)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R Z5131 u106 106),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨(R Z1894 u38 38),Z6234,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u40 Z2871 40),Z7072,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z221 65),Z3980,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5293 u84 84) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2139,Z6536,Z2139,Z2139⟩,⟨Z3095,Z7333,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z446 65),Z4450,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1416 u26 26),(R Z5717 u38 38),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2354,Z6738,Z2354,Z2354⟩,⟨(R u127 Z3260 127),Z7574,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z689,(R Z4779 u84 84),Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5938,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2607 49),(R Z6881 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3505,Z7696,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z972 18),Z5169,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1923,Z6278,Z1923,Z1923⟩,⟨(R u113 Z2953 113),Z7119,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4130,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 Z1267 90),(R Z5473 u38 38),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2155,Z6572,Z2155,Z2155⟩,⟨(R u63 Z3128 63),Z7356,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4524,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1464,Z5744,Z1464,Z1464⟩,⟨(R (R Z2400 u106 106) u112 112),Z6782,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3295 127),Z7631,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z717,Z4847,Z717,Z717⟩,⟨Z1655,Z6008,Z1655,Z1655⟩,⟨(R Z2671 u36 36),Z6929,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3557,(R Z7726 u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3842,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z5236 u84 84),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2016,Z6336,Z2016,Z2016⟩,⟨(R u90 Z2998 90),Z7144,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4208 u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5600,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2229,Z6660,Z2229,Z2229⟩,⟨Z3194,(R Z7395 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u76 Z593 76),(R Z4652 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1503,(R Z5805 u38 38),Z1503,Z1503⟩,⟨(R u113 Z2526 113),(R Z6827 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,Z7652,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),(R Z4876 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1750 100),Z6068,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2717 49),(R Z6977 u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3618,Z7758,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3875,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1142,(R Z5265 u84 84),Z1142,Z1142⟩,⟨Z2095,Z6456,Z2095,Z2095⟩,⟨(R u127 Z3057 127),Z7294,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4250 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1366,Z5655,Z1366,Z1366⟩,⟨(R Z2319 u47 47),(R Z6704 u118 118),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3233 63),Z7441,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4757,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1536,Z5830,Z1536,Z1536⟩,⟨(R u49 Z2543 49),Z6847,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3418,(R Z7679 u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5060 u84 84),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1817,Z6122,Z1817,Z1817⟩,⟨(R u63 Z2811 63),Z7031,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3665,(R Z7808 u108 108),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33838 ok33838)
