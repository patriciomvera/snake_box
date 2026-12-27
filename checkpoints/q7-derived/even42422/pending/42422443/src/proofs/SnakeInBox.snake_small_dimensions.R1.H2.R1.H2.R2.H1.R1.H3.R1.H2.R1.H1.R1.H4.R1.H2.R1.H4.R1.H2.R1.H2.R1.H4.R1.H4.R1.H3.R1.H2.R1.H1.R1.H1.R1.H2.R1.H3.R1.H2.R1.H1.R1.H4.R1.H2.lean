import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s24255 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080977171206242382) (lf 57349) (lf 57349)) (node (lf 127005338443943) (lf 122605479460884) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929188018558074372242) (lf 7305649324896429572116) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255135803) (lf 909834883848290372) (lf 8255135803) (lf 8255135803))) (node (node (lf 11342585993) (lf 7822347314543632957468) (lf 11342585993) (lf 11342585993)) (node (lf 1466419) (lf 101161445752888) (lf 1466419) (lf 1466419)) (node (lf 6510321693) (lf 6789149506826970382372) (lf 6510321693) (lf 6510321693)) (lf 2105569)) (node (node (lf 12013723795) (lf 117661971955796) (lf 12013723795) (lf 12013723795)) (node (lf 846779546229620890) (lf 8707493781512778776584) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1941733) (lf 6936777503711955402790) (lf 1941733) (lf 1941733)) (lf 3359035)) (node (node (lf 103914654638221) (lf 9150593983432754987092) (lf 103914654638221) (lf 103914654638221)) (node (lf 981897982089117834) (lf 6936714439023520940044) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946281) (lf 1062958370958917680) (lf 62129856946281) (lf 62129856946281)) (lf 3539325))) (node (node (node (lf 1335435) (lf 8855193839290336739344) (lf 1335435) (lf 1335435)) (node (lf 57728185999399) (lf 90166933577764) (lf 57728185999399) (lf 57728185999399)) (node (lf 14295916741) (lf 909808493555744788) (lf 14295916741) (lf 14295916741)) (node (lf 14020102025498287898684) (lf 990902975675990090) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 9887580933094851559428) (lf 131952670539816) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538661834773) (lf 990899676537126980) (lf 33538661834773) (lf 33538661834773)) (node (lf 1008927827197329564) (lf 846766893926055972) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3490065)) (node (node (lf 116558702747794) (lf 138554572243056) (lf 116558702747794) (lf 116558702747794)) (node (lf 516143) (lf 738665112659066888) (lf 516143) (lf 516143)) (node (lf 1108016365720617126) (lf 8707773021182350671910) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359055)) (node (node (lf 1319067) (lf 122604673695752) (lf 1319067) (lf 1319067)) (node (lf 5436383245) (lf 765688909446594572) (lf 5436383245) (lf 5436383245)) (node (lf 7718199347) (lf 8707691962986127622194) (lf 7718199347) (lf 7718199347)) (lf 10940022812))) (node (node (node (lf 11074084997) (lf 927820693310439440) (lf 11074084997) (lf 11074084997)) (node (lf 101166412513444) (lf 122606955397162) (lf 101166412513444) (lf 101166412513444)) (node (lf 6510272597) (lf 7453313349478921994260) (lf 6510272597) (lf 6510272597)) (lf 1056863)) (node (node (lf 13892722831) (lf 8855419032465845207080) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669491) (lf 122609103142986) (lf 135802102669491) (lf 135802102669491)) (node (lf 140752589668572) (lf 828752498369429540) (lf 140752589668572) (lf 140752589668572)) (lf 3490079)) (node (node (lf 466965) (lf 981897974504865844) (lf 466965) (lf 466965)) (node (lf 1613893) (lf 801715507442368520) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 882798992432857130) (lf 15906726059) (lf 15906726059)) (lf 3440993)) (node (node (lf 794657) (lf 1004384090159480844) (lf 794657) (lf 794657)) (node (lf 1071978770998051014) (lf 828739302619283468) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16711983317) (lf 7231970454783723536440) (lf 16711983317) (lf 16711983317)) (lf 13825761358))) (node (node (node (lf 13355786375) (lf 92369446043676) (lf 13355786375) (lf 13355786375)) (node (lf 26941189349391) (lf 129757338239024) (lf 26941189349391) (lf 26941189349391)) (node (lf 120410684874907) (lf 8707745989688981749780) (lf 120410684874907) (lf 120410684874907)) (lf 1153058960071049438)) (node (node (lf 79724190736521) (lf 14362001460) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 1004423677276291154) (lf 12416639145) (lf 12416639145)) (node (lf 1876163) (lf 1062939679261327396) (lf 1876163) (lf 1876163)) (lf 3359023)) (node (node (lf 14698111115) (lf 9150666024534118629430) (lf 14698111115) (lf 14698111115)) (node (lf 127008023109831) (lf 6124985642184786214924) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554573168868) (lf 945857082320945200) (lf 138554573168868) (lf 138554573168868)) (lf 3457393)) (node (node (lf 1351717) (lf 1062972117002059788) (lf 1351717) (lf 1351717)) (node (lf 50033618231379) (lf 8117477196528920117260) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 8707854095871248138296) (lf 16577880247) (lf 16577880247)) (lf 1080959579020197934)))) (node (node (node (node (lf 90119) (lf 1008923975214694486) (lf 90119) (lf 90119)) (node (lf 8486322024707362447522) (lf 122606552743972) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6241820755) (lf 8707601874500905631764) (lf 6241820755) (lf 6241820755)) (node (lf 16980598971) (lf 1062957271447371844) (lf 16980598971) (lf 16980598971))) (node (node (lf 5033271307) (lf 8043744272225569259548) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 1062972119954849848) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718556701) (lf 747687703466000420) (lf 68725718556701) (lf 68725718556701)) (lf 3285391)) (node (node (lf 14161436819) (lf 138552693194836) (lf 14161436819) (lf 14161436819)) (node (lf 1126002723126591642) (lf 666607517010395144) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876133) (lf 828753596270444582) (lf 1876133) (lf 1876133)) (lf 3350935)) (node (node (lf 121508719730829) (lf 9150593984532266614870) (lf 121508719730829) (lf 121508719730829)) (node (lf 5436432453) (lf 738667310071709708) (lf 5436432453) (lf 5436432453)) (node (lf 62129722499121) (lf 111057654333488) (lf 62129722499121) (lf 62129722499121)) (lf 3506559))) (node (node (node (lf 872488965) (lf 102264245534736) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 1004400584578973734) (lf 57727649128485) (lf 57727649128485)) (node (lf 121510330671253) (lf 81370840170516) (lf 121510330671253) (lf 121510330671253)) (node (lf 139105067180253) (lf 1062964968028782672) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 702640716170477700) (lf 8855220874082240544808) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339638464533) (lf 1062957271447494724) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826911) (lf 90166933192740) (lf 1826911) (lf 1826911)) (lf 3375385)) (node (node (lf 1237015) (lf 1080959575597154350) (lf 1237015) (lf 1237015)) (node (lf 17181409464) (lf 7231871349203642138632) (lf 17181409464) (lf 17181409464)) (node (lf 13282196226605860044900) (lf 1062940778772955174) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3539279)) (node (node (lf 1269911) (lf 1004410478170505224) (lf 1269911) (lf 1269911)) (node (lf 7315628101) (lf 846753699786522636) (lf 7315628101) (lf 7315628101)) (node (lf 1990867) (lf 846774593460338738) (lf 1990867) (lf 1990867)) (lf 92369915904040))) (node (node (node (lf 13221601413) (lf 8855256889685120040976) (lf 13221601413) (lf 13221601413)) (node (lf 101166412497032) (lf 122606955855914) (lf 101166412497032) (lf 101166412497032)) (node (lf 991319) (lf 8707691946493453205524) (lf 991319) (lf 991319)) (lf 974943)) (node (node (lf 13892706439) (lf 11677368366) (lf 13892706439) (lf 13892706439)) (node (lf 828762948696850582) (lf 122609103339594) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 140752589668512) (lf 846766895268331556) (lf 140752589668512) (lf 140752589668512)) (lf 3227941)) (node (node (lf 3959660571) (lf 981901273039798324) (lf 3959660571) (lf 3959660571)) (node (lf 1026937276495052932) (lf 828737103596027912) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250155) (lf 93465468338218) (lf 16846250155) (lf 16846250155)) (lf 3539297)) (node (node (lf 15100813469) (lf 122604942131212) (lf 15100813469) (lf 15100813469)) (node (lf 8781650092016033906830) (lf 8707691942095406694412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138555110080724) (lf 8117450199120411656248) (lf 138555110080724) (lf 138555110080724)) (lf 14362894422))) (node (node (node (lf 13355901063) (lf 95667980976156) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 1004411580500721714) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029609626) (lf 990873288056635412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658034801)) (node (node (lf 79724123619464) (lf 16912449588) (lf 79724123619464) (lf 79724123619464)) (node (lf 136351858475176) (lf 1062972121699680338) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892515) (lf 8707854084876131860516) (lf 1892515) (lf 1892515)) (lf 3244337)) (node (node (lf 33537050976269) (lf 8265105228598277226574) (lf 33537050976269) (lf 33537050976269)) (node (lf 13289160840) (lf 6936642381429482881036) (lf 13289160840) (lf 13289160840)) (node (lf 7449731119) (lf 882808885621522480) (lf 7449731119) (lf 7449731119)) (lf 3539315)) (node (node (lf 10773348927598900822020) (lf 828743701672427540) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 102157552558725185994768402) (lf 990868890010124300) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9150697582724241866934) (lf 8707746011679214305340) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 119857706909748)))) (node (node (node (node (lf 1106053) (lf 1008926176385433690) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 1004410480049553444) (lf 1384489) (lf 1384489)) (node (lf 51132995624981) (lf 747678907372978196) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846119099) (lf 1062957271447568452) (lf 16846119099) (lf 16846119099))) (node (node (lf 11476770955) (lf 11274715176) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376620322978) (lf 122608163815484) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709890977949) (lf 8707610890496253411364) (lf 123709890977949) (lf 123709890977949)) (lf 3178761)) (node (node (lf 5704491029) (lf 138552827412566) (lf 5704491029) (lf 5704491029)) (node (lf 68723570860061) (lf 6272631650169745866760) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 882796791798988838) (lf 7047274567) (lf 7047274567)) (lf 3260741)) (node (node (lf 8117414155484147122316) (lf 9150666047623862812768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6241738821) (lf 747674507178983436) (lf 6241738821) (lf 6241738821)) (node (lf 111225898279995991730552880) (lf 6979977264) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 89619861766160))) (node (node (node (lf 1409392645) (lf 119856431841296) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061833) (lf 1004411579695415334) (lf 31339370061833) (lf 31339370061833)) (node (lf 5839151175) (lf 801722102901522452) (lf 5839151175) (lf 5839151175)) (node (lf 141304224653533) (lf 1062964968028962898) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85771571798148) (lf 8264979106917989695528) (lf 85771571798148) (lf 85771571798148)) (node (lf 11363464596172608667668) (lf 108858027147334) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 778319) (lf 801730898994544676) (lf 778319) (lf 778319)) (lf 3490073)) (node (node (lf 12282159251) (lf 9150548926545760272430) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 801715503818473480) (lf 565315) (lf 565315)) (node (lf 13282196226605860028456) (lf 8707854085975643488294) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3293523)) (node (node (lf 1826967) (lf 122604673957896) (lf 1826967) (lf 1826967)) (node (lf 1695823) (lf 990868890009862156) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 8707746006181656166450) (lf 16846315731) (lf 16846315731)) (lf 1080956280485314600))) (node (node (node (lf 7231862348606289805445) (lf 9150512881256066826256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129205167055019) (lf 122608834625584) (lf 129205167055019) (lf 129205167055019)) (node (lf 991329) (lf 8117414150532183326740) (lf 991329) (lf 991329)) (lf 2105583)) (node (node (lf 26939175854089) (lf 116559910174766) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107986125593821334) (lf 122609640030288) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 876647) (lf 7453367401470543560740) (lf 876647) (lf 876647)) (lf 3162407)) (node (node (lf 6107389979) (lf 1008923970718318644) (lf 6107389979) (lf 6107389979)) (node (lf 12027664488512300269574) (lf 8117414143935113560072) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788193594314408036) (lf 882803388063301680) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342691)) (node (node (lf 303139) (lf 1004410478438940684) (lf 303139) (lf 303139)) (node (lf 62128917192783) (lf 8707709956493916209164) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 8117477220718175928376) (lf 8121147479) (lf 8121147479)) (lf 15033172035))) (node (node (node (lf 1140924421) (lf 117658213859356) (lf 1140924421) (lf 1140924421)) (node (lf 130853629116558) (lf 1004423675128807474) (lf 130853629116558) (lf 130853629116558)) (node (lf 68725987057755) (lf 945837292588253204) (lf 68725987057755) (lf 68725987057755)) (lf 17249050865)) (node (node (lf 1204243) (lf 116560715481146) (lf 1204243) (lf 1204243)) (node (lf 67623924883483) (lf 129757338239080) (lf 67623924883483) (lf 67623924883483)) (node (lf 8929278100447367282850) (lf 828753594659766310) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424565)) (node (node (lf 85835946946058649289785356) (lf 9150593980134220103758) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 6107553867) (lf 666609716033650700) (lf 6107553867) (lf 6107553867)) (node (lf 16175194287) (lf 1062952873400696880) (lf 16175194287) (lf 16175194287)) (lf 3449251)) (node (node (lf 125355399856260) (lf 1004410478975811604) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410953392339) (lf 990868890815528972) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130745) (lf 103361072988220) (lf 16712130745) (lf 16712130745)) (lf 954863187500105782)))) (node (node (node (node (lf 1138823) (lf 8264843985735028801552) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 122606553006116) (lf 57727112241189) (lf 57727112241189)) (node (lf 5704818709) (lf 801722100888240148) (lf 5704818709) (lf 5704818709)) (node (lf 14020102025499227553852) (lf 990902974870585418) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 13624500363) (lf 116559507521576) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286643) (lf 1004413780731969604) (lf 33538930286643) (lf 33538930286643)) (node (lf 139103322218709) (lf 765702103586127908) (lf 139103322218709) (lf 139103322218709)) (lf 3293453)) (node (node (lf 117108525670547) (lf 131956428636256) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980091037) (lf 6936714436824497684488) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 8707745999584586399782) (lf 16040911015) (lf 16040911015)) (lf 3211591)) (node (node (lf 221207) (lf 1004392885984198664) (lf 221207) (lf 221207)) (node (lf 6241738765) (lf 8707610877302113878028) (lf 6241738765) (lf 6241738765)) (node (lf 140753663541484) (lf 1062970465587003440) (lf 140753663541484) (lf 140753663541484)) (lf 1008895936393117712))) (node (node (node (lf 4630683653) (lf 138548129792016) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335525) (lf 1004423674323501094) (lf 101716168335525) (lf 101716168335525)) (node (lf 999917328870719638) (lf 8707664924895688933396) (lf 999917328870719638) (lf 999917328870719638)) (lf 139104127525053)) (node (node (lf 5301985295) (lf 8855392010868080934952) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 1004423676470984774) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 7231952429390097743908) (lf 1827023) (lf 1827023)) (lf 3490077)) (node (node (lf 14429905047) (lf 1008906378532012084) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 74772159791112) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 801734197529428010) (lf 7181262891) (lf 7181262891)) (lf 3293533)) (node (node (lf 270365) (lf 74773770788872) (lf 270365) (lf 270365)) (node (lf 131405532717255) (lf 801717706465624076) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712098005) (lf 1062947375842721842) (lf 16712098005) (lf 16712098005)) (lf 13087653934))) (node (node (node (lf 79187223900077411688054791) (lf 8855419019271705673744) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1053944578863022218) (lf 122609640030256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510733439179) (lf 882786896194338836) (lf 121510733439179) (lf 121510733439179)) (lf 2056415)) (node (node (lf 82209907356971112272592904) (lf 131953073193006) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8120639543) (lf 14966128720) (lf 8120639543) (lf 8120639543)) (node (lf 106994141370981130044981282) (lf 909817291662245924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162411)) (node (node (lf 14698127515) (lf 1080987063388209204) (lf 14698127515) (lf 14698127515)) (node (lf 14430101703) (lf 74773770665992) (lf 14430101703) (lf 14430101703)) (node (lf 1135039063399416036) (lf 1062947375842476080) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342697)) (node (node (lf 1351843) (lf 122604942393356) (lf 1351843) (lf 1351843)) (node (lf 6510223377) (lf 882782499758440460) (lf 6510223377) (lf 6510223377)) (node (lf 16712130791) (lf 101162049732664) (lf 16712130791) (lf 16712130791)) (lf 16107724912))) (node (node (node (lf 9731907719) (lf 138548935098396) (lf 9731907719) (lf 9731907719)) (node (lf 62125695688721) (lf 1004406083345154104) (lf 62125695688721) (lf 62125695688721)) (node (lf 6510321749) (lf 1062930883168501780) (lf 6510321749) (lf 6510321749)) (lf 17249018081)) (node (node (lf 10134659219) (lf 116562057658446) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648923) (lf 630578717843881992) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258149) (lf 91264834207782) (lf 7047258149) (lf 7047258149)) (lf 3424567)) (node (node (lf 85837127663781805736230924) (lf 9150548947436481200212) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 50033081278475) (lf 8707529812508821061644) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911023) (lf 107759119401008) (lf 16040911023) (lf 16040911023)) (lf 3391869)) (node (node (lf 88859811084653856798556166) (lf 122605479264276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605361377491) (lf 738671705970737172) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615731) (lf 1062952873401057340) (lf 8389615731) (lf 8389615731)) (lf 1008908582051905594))))) (node (node (node (node (node (lf 90117) (lf 1135020366734786638) (lf 90117) (lf 90117)) (node (lf 127005875314855) (lf 1062930883168428052) (lf 127005875314855) (lf 127005875314855)) (node (lf 8929206032956583854226) (lf 738671708118220820) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980599027) (lf 8707773037675025088580) (lf 16980599027) (lf 16980599027))) (node (node (lf 756683911430455428) (lf 7896161312436369653788) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 32439284441139) (lf 122607895183416) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057693) (lf 6936723459416915230756) (lf 68725987057693) (lf 68725987057693)) (lf 3162371)) (node (node (lf 14161207443) (lf 123159530176596) (lf 14161207443) (lf 14161207443)) (node (lf 1126003273486450858) (lf 6051198663690790535176) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15906676933) (lf 7231925408891845099558) (lf 15906676933) (lf 15906676933)) (lf 3391803)) (node (node (lf 103914386137229) (lf 8265123247394833252438) (lf 103914386137229) (lf 103914386137229)) (node (lf 1053955576127045770) (lf 7231862344203410636812) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856913457) (lf 111056043720752) (lf 62129856913457) (lf 62129856913457)) (lf 3383707))) (node (node (node (lf 1335443) (lf 95667175669776) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 122606553202724) (lf 57727112241161) (lf 57727112241161)) (node (lf 117112149942421) (lf 81369229557780) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599021) (lf 8707854105766852788298) (lf 16980599021) (lf 16980599021))) (node (node (lf 86321394720907) (lf 136350717116456) (lf 86321394720907) (lf 86321394720907)) (node (lf 29140480991253) (lf 1004423676336767044) (lf 29140480991253) (lf 29140480991253)) (node (lf 9298167940976811344028) (lf 882795691481890852) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3522833)) (node (node (lf 116558232961156) (lf 138555109113976) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685090977) (lf 8707601867903835865096) (lf 12685090977) (lf 12685090977)) (node (lf 66528037642343) (lf 945847186716491814) (lf 66528037642343) (lf 66528037642343)) (lf 3408207)) (node (node (lf 1319063) (lf 1004400582565707784) (lf 1319063) (lf 1319063)) (node (lf 7315628113) (lf 8707628891700623392780) (lf 7315628113) (lf 7315628113)) (node (lf 13651140118578511626290) (lf 7231970451485188653106) (lf 13651140118578511626290) (lf 13651140118578511626290)) (lf 927831143905607708))) (node (node (node (lf 13221568645) (lf 981863889644191760) (lf 13221568645) (lf 13221568645)) (node (lf 92919873962120) (lf 1004410480452206634) (lf 92919873962120) (lf 92919873962120)) (node (lf 712789) (lf 828743700665794580) (lf 712789) (lf 712789)) (lf 1007735)) (node (node (lf 11745222795) (lf 8855446054063609479208) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 1004418179181199434) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709958095008) (lf 8707691955289546227748) (lf 123709958095008) (lf 123709958095008)) (lf 3522847)) (node (node (lf 466953) (lf 1008919572671742004) (lf 466953) (lf 466953)) (node (lf 11953940565910645915652) (lf 8707664918298619166728) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943819) (lf 8707746001783609655338) (lf 16040943819) (lf 16040943819)) (lf 3473761)) (node (node (lf 6509830161) (lf 738667311078342668) (lf 6509830161) (lf 6509830161)) (node (lf 999912930287337614) (lf 7748461250260765179916) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980418773) (lf 846777890384609336) (lf 16980418773) (lf 16980418773)) (lf 14228414548))) (node (node (node (lf 11208351879) (lf 756690502795198492) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 1004403883919212594) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224371956933029675210) (lf 891794095449096212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067577)) (node (node (lf 88520417976457) (lf 15033172020) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711622839) (lf 115455701016658) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 945846088681275428) (lf 1876131) (lf 1876131)) (lf 3506479)) (node (node (lf 14698373275) (lf 8265096210403906191418) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489704943750) (lf 666609713886167052) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 990893079265738800) (lf 1957999) (lf 1957999)) (lf 3482023)) (node (node (lf 10773348927599102173218) (lf 1004392886789505044) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 63228026216531) (lf 909804097522712588) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781975) (lf 1062950674377801784) (lf 16577781975) (lf 16577781975)) (lf 113260637044788)))) (node (node (node (node (lf 155655) (lf 1008923977362178134) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 1004400584444756004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5704933445) (lf 747678905225494548) (lf 5704933445) (lf 5704933445)) (node (lf 16846315739) (lf 8117513256112264724548) (lf 16846315739) (lf 16846315739))) (node (node (lf 5033517067) (lf 8265105201110486532124) (lf 5033517067) (lf 5033517067)) (node (lf 133603213631667) (lf 1004410481660166204) (lf 133603213631667) (lf 133603213631667)) (node (lf 8389369885) (lf 7748380198661611896868) (lf 8389369885) (lf 8389369885)) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 666607518621007880) (lf 1548349) (lf 1548349)) (node (lf 15369543845) (lf 828753597881057318) (lf 15369543845) (lf 15369543845)) (lf 3547567)) (node (node (lf 6936696433977169445004) (lf 9298167937122211463254) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6241787979) (lf 7748371178268217606156) (lf 6241787979) (lf 6241787979)) (node (lf 62129454063665) (lf 1062960569982206000) (lf 62129454063665) (lf 62129454063665)) (lf 3539327))) (node (node (node (lf 1409359877) (lf 113259361976336) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 1004403883113906214) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832803989) (lf 1062930883168043028) (lf 14832803989) (lf 14832803989)) (node (lf 17249050861) (lf 120953259130960) (lf 17249050861) (lf 17249050861))) (node (node (lf 79174300680324) (lf 819747494782468136) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538661720085) (lf 1062972120760156228) (lf 33538661720085) (lf 33538661720085)) (node (lf 794719) (lf 1062939679261065252) (lf 794719) (lf 794719)) (lf 3408153)) (node (node (lf 450583) (lf 8265069182209072152622) (lf 450583) (lf 450583)) (node (lf 140750106329248) (lf 747672311913824264) (lf 140750106329248) (lf 140750106329248)) (node (lf 13282160193960349040680) (lf 945847188192903206) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162451)) (node (node (lf 1269903) (lf 1004411577682149384) (lf 1269903) (lf 1269903)) (node (lf 6241689613) (lf 882782497342357516) (lf 6241689613) (lf 6241689613)) (node (lf 1990835) (lf 8707709977384637136946) (lf 1990835) (lf 1990835)) (lf 819747502097350696))) (node (node (node (lf 11074183301) (lf 7896134284241535614992) (lf 11074183301) (lf 11074183301)) (node (lf 10994736874783047434250) (lf 122607492284464) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8120967253) (lf 7231970434992514236436) (lf 8120967253) (lf 8120967253)) (lf 115457138689183988937637950)) (node (node (lf 13892968591) (lf 100067235512366) (lf 13892968591) (lf 13892968591)) (node (lf 1107986675685277862) (lf 1062960569982378058) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 843877) (lf 8117414159328276348964) (lf 843877) (lf 843877)) (lf 3260709)) (node (node (lf 6107144219) (lf 1008922871206674484) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 828737105206640648) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 1062942977796210730) (lf 15772246187) (lf 15772246187)) (lf 3162467)) (node (node (lf 1319057) (lf 1004400582834143244) (lf 1319057) (lf 1319057)) (node (lf 6510223439) (lf 846753701128798220) (lf 6510223439) (lf 6510223439)) (node (lf 136355684057300) (lf 8707746009480191049784) (lf 136355684057300) (lf 136355684057300)) (lf 14631067738))) (node (node (node (lf 13356032135) (lf 10469408796) (lf 13356032135) (lf 13356032135)) (node (lf 96218677297294) (lf 97862910869554) (lf 96218677297294) (lf 96218677297294)) (node (lf 9224371956382669815962) (lf 81370840432660) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658034785)) (node (node (lf 87970662170764) (lf 123157516910646) (lf 87970662170764) (lf 87970662170764)) (node (lf 1531963) (lf 122610311299164) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 1062939679261524004) (lf 1990891) (lf 1990891)) (lf 3162419)) (node (node (lf 51129237020685) (lf 8855401038958056620110) (lf 51129237020685) (lf 51129237020685)) (node (lf 13289160840) (lf 7231790286609372577804) (lf 13289160840) (lf 13289160840)) (node (lf 16175194347) (lf 103359462211632) (lf 16175194347) (lf 16175194347)) (lf 3252619)) (node (node (lf 92370051022980) (lf 1004403881905946644) (lf 92370051022980) (lf 92370051022980)) (node (lf 102158438002440724053245970) (lf 76972793921548) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 8117459208518689669180) (lf 2039929) (lf 2039929)) (lf 123156241842228)))) (node (node (node (node (lf 1138821) (lf 1080987066810892384) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 1004411579561197604) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734814781461) (lf 747678908983590932) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 108858631127110) (lf 2072701) (lf 2072701))) (node (node (lf 13624254603) (lf 100066832859176) (lf 13624254603) (lf 13624254603)) (node (lf 1089971177395601554) (lf 1062952873400983612) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 139103053766869) (lf 6567806592340562624548) (lf 139103053766869) (lf 139103053766869)) (lf 3211529)) (node (node (lf 5704687637) (lf 123159932829786) (lf 5704687637) (lf 5704687637)) (node (lf 68723570810909) (lf 738665108900970504) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274535) (lf 7748515307749944885286) (lf 7047274535) (lf 7047274535)) (lf 3293509)) (node (node (lf 8117414157133615890572) (lf 1004379691844468744) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7315480645) (lf 7231871351402665394188) (lf 7315480645) (lf 7315480645)) (node (lf 140753663541484) (lf 129749620490288) (lf 140753663541484) (lf 140753663541484)) (lf 819744752043212816))) (node (node (node (lf 2483134469) (lf 123154966773776) (lf 2483134469) (lf 2483134469)) (node (lf 57728186064937) (lf 1004413778718703654) (lf 57728186064937) (lf 57728186064937)) (node (lf 135804116164807) (lf 7748434233061047418900) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980484317) (lf 1062970465587101788) (lf 16980484317) (lf 16980484317))) (node (node (lf 1171471) (lf 8855364989270316662824) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 122608834707526) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 801730900605157412) (lf 1843423) (lf 1843423)) (lf 3375389)) (node (node (lf 14429642899) (lf 8855446057362144362542) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 828737101985349640) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 1062940778773151782) (lf 1925227) (lf 1925227)) (lf 3342675)) (node (node (lf 1826959) (lf 945830694914506760) (lf 1826959) (lf 1826959)) (node (lf 44535523139655) (lf 76972793659404) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315699) (lf 8707755013380910923826) (lf 16846315699) (lf 16846315699)) (lf 1116985077504344104))) (node (node (node (lf 2617319431) (lf 8265105194513416765456) (lf 2617319431) (lf 2617319431)) (node (lf 129204361715851) (lf 122609103093808) (lf 129204361715851) (lf 129204361715851)) (node (lf 1549304248956272724) (lf 846758100785922068) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 2105567)) (node (node (lf 26939175837705) (lf 117659421818926) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515577) (lf 120952655151184) (lf 1515577) (lf 1515577)) (node (lf 942183) (lf 882795692287361060) (lf 942183) (lf 942183)) (lf 3211559)) (node (node (lf 10537361555) (lf 1080981565829988404) (lf 10537361555) (lf 10537361555)) (node (lf 12027736546106338197510) (lf 8707709954294892953608) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104396091627) (lf 909824986230177840) (lf 139104396091627) (lf 139104396091627)) (lf 3178857)) (node (node (lf 319523) (lf 1004411577950584844) (lf 319523) (lf 319523)) (node (lf 53331750412305) (lf 7453367388276404027404) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 8707773031077955321912) (lf 8121147447) (lf 8121147447)) (lf 15033983072))) (node (node (node (lf 2751602697) (lf 123155772080156) (lf 2751602697) (lf 2751602697)) (node (lf 1071952929991475342) (lf 97863514972210) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332555816989) (lf 8707809040083765051412) (lf 53332555816989) (lf 53332555816989)) (lf 17249050849)) (node (node (lf 3422724115) (lf 123157785346106) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665770) (lf 5460866824533992112136) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876069) (lf 846767993437683750) (lf 1876069) (lf 1876069)) (lf 3506485)) (node (node (lf 85837127537679366701088780) (lf 9150666037728258162766) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7181295691) (lf 7748299120674179547148) (lf 7181295691) (lf 7181295691)) (node (lf 16040943823) (lf 909834881834975280) (lf 16040943823) (lf 16040943823)) (lf 3187075)) (node (node (lf 1368103) (lf 1004411578487455764) (lf 1368103) (lf 1368103)) (node (lf 133605092925651) (lf 8707854071681992327180) (lf 133605092925651) (lf 133605092925651)) (node (lf 17249018041) (lf 1062952873400860732) (lf 17249018041) (lf 17249018041)) (lf 1008906383028650038)))) (node (node (node (node (lf 1204359) (lf 92368640737296) (lf 1204359) (lf 1204359)) (node (lf 31339370061863) (lf 945846088077295652) (lf 31339370061863) (lf 31339370061863)) (node (lf 121510330785989) (lf 828743699055116308) (lf 121510330785989) (lf 121510330785989)) (node (lf 14020102025499227422780) (lf 111057654382666) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 7453250302387237781643) (lf 117659019165736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 107758515519556) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709890928797) (lf 8707628904894762926116) (lf 123709890928797) (lf 123709890928797)) (lf 3375377)) (node (node (lf 117108525670533) (lf 136354475212896) (lf 117108525670533) (lf 117108525670533)) (node (lf 138551150198940) (lf 7231862342004387381256) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781959) (lf 891803991053746214) (lf 16577781959) (lf 16577781959)) (lf 3260743)) (node (node (lf 221199) (lf 1004393985495842824) (lf 221199) (lf 221199)) (node (lf 7315480589) (lf 765688905688498188) (lf 7315480589) (lf 7315480589)) (node (lf 17181843694) (lf 129749620686896) (lf 17181843694) (lf 17181843694)) (lf 1080943082922598416))) (node (node (node (lf 4630814725) (lf 8264925050528321617936) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 91266445205542) (lf 92919941079177) (lf 92919941079177)) (node (lf 1108007568553951382) (lf 6936804515414115024916) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445872513899808129212)) (node (node (lf 9731956875) (lf 8265105207707556298792) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 122608834904134) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843297) (lf 7453313358275015016484) (lf 1843297) (lf 1843297)) (lf 3522845)) (node (node (lf 963870385950048390) (lf 1080963973643681844) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630403) (lf 74773770403848) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 828755795293700138) (lf 16040960235) (lf 16040960235)) (lf 3318163)) (node (node (lf 2214830097) (lf 122604674154504) (lf 2214830097) (lf 2214830097)) (node (lf 113813078204559) (lf 8707664920497642422284) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980533461) (lf 990889781536456754) (lf 16980533461) (lf 16980533461)) (lf 1335348))) (node (node (node (lf 9597689991) (lf 8855446040869469945872) (lf 9597689991) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 122610311200816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138003542139083) (lf 7748515297854340235284) (lf 138003542139083) (lf 138003542139083)) (lf 2023663)) (node (node (lf 82209907429036952849072140) (lf 136351119769646) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825639465) (lf 129749620613200) (lf 3825639465) (lf 3825639465)) (node (lf 1892581) (lf 8707773020082839044132) (lf 1892581) (lf 1892581)) (lf 3195179)) (node (node (lf 12550627475) (lf 7896161326730020814902) (lf 12550627475) (lf 12550627475)) (node (lf 15503843527) (lf 1062924286098538504) (lf 15503843527) (lf 15503843527)) (node (lf 131957302051044) (lf 846777889042399280) (lf 131957302051044) (lf 131957302051044)) (lf 3244397)) (node (node (lf 1368227) (lf 1004418175020449804) (lf 1368227) (lf 1368227)) (node (lf 7583965201) (lf 8707745985290935238668) (lf 7583965201) (lf 7583965201)) (node (lf 16712130775) (lf 1062950674377605176) (lf 16712130775) (lf 16712130775)) (lf 16644333688))) (node (node (node (lf 11342520455) (lf 9150368772665060474908) (lf 11342520455) (lf 11342520455)) (node (lf 62125695639569) (lf 1004410481391730744) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725987057749) (lf 6272640672762163413028) (lf 68725987057749) (lf 68725987057749)) (lf 2105593)) (node (node (lf 10403094675) (lf 123159127523406) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393267) (lf 6789032397843495747592) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315693637) (lf 990883183661023270) (lf 7315693637) (lf 7315693637)) (lf 3473719)) (node (node (lf 86322065875085) (lf 9298122900026426048596) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385788735498) (lf 6125057699778824273932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 1062957271447273520) (lf 16040714415) (lf 16040714415)) (lf 3416479)) (node (node (lf 88859811120682653817520134) (lf 945837291984273428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605092909203) (lf 6567779561946705330196) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615723) (lf 891820483728162884) (lf 8389615723) (lf 8389615723)) (lf 1080966176089964602))))) (node (node (node (node (node (lf 155653) (lf 963886879429279828) (lf 155653) (lf 155653)) (node (lf 100617059360903) (lf 1062972117538930708) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056095482002) (lf 7748371182666264117268) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599019) (lf 990899676335702084) (lf 16980599019) (lf 16980599019))) (node (node (lf 1138699) (lf 8265096193911231774748) (lf 1138699) (lf 1138699)) (node (lf 63225610018867) (lf 1004418177973239864) (lf 63225610018867) (lf 63225610018867)) (node (lf 8389369941) (lf 7231871364596804927524) (lf 8389369941) (lf 8389369941)) (lf 3187075)) (node (node (lf 12013756563) (lf 131955623329876) (lf 12013756563) (lf 12013756563)) (node (lf 1126003273486450842) (lf 666607514862911496) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15906676901) (lf 7305712385186817523750) (lf 15906676901) (lf 15906676901)) (lf 3440955)) (node (node (lf 121506572181645) (lf 9298140915524447191126) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053962173196812426) (lf 7305649320498383061004) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722695761) (lf 945866977925742640) (lf 62129722695761) (lf 62129722695761)) (lf 3441023))) (node (node (node (lf 7158066364012550996100) (lf 9664102416) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061861) (lf 1062972118612672548) (lf 31339370061861) (lf 31339370061861)) (node (lf 14295916693) (lf 945837291111579668) (lf 14295916693) (lf 14295916693)) (node (lf 16980599005) (lf 1062960569982451786) (lf 16980599005) (lf 16980599005))) (node (node (lf 86321394720901) (lf 138549740404776) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538930286629) (lf 107759119622212) (lf 33538930286629) (lf 33538930286629)) (node (lf 1135030266232520860) (lf 90165322580004) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3277077)) (node (node (lf 954848892909928580) (lf 954858784151732270) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17248526521) (lf 747672308155727880) (lf 17248526521) (lf 17248526521)) (node (lf 66528037642341) (lf 990883183661285414) (lf 66528037642341) (lf 66528037642341)) (lf 3440975)) (node (node (lf 1319055) (lf 1004403881100640264) (lf 1319055) (lf 1319055)) (node (lf 6241787917) (lf 801717702841729036) (lf 6241787917) (lf 6241787917)) (node (lf 2023667) (lf 846774591849726002) (lf 2023667) (lf 2023667)) (lf 11275624488))) (node (node (node (lf 10000375941) (lf 1008885487811067920) (lf 10000375941) (lf 10000375941)) (node (lf 828755251310133384) (lf 122606955659306) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8120967255) (lf 8117396136133673811988) (lf 8120967255) (lf 8120967255)) (lf 1007727)) (node (node (lf 13892706443) (lf 9150593959243499175976) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 1004423676739420234) (lf 135802102669479) (lf 135802102669479)) (node (lf 1153045214564941984) (lf 7231970443788607258660) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178789)) (node (node (lf 10330428900450144256008) (lf 1080977167783411764) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 15369674949) (lf 7231952413996934955016) (lf 15369674949) (lf 15369674949)) (node (lf 16040943787) (lf 909820588586516522) (lf 16040943787) (lf 16040943787)) (lf 3490145)) (node (node (lf 10805813393) (lf 1004392886252634124) (lf 10805813393) (lf 10805813393)) (node (lf 1071978770998050958) (lf 8117396131735627300876) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135043461781422292) (lf 882806687403638840) (lf 1135043461781422292) (lf 1135043461781422292)) (lf 14228676692))) (node (node (node (lf 13355835527) (lf 7822176177757792567324) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 1004406082942500914) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8191345281055680184474) (lf 8707754996888236507156) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658067569)) (node (node (lf 720655664502898824) (lf 16107044916) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136901614297257) (lf 122609640210514) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925351) (lf 8707809048879858073636) (lf 1925351) (lf 1925351)) (lf 3178801)) (node (node (lf 1286173) (lf 8265105217603160948794) (lf 1286173) (lf 1286173)) (node (lf 13356277897) (lf 6567707499954620760076) (lf 13356277897) (lf 13356277897)) (node (lf 7584211023) (lf 101162049536048) (lf 7584211023) (lf 7584211023)) (lf 3506545)) (node (node (lf 10773348921001831055364) (lf 1004393986301149204) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 50033618214931) (lf 8707773006888699510796) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781943) (lf 882808886426894396) (lf 16577781943) (lf 16577781943)) (lf 116559171977268)))) (node (node (node (node (lf 155659) (lf 1117010366271782998) (lf 155659) (lf 155659)) (node (lf 8486322021408760414342) (lf 1004403882979688484) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5704933397) (lf 6936723450620822208532) (lf 5704933397) (lf 5704933397)) (node (lf 16846250203) (lf 8707809066472044118084) (lf 16846250203) (lf 16846250203))) (node (node (lf 9597722763) (lf 9150593952646429409308) (lf 9597722763) (lf 9597722763)) (node (lf 133602945163411) (lf 1004411581171810364) (lf 133602945163411) (lf 133602945163411)) (node (lf 105181121531399715726983196) (lf 8117315080136474017828) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3326211)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (node (lf 33539064504349) (lf 8707529810309797806088) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 7231970444888118886438) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 8117288054694580748428) (lf 9150666042126304673878) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7315529803) (lf 738667311682322444) (lf 7315529803) (lf 7315529803)) (node (lf 111225898279995991999184976) (lf 115454224498736) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 10939924496))) (node (node (node (lf 2483101701) (lf 116557896908816) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 1004406082137194534) (lf 57728185999397) (lf 57728185999397)) (node (lf 14295802005) (lf 7231925398996240449556) (lf 14295802005) (lf 14295802005)) (node (lf 17249050845) (lf 1062970465587003472) (lf 17249050845) (lf 17249050845))) (node (node (lf 85771571798154) (lf 954855485616848936) (lf 85771571798154) (lf 85771571798154)) (node (lf 11363464596172608782372) (lf 909835982755938374) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 778331) (lf 6789203550022498926628) (lf 778331) (lf 778331)) (lf 3424537)) (node (node (lf 712727) (lf 8265096203806836424750) (lf 712727) (lf 712727)) (node (lf 17181409440) (lf 8707610875103090622472) (lf 17181409440) (lf 17181409440)) (node (lf 13282196222757368004648) (lf 8707809049979369701414) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195219)) (node (node (lf 1826971) (lf 1004413776705437704) (lf 1826971) (lf 1826971)) (node (lf 7315431437) (lf 909804095509233676) (lf 7315431437) (lf 7315431437)) (node (lf 16577880275) (lf 882803388868755506) (lf 16577880275) (lf 16577880275)) (lf 837761900606865448))) (node (node (node (lf 13221666949) (lf 8265069165716397735952) (lf 13221666949) (lf 13221666949)) (node (lf 10994736881380117200906) (lf 122607894986800) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 794709) (lf 7453331363877431509012) (lf 794709) (lf 794709)) (lf 2105595)) (node (node (lf 1187857) (lf 102266258800686) (lf 1187857) (lf 1187857)) (node (lf 1107986675685277846) (lf 1062972121162809418) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 876645) (lf 846766896878944292) (lf 876645) (lf 876645)) (lf 3309861)) (node (node (lf 3959644179) (lf 1080980466318344244) (lf 3959644179) (lf 3959644179)) (node (lf 47834057990151) (lf 8707691939896383438856) (lf 47834057990151) (lf 47834057990151)) (node (lf 1941613) (lf 828760191729549360) (lf 1941613) (lf 1941613)) (lf 3195235)) (node (node (lf 15100813457) (lf 1004403881369075724) (lf 15100813457) (lf 15100813457)) (node (lf 7583965263) (lf 8117414146134136815628) (lf 7583965263) (lf 7583965263)) (node (lf 138554707312852) (lf 891813886658396216) (lf 138554707312852) (lf 138554707312852)) (lf 15033172003))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (node (lf 130853629149350) (lf 1004418177570586674) (lf 130853629149350) (lf 130853629149350)) (node (lf 1810525) (lf 1062930883168305172) (lf 1810525) (lf 1810525)) (lf 8657969249)) (node (node (lf 87970662170760) (lf 131953610063926) (lf 87970662170760) (lf 87970662170760)) (node (lf 33539064487979) (lf 1062970465587028060) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925283) (lf 765703201487142950) (lf 1925283) (lf 1925283)) (lf 3375413)) (node (node (lf 51131384569877) (lf 9150548944137946316878) (lf 51131384569877) (lf 51131384569877)) (node (lf 1622152) (lf 7305577262904345001996) (lf 1622152) (lf 1622152)) (node (lf 16175194343) (lf 990895278289027120) (lf 16175194343) (lf 16175194343)) (lf 3375481)) (node (node (lf 125355601207458) (lf 1004406080929234964) (lf 125355601207458) (lf 125355601207458)) (node (lf 102158438020455122562727954) (lf 1062926485121794060) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121032761) (lf 909830485801779260) (lf 8121032761) (lf 8121032761)) (lf 131952334995508)))) (node (node (node (node (lf 1204357) (lf 1117015863829921888) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 1004413778584485924) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241820741) (lf 8707610881700160389140) (lf 6241820741) (lf 6241820741)) (node (lf 68726792364093) (lf 1062958370958999622) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13624270987) (lf 102265856147496) (lf 13624270987) (lf 13624270987)) (node (lf 1089973376418857106) (lf 1004411581708681284) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733455517) (lf 7231889378995314442276) (lf 121510733455517) (lf 121510733455517)) (lf 3326217)) (node (node (lf 46732801187861) (lf 131956025983066) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107357) (lf 6567779555349635563528) (lf 12685107357) (lf 12685107357)) (node (lf 6912794663) (lf 8117450189224807006246) (lf 6912794663) (lf 6912794663)) (lf 3342661)) (node (node (lf 270363) (lf 1004384089891045384) (lf 270363) (lf 270363)) (node (lf 5033730061) (lf 747674509326467084) (lf 5033730061) (lf 5033730061)) (node (lf 140753663541484) (lf 1062964968028782640) (lf 140753663541484) (lf 140753663541484)) (lf 837759150552727568))) (node (node (node (lf 4630618117) (lf 131951059927056) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128457) (lf 122606687223846) (lf 57727649128457) (lf 57727649128457)) (node (lf 118211661586583) (lf 8117369114535909539860) (lf 118211661586583) (lf 118211661586583)) (lf 16980484285)) (node (node (lf 3154255887) (lf 7896161319033439420456) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 1004418178912763974) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827035) (lf 8707664933691781955620) (lf 1827035) (lf 1827035)) (lf 3391773)) (node (node (lf 12282159239) (lf 9150593962542034059310) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 846751500763267080) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 882798990016774186) (lf 7315742795) (lf 7315742795)) (lf 3211609)) (node (node (lf 999887088542466190) (lf 1004418174752014344) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 100949364644900102929465358) (lf 1062926485121531916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 990889780731052082) (lf 16309182643) (lf 16309182643)) (lf 1134999476013858856))) (node (node (node (lf 4764803079) (lf 8855401004873196158992) (lf 4764803079) (lf 4764803079)) (node (lf 837765199679471754) (lf 6375997488) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1794139) (lf 8707709960891962720276) (lf 1794139) (lf 1794139)) (lf 2056439)) (node (node (lf 44533509398541) (lf 119858445107246) (lf 44533509398541) (lf 44533509398541)) (node (lf 3825655861) (lf 122610311200848) (lf 3825655861) (lf 3825655861)) (node (lf 843843) (lf 882795693897973796) (lf 843843) (lf 843843)) (lf 3227943)) (node (node (lf 10537361547) (lf 1008926169741606964) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504384708614) (lf 882780299124572168) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091621) (lf 97861903990832) (lf 139104396091621) (lf 139104396091621)) (lf 3211625)) (node (node (lf 352291) (lf 1004413776973873164) (lf 352291) (lf 352291)) (node (lf 62127843434513) (lf 882782498147827724) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 945857082321141816) (lf 7986667575) (lf 7986667575)) (lf 16107462768))) (node (node (node (lf 9740061023700435124228) (lf 131951865233436) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941189333009) (lf 122607492726834) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241869853) (lf 990873288862040084) (lf 6241869853) (lf 6241869853)) (lf 2105597)) (node (node (lf 5570207763) (lf 131953878499386) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665754) (lf 6051162634893771505672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 882796790993518630) (lf 7315726437) (lf 7315726437)) (lf 3359031)) (node (node (lf 85837127663781805736280084) (lf 8043744303011894837332) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7181393995) (lf 8117234002149041668108) (lf 7181393995) (lf 7181393995)) (node (lf 16040943791) (lf 107757508788272) (lf 16040943791) (lf 16040943791)) (lf 3219847)) (node (node (lf 30239724216359) (lf 1004413777510744084) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211795902611) (lf 1062926485121990668) (lf 118211795902611) (lf 118211795902611)) (node (lf 140754200477880) (lf 990895279094595644) (lf 140754200477880) (lf 140754200477880)) (lf 1080963977066709046)))) (node (node (node (node (lf 1335431) (lf 7822176171160722800656) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 1004418176631062564) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832804051) (lf 846758097833033748) (lf 14832804051) (lf 14832804051)) (node (lf 114852675792889672121417788) (lf 1062960569982255178) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1155085) (lf 119858042454056) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 122608700489796) (lf 31339638579221) (lf 31339638579221)) (node (lf 139103322218653) (lf 801730896981262372) (lf 139103322218653) (lf 139103322218653)) (lf 3408145)) (node (node (lf 85771907383428) (lf 138553498501216) (lf 85771907383428) (lf 85771907383428)) (node (lf 516155) (lf 7305649318299359805448) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 909818389563260966) (lf 16577781927) (lf 16577781927)) (lf 3293511)) (node (node (lf 778267) (lf 1004396184519131144) (lf 778267) (lf 778267)) (node (lf 6241787973) (lf 7231889365801174908940) (lf 6241787973) (lf 6241787973)) (node (lf 17181843692) (lf 6936804531906789441586) (lf 17181843692) (lf 17181843692)) (lf 1080953530431176720))) (node (node (node (lf 9463472261) (lf 8855220860888101011472) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 122606687420454) (lf 101716168335497) (lf 101716168335497)) (node (lf 1108007568553853078) (lf 7231952420594004721684) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1056891)) (node (node (lf 9731956871) (lf 8855401018067335692328) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 1062972120894373958) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321745) (lf 828752496758816804) (lf 6510321745) (lf 6510321745)) (lf 3359007)) (node (node (lf 3825377289) (lf 954876376337989684) (lf 3825377289) (lf 3825377289)) (node (lf 1663171) (lf 1062924286098276360) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 7453367404769078444074) (lf 16846266603) (lf 16846266603)) (lf 3375457)) (node (node (lf 6509830173) (lf 1062972116733624328) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717199) (lf 7231952416195958210572) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980582629) (lf 8707854092572713254962) (lf 16980582629) (lf 16980582629)) (lf 12215148598))) (node (node (node (lf 10134560903) (lf 9150593946049359642640) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 6980100144) (lf 1433647) (lf 1433647)) (node (lf 121510733373595) (lf 8117450179329202356244) (lf 121510733373595) (lf 121510733373595)) (lf 2023647)) (node (node (lf 82209907429036952849072136) (lf 138550143057966) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639541) (lf 129757338239056) (lf 8120639541) (lf 8120639541)) (node (lf 1925349) (lf 990882084149657636) (lf 1925349) (lf 1925349)) (lf 3244331)) (node (node (lf 14698111123) (lf 8265096208204882935862) (lf 14698111123) (lf 14698111123)) (node (lf 13893165191) (lf 1062924286098735112) (lf 13893165191) (lf 13893165191)) (node (lf 138554573168874) (lf 882806686598234160) (lf 138554573168874) (lf 138554573168874)) (lf 3285391)) (node (node (lf 1400995) (lf 1004423672578670604) (lf 1400995) (lf 1400995)) (node (lf 62128917192721) (lf 891789697402585100) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130743) (lf 8117513249515194957880) (lf 16712130743) (lf 16712130743)) (lf 16644595832))) (node (node (node (lf 9731907717) (lf 1080949679992504348) (lf 9731907717) (lf 9731907717)) (node (lf 1369121227842846736) (lf 1004411580903374904) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53332555767837) (lf 747687701318516772) (lf 53332555767837) (lf 53332555767837)) (lf 17248952545)) (node (node (lf 12013707411) (lf 131955220676686) (lf 12013707411) (lf 12013707411)) (node (lf 103916399583387) (lf 6936606350433440595976) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693605) (lf 91266444820518) (lf 7315693605) (lf 7315693605)) (lf 3506487)) (node (node (lf 103914386186381) (lf 8265123246295321624660) (lf 103914386186381) (lf 103914386186381)) (node (lf 129207314800843) (lf 738667307924226060) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 909835981346619440) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3441021)) (node (node (lf 100617059377319) (lf 990873288258060308) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929206034056162730178) (lf 6936714443421567451156) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389615707) (lf 909834882237677636) (lf 8389615707) (lf 8389615707)) (lf 1116994973108994106))))) (node (node (node (node (node (lf 286725) (lf 1008922875703066708) (lf 286725) (lf 286725)) (node (lf 6715398561535624495238) (lf 1004393987374891044) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1744981) (lf 738671709728833556) (lf 1744981) (lf 1744981)) (node (lf 16980599003) (lf 107759119499332) (lf 16980599003) (lf 16980599003))) (node (node (lf 2885787659) (lf 8855392004271011168284) (lf 2885787659) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 101162049855544) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241820701) (lf 7453232293481722200100) (lf 6241820701) (lf 6241820701)) (lf 3219847)) (node (node (lf 14161240211) (lf 136353669906516) (lf 14161240211) (lf 14161240211)) (node (lf 1126003273486385306) (lf 6789068426640514777096) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876165) (lf 801732000116785190) (lf 1876165) (lf 1876165)) (lf 3522875)) (node (node (lf 121508719730837) (lf 8855446079352376918102) (lf 121508719730837) (lf 121508719730837)) (node (lf 8634058124478159274122) (lf 7453223273088327909388) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722695729) (lf 990902974870536240) (lf 62129722695729) (lf 62129722695729)) (lf 3473791))) (node (node (node (lf 1089541) (lf 100065222246416) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 122606686961702) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832804037) (lf 990873288056373268) (lf 14832804037) (lf 14832804037)) (node (lf 16980598973) (lf 115455700910160) (lf 16980598973) (lf 16980598973))) (node (node (lf 702640716170477700) (lf 8264925063722461151272) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286613) (lf 122608700686404) (lf 33538930286613) (lf 33538930286613)) (node (lf 1135030266232471708) (lf 990882084149395492) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3326229)) (node (node (lf 116558702747780) (lf 1008901980485484590) (lf 116558702747780) (lf 116558702747780)) (node (lf 12617973920) (lf 6567788562548890320904) (lf 12617973920) (lf 12617973920)) (node (lf 66528037642281) (lf 91266445082662) (lf 66528037642281) (lf 66528037642281)) (lf 3457359)) (node (node (lf 1826977) (lf 1004406080123928584) (lf 1826977) (lf 1826977)) (node (lf 7315529741) (lf 828739301008605196) (lf 7315529741) (lf 7315529741)) (node (lf 2056435) (lf 7748479285549995622450) (lf 2056435) (lf 2056435)) (lf 13087604776))) (node (node (node (lf 11074117765) (lf 1080943082922737680) (lf 11074117765) (lf 11074117765)) (node (lf 101166412513416) (lf 1004423674591936554) (lf 101166412513416) (lf 101166412513416)) (node (lf 794711) (lf 828743702276407316) (lf 794711) (lf 794711)) (lf 1007711)) (node (node (lf 11745222791) (lf 9150666016837537234984) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 111057654505546) (lf 135801968418983) (lf 135801968418983)) (node (lf 1153045214564941984) (lf 7453331372673524531236) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195173)) (node (node (lf 1269787) (lf 963886874261880884) (lf 1269787) (lf 1269787)) (node (lf 14295801989) (lf 7453313342881852227592) (lf 14295801989) (lf 14295801989)) (node (lf 16846250187) (lf 8707773023381373927466) (lf 16846250187) (lf 16846250187)) (lf 3514795)) (node (node (lf 1319069) (lf 1004393985764278284) (lf 1319069) (lf 1319069)) (node (lf 1071978770998018190) (lf 828739304229896204) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 138555110080740) (lf 7748515317645549535288) (lf 138555110080740) (lf 138555110080740)) (lf 14362632278))) (node (node (node (lf 11208417415) (lf 8264898035527627112476) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 1004410480989077554) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029675162) (lf 8707773011286746021908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658067553)) (node (node (lf 720655664502898824) (lf 16643981364) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711622825) (lf 1062964968028889170) (lf 16711622825) (lf 16711622825)) (node (lf 1990887) (lf 990882084955062308) (lf 1990887) (lf 1990887)) (lf 3211569)) (node (node (lf 51129237069837) (lf 8265096221399022469198) (lf 51129237069837) (lf 51129237069837)) (node (lf 1622212) (lf 6789068428839538032652) (lf 1622212) (lf 1622212)) (node (lf 7584210991) (lf 1062950674377408560) (lf 7584210991) (lf 7584210991)) (lf 3539313)) (node (node (lf 88255274414891845003001860) (lf 122605479002132) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 102158438020456222141603906) (lf 945832893065330700) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 882808888037507132) (lf 16577650871) (lf 16577650871)) (lf 117658683621428)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008926174237950042) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1004406082002976804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132995625029) (lf 7231871355800711905300) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846250171) (lf 8707854102468317904964) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403029131) (lf 95668786282536) (lf 10403029131) (lf 10403029131)) (node (lf 837769598262853778) (lf 990895278490615868) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709890978005) (lf 747687705076613156) (lf 123709890978005) (lf 123709890978005)) (lf 3457287)) (node (node (lf 3557007381) (lf 136353804124246) (lf 3557007381) (lf 3557007381)) (node (lf 68723570860085) (lf 6125057697579801018376) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449944167) (lf 7453367402570055188518) (lf 7449944167) (lf 7449944167)) (lf 3195205)) (node (node (lf 8117414157133615939732) (lf 9150593986731289870426) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5436432397) (lf 8707601870102859120652) (lf 5436432397) (lf 5436432397)) (node (lf 111225898279995991998988336) (lf 120952453726256) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 13087408144))) (node (node (node (lf 4630585349) (lf 117657408552976) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 1004410480183771174) (lf 57727112224777) (lf 57727112224777)) (node (lf 990909030104334484) (lf 7453286327881157722132) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249050813) (lf 129749620686928) (lf 17249050813) (lf 17249050813))) (node (node (lf 85771370446980) (lf 1008898681950601256) (lf 85771370446980) (lf 85771370446980)) (node (lf 11363464596172608782356) (lf 1004413780866187334) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 778327) (lf 6936777502612443775012) (lf 778327) (lf 778327)) (lf 3473689)) (node (node (lf 5838921751) (lf 8265105211006091182126) (lf 5838921751) (lf 5838921751)) (node (lf 17181376672) (lf 765686710423339016) (lf 17181376672) (lf 17181376672)) (node (lf 13282196226605860044840) (lf 990883184466690086) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3277139)) (node (node (lf 1237135) (lf 74773166686216) (lf 1237135) (lf 1237135)) (node (lf 7315628045) (lf 76971183046668) (lf 7315628045) (lf 7315628045)) (node (lf 16577880243) (lf 882803390479368242) (lf 16577880243) (lf 16577880243)) (lf 1008898686447255592))) (node (node (node (lf 13221798021) (lf 8855364976076177129488) (lf 13221798021) (lf 13221798021)) (node (lf 102816082649227) (lf 122608700391472) (lf 102816082649227) (lf 102816082649227)) (node (lf 991317) (lf 846758099175309332) (lf 991317) (lf 991317)) (lf 2105591)) (node (node (lf 26939175854093) (lf 113261375242286) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107986675685179542) (lf 115455096930384) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 942181) (lf 8707709969688055742500) (lf 942181) (lf 942181)) (lf 3326245)) (node (node (lf 3959644171) (lf 981902372551442484) (lf 3959644171) (lf 3959644171)) (node (lf 12027736550504854511682) (lf 846751502105542664) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8389533805) (lf 846774590507466800) (lf 8389533805) (lf 8389533805)) (lf 3309923)) (node (node (lf 1843361) (lf 1004406080392364044) (lf 1843361) (lf 1843361)) (node (lf 5436465169) (lf 846753702739410956) (lf 5436465169) (lf 5436465169)) (node (lf 138555109966036) (lf 909828285167910968) (lf 138555109966036) (lf 138555109966036)) (lf 15033720928))) (node (node (node (lf 1140924423) (lf 116558702215196) (lf 1140924423) (lf 1140924423)) (node (lf 130853629149326) (lf 990889780932476978) (lf 130853629149326) (lf 130853629149326)) (node (lf 6510321755) (lf 8117513229723985657876) (lf 6510321755) (lf 6510321755)) (lf 17249050873)) (node (node (lf 87970662154376) (lf 136351656640566) (lf 87970662154376) (lf 87970662154376)) (node (lf 67623924949019) (lf 1062972122370768988) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990819) (lf 801731996492890150) (lf 1990819) (lf 1990819)) (lf 3391797)) (node (node (lf 51131384569869) (lf 8855446074954330406990) (lf 51131384569869) (lf 51131384569869)) (node (lf 1605768) (lf 7453151215494289850380) (lf 1605768) (lf 1605768)) (node (lf 16175194319) (lf 103361072824368) (lf 16175194319) (lf 16175194319)) (lf 3424633)) (node (node (lf 1026913085091496068) (lf 882786897200971796) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 102158438020456222074355730) (lf 8707809035685718540300) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259417144) (lf 990895278289190972) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 138549404860468)))) (node (node (node (node (lf 1335429) (lf 85771570872336) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 90166329475108) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241820693) (lf 765693305882492948) (lf 6241820693) (lf 6241820693)) (node (lf 14020102025499227553884) (lf 1062958370959196230) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 11476885643) (lf 113260972589096) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 909834883244310596) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103053766813) (lf 765702101975515172) (lf 139103053766813) (lf 139103053766813)) (lf 3178765)) (node (node (lf 83418980840616371454885892) (lf 136354072559706) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16980091067) (lf 6789140484234552836104) (lf 16980091067) (lf 16980091067)) (node (lf 16040911047) (lf 882796793409601574) (lf 16040911047) (lf 16040911047)) (lf 3162439)) (node (node (lf 778273) (lf 738665112055087112) (lf 778273) (lf 778273)) (node (lf 7315628107) (lf 747674510937079820) (lf 7315628107) (lf 7315628107)) (node (lf 16175186156) (lf 120953259130928) (lf 16175186156) (lf 16175186156)) (lf 927831143100301328))) (node (node (node (lf 2483200005) (lf 136349106503696) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999369) (lf 1004418176765280294) (lf 57728185999369) (lf 57728185999369)) (node (lf 1108007568553951430) (lf 801722104512135188) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980353213)) (node (node (lf 5301739535) (lf 8265096200508301541416) (lf 5301739535) (lf 5301739535)) (node (lf 93694038668630720082395158) (lf 990900776048754758) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827031) (lf 6936804524210208047140) (lf 1827031) (lf 1827031)) (lf 3440925)) (node (node (lf 14429642887) (lf 9150666020136072118318) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 882780298319101960) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 6936777505910978658346) (lf 7315742763) (lf 7315742763)) (lf 3293529)) (node (node (lf 1318945) (lf 1004423672310235144) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929432590) (lf 7231925394598193938444) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980582643) (lf 97863514849330) (lf 16980582643) (lf 16980582643)) (lf 11678277678))) (node (node (node (lf 4765048839) (lf 9150548910053085855760) (lf 4765048839) (lf 4765048839)) (node (lf 1053937981793255562) (lf 14965932080) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51133398278219) (lf 7453367392674450538516) (lf 51133398278219) (lf 51133398278219)) (lf 2056431)) (node (node (lf 44533509398537) (lf 123156980039726) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524279136309) (lf 6980100176) (lf 66524279136309) (lf 66524279136309)) (node (lf 942187) (lf 8707745998485074772004) (lf 942187) (lf 942187)) (lf 3309863)) (node (node (lf 12550643867) (lf 1080983764853276724) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821735768159698950) (lf 882780300735184904) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135039063399416036) (lf 97863514603568) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3309929)) (node (node (lf 417827) (lf 76972189941772) (lf 417827) (lf 417827)) (node (lf 7584096337) (lf 8117450174931155845132) (lf 7584096337) (lf 7584096337)) (node (lf 16712130803) (lf 990893079265935416) (lf 16712130803) (lf 16712130803)) (lf 16107044931))) (node (node (node (lf 92918464454791) (lf 136349911810076) (lf 92918464454791) (lf 92918464454791)) (node (lf 62125695688745) (lf 1062972119552196658) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725718605853) (lf 8707854076080038838292) (lf 68725718605853) (lf 68725718605853)) (lf 17249018097)) (node (node (lf 5570453523) (lf 136351925076026) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648939) (lf 6124949611188743929864) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258181) (lf 909818389160394790) (lf 7047258181) (lf 7047258181)) (lf 3408183)) (node (node (lf 85837127663781805736280076) (lf 8265105231896812109908) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 58829979639883) (lf 666609717644263436) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 990899676335603760) (lf 16040911055) (lf 16040911055)) (lf 3375485)) (node (node (lf 88859811120685952419553314) (lf 81370236452884) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 120410819158163) (lf 6125057704176870785044) (lf 120410819158163) (lf 120410819158163)) (node (lf 2056315) (lf 8707854098070271393852) (lf 2056315) (lf 2056315)) (lf 1116992774085738550)))) (node (node (node (node (lf 1204363) (lf 8264898028930557345808) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 1004423674189283364) (lf 57727649128487) (lf 57727649128487)) (node (lf 121510330785941) (lf 882786895388868628) (lf 121510330785941) (lf 121510330785941)) (node (lf 14020088513050138345532) (lf 8707809069770579001418) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1946296333) (lf 123156577386536) (lf 1946296333) (lf 1946296333)) (node (lf 33538661834789) (lf 1004418178778546244) (lf 33538661834789) (lf 33538661834789)) (node (lf 1135030266232520916) (lf 828752495148138532) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3457297)) (node (node (lf 954848892909928580) (lf 136355548954736) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516151) (lf 738665111048454152) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 909818391173873702) (lf 15503777959) (lf 15503777959)) (lf 3162443)) (node (node (lf 86441664369572614215221262) (lf 74773166424072) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315529797) (lf 765688907835981836) (lf 7315529797) (lf 7315529797)) (node (lf 1990771) (lf 828760193340211250) (lf 1990771) (lf 1990771)) (lf 1080943082922860560))) (node (node (node (lf 10000343173) (lf 9150368766067990708240) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 1062972118746890278) (lf 101716168319113) (lf 101716168319113)) (node (lf 9076798001593970114710) (lf 7305739396888977145876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056887)) (node (node (lf 11745239183) (lf 9150548923247225389096) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957911) (lf 111057050402890) (lf 101717107957911) (lf 101717107957911)) (node (lf 106390194929471084095471648) (lf 8117396144929766834212) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3440927)) (node (node (lf 172041) (lf 963883575726948404) (lf 172041) (lf 172041)) (node (lf 1728707) (lf 801715505831755784) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 882798990822244394) (lf 15906726091) (lf 15906726091)) (lf 3408225)) (node (node (lf 270353) (lf 666609717040283660) (lf 270353) (lf 270353)) (node (lf 131405532684431) (lf 7453313345080875483148) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980582613) (lf 1062947375842918450) (lf 16980582613) (lf 16980582613)) (lf 12483584058))) (node (node (node (lf 11208302727) (lf 9150666003643397701648) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349415) (lf 14966128688) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003407855819) (lf 882786897804951572) (lf 138003407855819) (lf 138003407855819)) (lf 1958111)) (node (node (lf 82209907429036952849055752) (lf 14227767348) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 990907373118521426) (lf 8120639529) (lf 8120639529)) (node (lf 1990885) (lf 90166933454884) (lf 1990885) (lf 1990885)) (lf 3326251)) (node (node (lf 12550627467) (lf 8265105215404137693238) (lf 12550627467) (lf 12550627467)) (node (lf 15503909063) (lf 6051198665889813790732) (lf 15503909063) (lf 15503909063)) (node (lf 138554371817700) (lf 101160438923312) (lf 138554371817700) (lf 138554371817700)) (lf 3375473)) (node (node (lf 1466531) (lf 122604942589964) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 909804095912099852) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 8707809059874974351416) (lf 16577880279) (lf 16577880279)) (lf 16912769148))) (node (node (node (lf 11342520453) (lf 7822239228152575868956) (lf 11342520453) (lf 11342520453)) (node (lf 1369155862660497448) (lf 1004413779926663224) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 8389402717) (lf 6567788577942053109796) (lf 8389402717) (lf 8389402717)) (lf 2105585)) (node (node (lf 14161191059) (lf 136353267253326) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393259) (lf 630578721601978376) (lf 138001394393259) (lf 138001394393259)) (node (lf 6778560549) (lf 1062940778772693030) (lf 6778560549) (lf 6778560549)) (lf 3522871)) (node (node (lf 88521223348365) (lf 8855446078252865290324) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053962173398212802) (lf 6789140486433576091660) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 108857020432432) (lf 1974385) (lf 1974385)) (lf 3506557)) (node (node (lf 96218610196615) (lf 1004423673115541524) (lf 96218610196615) (lf 96218610196615)) (node (lf 8043744303020015894674) (lf 7231862348601457147924) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615675) (lf 8117477227315245695044) (lf 8389615675) (lf 8389615675)) (lf 1008919577168183374))))))
set_option maxRecDepth 524288 in
private def p24255 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeda1f6c33707d92bce20c8af29e170ce47854127896a049a264c4b309913b4e0e78ed29dd7076c7754c6f867231ba779c3391de53be60ee8ef89de30cfc7784e9f8a3e3a7a760c1d91d813ab60e18eac9d67072c7594e99867a3a6274dc33d1d353a8e2da8ea29cff0cf473f4e8b89fa397273bc1c91ced1d760ef875c82a30c740a84e71867a3a2a720c3331ce1125e24b8e4083d707640f541ed83b207b212ac1dd04a9095e0ee82569e430cf46374463896a118a1a4c33906910e1e19e838687030cf41c0437f867a0dfa1e1c4b907850f0625c83c0878f12e41e343fd867e0ff2106c1db041908260ed8208841f076c107425983ba0962147c1df051d0a4e0ef8292880b0cfc20243ff867e0ffa103c1db040d10fe25b843e887b12dc21e443b896e10ea14bc1df052d0a460ef8290852b077c14a425b83ba096a1b1c33b06c50e0e19e8382870b0cf41c24403867e100a21bc4b7086d10e625b843888d712d42354467896a119a232c4b508c911a625a8468898712cc26144c189661302263c4b3098d3c1e19d8f069e3f141474e4ee9867e3ba276fc1dd1dbd07be28481ee9d63071c75846cb896e1b2a0c9c1df03251b6e02686da9e3b15c42cd4f1b81da018c1054f19813a039278bc03d01051ab63b886ac9e2b081c106851904dd3c4e07f81249e2309ac06380bf01053c3e01c83429e1b139c2e346f98ee21be2785c50306913c26330826903693c1e035851f06c53c1606380c300490d0e1988342898b12642624d6d984e35b40b48bb08b273c042c94401867e10023a4c1bd0e9205d435dc70b0d753c0e30483029e0315b42b584f09dff054c012476f8ee21dba77ec05f007e020a75dc50b1d7510062da84009df712dc71f8eeb0bc610f2200c10908013be619e854b09e13bde02f80829deb14dc04384d904961d4436fc7090dbd3bce02783489de303fc2014eef8a3a3baa776c01b01053bae02f820c9dd312d425b83fc8a3b147428c8660850f075c1434ee7867e03fc2004ee58c120c12771c33f0801099605a82649dc318241834edf8a96026412c4edd8cc6186a76dc1c7064d07c60ec850903e13b6627b852c9daf15e42ba84f0849b0754043824c899319f42644ed38d020cba768ced11da62f5c1c98bf29da73b44769839117b53b5627b83429da70e5c768cbe517c20ea45e94ecf874a0e841c78dfe9d9b195432685f49d9708d410e8b96965b2cb459e821f16b93b26332861a9d8f33d41118d789d8b0e641ca8e0e9d7f076475f47138e761c4a761c5090b8d3b0602381ea9d7f011c0f84ebd8a0218d42e346a78e121a9a75dc04f0e5d38fe28f8e3e9d7304540ba4eb78cea18ea75ac681039e0cb2759c0bf01d53ac618c8eaf8cea0cb2756c4ab0cda0f7425f4eab83960cb2754c6d90d893a9e749866f0cc13a9619d84b9096e0d8a375c6811d49022e045824a81df1dcc37540e981de069407441ef83b2012c0f74ea58966073c26440e78182039a751c10908090ae618f82b89d430cec03280cb06c53a7e15e8e3e9d3b011c3974e9b81260e0274cc15902aa0e0274bc4b70ac200940a981b48dc31e0c3704173895612fc0b98e958e7e1ad63bd86b49d27181430184f09d23072c747c0bf01d93a366528cf9042e2ce2058c5430af902b605680130161082e0ed820a9d17024c1c14e3f83b638fa744cd930726360a743c67b05c60cba742ce851c123a046fe4e859d0a0e541c98bec9d0b38741d68bde9d07151c1c1837f0042182c2784e8187360e4c5ea4e4b8972032c7254e7f81260e121e2c33b04e20f1403583629cfb39f470483ab17d939f61d483af17a939ee69483ad172939e65f48e2d075a38123a2c7470e8918060e580ec82a318040a882f49cef12cc24d84c49ceb12d43088660832716d40848292832306440d081929ce713e40f34e718a2a015c1aa4e6f83ca1a4e03a86c70eea1a4a736c045023939ae07e8e69808a399e0c1811c9ccb06240574e63845e0792730c6850e19397e11481e49cbb074401981e89cb7017402d80111cb20bf40da475b8ed61d6a72cc18101c6029a72bc17d036939560c2811e8ebb16cc30882948d97179c09c843a8d4b045c365875d0d49394e0d281a304e2196c16741278c0e119a090c127002a0482728c4b30991393e19e8e4e8b3b393408e45978b2e19442ce4e4f8a9602641c14e4d81f603e40da4e4b8af60f1271dc57b04e10f2625c857b07911d560ef8e3a8e3f12e41e2471d8e761c7238bc7730e3d1a1634287168e5f07640f74007800e000428981f88db70ce436d46d98ee61b62001c007000614dc12545358a6e14d469e46898d121cba343c6870ea91c6634387189c93142c72346db8a0e10b41a446d38da61dd436d46d18ee61b4236ec76b0db9391e0ec81f09c8b144c29640df81be390e3a1869f8ec61a7a2b0c133026e00922aec56109ba157209ac13502620092720c60702b2119a71fc06b041938f618a85cf838e0cb22e4c5cf09be17226e3c409082a371a6f1c58b0b12378a71dc0fd0b560a4a0f2c1d103c938e63268157060935be71c85890b0a35ba71ccd710b1637e271bce371ab2162c6df4e378b1216146ab4e3580c6019c0da4c6f80920d22581c04502492bce205841518dd00a671a8af3005200b45af4af39c6a2c0c0198af29c6b00ac018803715e9) (q (ReplayFast.packedGroup 6 0x12c0f85003885606140905001803e048a7ffc18516053ff631985c89ff716a431985cc9ff3144402a82ba9fef144476c4ff58b4203dc1f54ff3807e10947f8c0ff02453fbe2838fed80860d227f5c5a91de13fa62d58290840f017c1034fab8ace3eaa7f3c1dd03b609b27f2c6770b2916be2d985ae9fc717fc30e4fe18c9e10f27efc6511ca13d0638f83c706fa3d027eec1630c22119a05ec0bb017a009224dc49b0cf23bba7edc1cf09853f66333847106a93f5e237837107963862097c5d5025e07ea7eac1cb1fa70b9c5994fd184e23d3c3288e3c9f9f0c4447a4fcd8d9e1b027e5cd9b16ba089c675422b845632a25a5c4ff06852cce33d832e962f2c5c5998cc1044e3592599c235045e327a58bcb33169608a458b4fc98ac210f27e3c2d90256174c0fd4fc58892113c4bb4dff8bfa0812083ced10ec637fc1d68e228207041c08181b49f87153c4524fc18a9e248a7dfc3f1086d3ef67de885d079621427dec3d9079e25c27bfc0c90ade3dfa7ddc157060d3ee6326859a9f6f15ec06583c69f6b0d941244fb38122150412b4f9f8b56172a7b0c1bb0cca027c7b04f539c86036a359c03d014d03461f8843a819f052418e81bb01a205c406780d30d1e1ab40a240d18d6e1acc356868d01a20512741c5010b8d22364468e83123d3d462bd8f9e9d8b09ac0d782d09d073b142a783151d6a199448d847f1d053b16762854f07b6184c7a945498a920962762c54f11ce3b1423f848512363ec44834ec58cca3b143408ed311ee3e8c2ff82e10c3a23bc3bb82830e0205447a889169d8b23dc48d85ff1d893ec63408e76911b223441b4faf82ea06640a24fad837a0f5c7ae488d923e199430988e7111a02b42ae88770a9e027c0dd810f16f204842458bf302f21ae4247877f122e17f430e4fab84f2163a446c88d0a9e199448d8e839d5a1dee3bd873e911b11fc245888c88f711ec7414fa98e4e1d0a0a9c153023206327d0c12f1f411bbe15786ef0d553e9e09c843c9d073b247418eac9f4b09e446d4fa384f6228a7d0c4af063a17541418f3d85721bfc3a742058cce3cf20ffc27103fe08141744f9f819609c27cec64d0ca23e6e2348f9983561c7a7c9c2e1065e193c3288f929f2f1aec30d4f2589063c927cac1ab08d13e4e0fe8271035e0b3a3b3c0cb0ecd3e46343870e9f1f01247854f8d807e39e40124f8b835603b27c4c35d07853e1e07e81229d133a246ba4f8589ba13ac2e54f838a1207b27c0c0410a0a391a7bfc35d078d3df61ac83669ef719c42cd4f799e9a0d0a7bbc67f1d553cb63398f2c9d2f029474b415582a605540124eaf83963aba7bac1530232063a7b9c64f0caa18ea7b8c3951af53dbe2ef86608b5f16bc3304f6d838e3dae33f832c9ed3012c7234f678a5a3d9634386c69ec70fc4233865508753d862a780b50ace39ca7afc5a50b953d76241866706a93d6e32b83069eb319fc2cd4f578ce21e2a7aac6810392131c0c48eb29ea715746c94f518922131a762c66d1d8a3ab27a7c26b04e215d412c4f4d8d9e1c52370c6e10d353d2e3398ef49e9302047a14f4781023a421dac56507691e061c18e848d771aec3c04f45810203a27a1c0c101d93d061ad84f09e7f017c1054f3d9d8a0d5279dc67d1de93ce628281ec9e6f05642344f3582c618442344f3386b20f0a798c11102e93cbe05f826e9e5b12747774f2b80821cba1dac0b707693ca604980ae9e4f0e7c5d54f1582ee3a541aa4efb839a131a77ac1cd1ca13bbe0e484c69dab0d543a287648ecf15ec137459181ba1d9c2c84ec58c3a3a0e3a8873e9d03088c6544e7d838e0cba73cc05b00ba06d206fc3dd01be3ab2739c0db0b1e1d9e35187669cbf00640414e5b86b210f272cc0b701b91e2e2b7859a8f1301040f547878ae209b23c2c70105e91e0e08485b505291dee3a886208ef3075477a47758032396a3b9c1db1e291dc60ed8eee82e706f40b9476b83b63bea3b4ce7d1cf1131625984c48ec70e6c7624539805e3b52132c32104c9022e29c808a8e8f0744739473b871a3a02385c03d1cb11c2619e8e82897f13e472f424b83aa092a1bdc33506f50d5625584be869f0ccc1a742bb86660d520fdc31f0575074e0e981fa83ef074c0fb41f983a607e215bc31f056d0bce18e82f283cf07440f341e383a2078a0f4c1d103d10fae19b83ea86a30ccc1a8435386660d4a1abc33306ad0f9e19b83e687df0cdc1f743e9866e0fa21dac4b107691af638586bc8e0f1c2c38346ff8e161bfa351c70b0d45067e3a3819e8d731d1c35c46a18e8e1a82358c7470d61003e384800e8d9f1c2436746958e121a52345c73b0d151ce639d87388e6f1cec39b46998e761a62398c73b0e6101663b180588ec31d8c3b047278ec61c9a378c7710de11d463bd87788e071dec38146ef8ef61bba346c7830d191c863c187208e031e0c38046f58f061bd2374c76b0dd11cd63ba87348dcf1dd437346c38ee61b0a341c7730d051cae3b9872a8c971e1c325474f8f16192a3a6c7890c951d2e3c2864a8b471da42d144d98e9a1362361c74b09b11b063a884d88d7f1d3c26c419f8d82067a35ec6c3033d1a3e35f819e8d1b1af40cf40598d1e0162007c68d001d1a2e345800e8d071a0c0074f25837a12ac25f873f0ef61de42ff861a9e470134214834885eb0c7417a43b78962) (ReplayFast.packedGroup 6 0x3c1c5094ac98b5610ac8374a23896612d42138a23159139164fa838f13f1279625b84b90a2614444f28f0713e50f9625b84b90a2614445198f07155d0d361f2834d0d052bc625b84b90a261444575ca2f1e0e2a52572cf0706d52b6625b84b90a26144455dca391e0e2ae2553cad90db62a9c55d8399154f2a9c5624ad993fe0e644fa4abb872a2a8a553c3ab15312a462d58a7581fa0a52500c2bd0ea9062e0c58e4493bf08fc79549cb89fe41e24c0c509130126ee2d59086930301047234975896a12e474d418b83161084572842d140204fc4dd8365157610c42138aeb15b212f44e583a513bd062e4ba8aa70a0e1b6c1a48049031525e653a84b3096e25e4223898094eb12cc25b84511f89062e4ef8a7515223ba457284b3096e069c0d68a01031605a420688829593403c25981a7035a12d436d90b494eb29d45758975154e2b2436d8a00959325d45538ee915ca12cc25b8411027e26ec1b28abb08622b6425e897694eb12cc25a8a238c6e127a4bacee915ca102c53a8975007200ec5118a0094eb13cc27d8af114ea297a441c883088e221253ac6352176173252fc653034e0cb2524c653034e0cba1a9c0570a2a0d4a4bac34312ea12cc25b8ee915ca12d44be89770862292452f8aeb0c6642f252fc457215d292625984b9096e2aec7838a3d096a25f47748ae50cbe06cc8648aeb08ae2b248638a4904e6297c49649758e1a194c25984b70cba12d4223845112ea25e42fa8a7512f611c424f8aea94eb111c25b845112f21cac7748ae5128e436c1f585a114ea42ac500810f11060c640d381ad031e42e485e50ab896e1d5407e90aaa1b73ba457284b701e203d407b8a0114ea1d54855c123057a0b9401f804b147a22d485589ba9c8b2a9c7228ac907122b624b6c45112d943660308ea4a1af108477450d58b36155a825c4db209542e625984b52171434e31984b3096a10ac24f50d18a063c8a867c42307fd43360278e46a19712dc25a84b907020dfc00f84eb0809432625984b5093d431e25a84b90132152c1c344a38c6e128a862c5ab052942f657890bd154e430c564839b201e277a861c4b509720e041bf801309ba0d2285ece4507262b22511d0051445297e12f8a5ea16712dc25a90b2a08b16ac82250af9c8a2b224e5c4b7096a12cc4c184b9139625a2855c2171445391625a84b91d36429c4ef83ad15e1273625984b70972273442983cb109527361ec84b3096e12e41e7896893973a6c1b88ac89393277c27b89cb139242ac72285ed139a42bc1a187150d9e42a40f289c4a17713ac2af50af807600bc4e28993214708fc0f74e45939642ac4e489df09ee0cc4329865d1c8a1d5c38983430a7200ec4c989c5214e42c4851823f13ba17d4319842b0b9142ae203840b07fe276a4e4c9df042207bc4e449cb9382277c20c89cb0bd600e427b83430e1e1a1c8578e449397270401c84f708320d0c38786870e2a1a9c1a090ab1c8a084447390bb139e3af479c85ab138a0a8c4e550ab938200e427b841906861c3c34387150d2a1a9c38686d1068217b44e689c1218242ec4e78ebd0b56272c15189c51e72084485550bb938242f485d50c1896612dc85fc4510892254285ec9c1096e12d415582a1138a272c2d58ec30c6610bc0848404a17714042e485cb0c6616a42d589dd13b6272c0b680f50542045a85cc633093d0ffe25b84b507fd42de203841313b63ba62d48ee8a16b062c25043ff81fe0ffa859c33f1d4542c62828f2aa15f084479c89c9938a08a44e450ad85660a1a855c50503da08fc11c89c91326271c289805320d714ac835807493a7274c78389c6a15314147b450a7896a12e4852c53f06fd391627b84b709723fdc4e98f071c8a271a851c39107562752308c61102c60c1a850c1db03b2090284fc6770be942767c8852aa13717b4110852c90bb08d481a485790ba215a84cc05703f1425e2e98f3c8e071c0c17a50958a82156a849c2ab02d21a940f450918a7e0e0a847c54b0709423627a905f21173d940f25089893e0564253508785ee0a52842c5370499420e15e820ca1031444296507fa05a0fa283ec2bd052541ee1b1806106dd41e601d81e8a0ef049483ac01f015d3bc62d484591de12d2e01d8b4aa0e713fc80bc03b202d41c607b85a107d941be31985010b9941b629f855ea0d709e40fc4ffb8a023fea834c6d103f1419e00a801f0155419600c80aaa0c70054830c01f015139ce2a78e729ef33de43a3505f8a221614295505d8a22416282dc5ed0a5941662c5852aa0af14442954ee38b523b8a82ac42d0245414e2d484f0a0a3060c057504f807641367bc81e4a07300ec81c504b89ca157a347c6f90d1d412628085c509d6155a823c53f1ce141162fa85c6a087155c820c4eb0b8d40fe2d480ff084a3b8a81ec431057540ee008801b024540e67bc81e6a06f1c5436781e4a06b161c2955033889214b2818cf650a5540be29b86c2a05313e411682a9205140b6344871aa05713e4814cf670e8d409e27c90258a5a1d6436781e290bb1124228885290af215c223885ca04712c405c819ea0431b1c0f2501f8d9a079280ec51f00d6083a80dc53f1cfd406600c80a8a02f3de40f450158a220d3a809c4591cfd40462c38550a01f141c2138c6ea01b14fc2ab500b8a123afa804c3b31289401e2828ebea00b))) (q (ReplayFast.packedGroup 6 0x27e21f2ca3107bf08f402f9082822f3de44bc85110a26132c269850d096e12d408b8a37067e3a8c4fa8ee9084216a44f28af1080a00e4078801b06863a94386813f146226ac53480ef07bd045e7bc89790a22144c28684b3096e045c1f28375085a252c353c447128d0f9686088e7027e266c1b28a3105c63c8a1efd0ad1e45045e7bc84cb09a62bc480483df0856279407a803906861c3438a872b0d4e0fac08b844902ca12cc25a88e70b7e12921efd00915e20f7c2888513085e04341f2500995e23de4288851320120f961a6837313a60f9412650098996134c25980f500720d0c386872b07d6111c4a544a1830a12827bcc5110a26101c7748f79146e102c5784f79880e14442898ee9146e1034204834d15b2403c4e949798a22144c804834d13a6406c51b89790812102c56c900f15e125e628985111456402481a89f9045a0dd432e86530bea132c7bc8af1085a25e27bcc03b1ef1406e80489f506e940262898511156b05045154a2994d23c1c5144a37896e12e451b8f071569266e25b84b913563c1c4cd43e5896a12e41c98e9b07c928b602284b709723c1c7528a2d00324142515c4b7097229f47838a2a93a712dc25c89d29e4708f47754e67843208bc4cd4a8b89d6137c2af49f9896e12e483749e783aa097c045437386ea40d41a684b506e6271480d86db21a628545088391143d27060488256888b194c32e89c086e70dd40c58373088927062fa8ebc888b1b6c8698aa3007627d457084f908160d0c38a86cf097e296a1b9c18b09f20dd41a684b50ef2270480d844506e62a6401d840f06861c5436784b5203612fc5294445896a406c23689f5088a2a7a34bc0fd03062c0a1b9c34d0ef227041b9869706e9272621884bd15651a5e25b84b906ce0dbc19d907b00c213a434b89c907222a2c14f8a6693931394280865f0ca618d486a4697808a19640d680fd152200940488e67060d0dce1ba818b06e61a5c2f584f90db62bc4527822920491a5e1b985eb06ea0d340c584b51392406c34b82290432434c52d84b5203627d425984b513ce28dc5198a35097a115c4aa49e7897212dc78389e714a2295c1d98a528d2f00ec27c81e70d8e1a1c29683e521a60e4456c444595c20e4456143738d2e062c27c837513ea14041a684b511ce1de44e0901b088a0cc401d81e70d8a1b343898343080e434c2e5859f06e60e442078ac286e713e40e88ad9158a0dcc3614445896a406c4fa84b3096e2a6454f90d31546115c4aa8445129d27d621283fe93cf12cc25a84b9128211bc4a149c1939227423bcc6db06e91a5e1ba834d031608a410c8779144e12d480d818b11ce149c25c84b71e0e197c3298a5114ae166c8048a5286eb40d41a6818b1382278c7918a0509f20dd44f8803b0d2e1c5436784bf13cd1a5e25a901b13ea0d0c1c88407217227fa1bac4b52036403c34b89f886e712d425c837506e6250282cc4f90452416283cc4b50972024c1c34f23869a270483c89f1201e27fc4ba8f22a0f312d425c9078a06b10a481a90c9200e2812864c42921ba43244f850dda06a436e2858ebea19310a425c9035096a41e674d839313e92a9e3a9852888532a9c81a8185096612d42508aa7206a061402384291d7e02bc26d80191d4910a62148366a06b0d3480289c081bf070c06f502f83aa13d481741f78a26097c15a81f6954f40145534f6985260c22553caa7069a12d425c89c1140a27fc74d8f23872e27d2553c34d2152401c4e0477993921b6c4e8469793fe0e2c4fa434d954e429c34b834d154e1de47b484271e4540c61088eba9ed3430c791c3ad13e1290620e8ee88ef30ebc4ff4697869a028455386970ef20ebc50f4779a06a0eb4508469783160d3427a8aa7218e12d425c8697148241e47918f6914862bc454f81d50a6e0cdc26c87790e3209741c0837f003213947528a9508620aec7208055145e26a411d820a9ed30eb41a64f23a18e0eb483c8659035a2a7c2d08a6709460c1c5484efd9f223b62520d0c90d2f10b4861434d954e28140508a25096a12e41bf84dd1ed10286553818b206229041a68a05049a02848658ae8849b12dc25c85130a22421a050c0a109f2074425a84b9049a14cc1bf40a1810e00cc27c84b509721a5c36281e51cc6084410c89bd147e00fc77e80cd014205941c08a77803e0472126c3370db21b0c12685a105d62a4453b434d869a279c553834d096a12e41bf84dd075e0eb452d8f23149d40d621490c294832a9c863834d148140c68538aa68d3340c40f2434d954e429c0c58f670d8e1a1c11484f9154e0d344f2903514090d3632f86530b2a062c34c834d2186432457783ab155543261d683af15450d367b386c50066074425b84b50972432c1c0837f010a00642728ea52192161c486891511fa1f5c1d78ae1069a2ae2864caef075610b4555469983161a6421484b509720e041bf801909ca3a941b35011913e111c44d46999ece1b243ad86cd0d3200cc27c84b3096a12e41c084a1093e0dfc04281650c2614cc05080d520222b7285ec0fd02393d9e01984be9de73d9c0f24e458a163bca553ce45154e194c0d384a3065942ee1b28a12a16b00fc7768122a15f144c029822303f1398e27c8e62a15713e40f25087957a3c1c51f44a3830e12cc25a842b094541e620f83fea0df144c2888fc5940e) (q (ReplayFast.packedGroup 6 0x3aa515c52b0a22144c68e8d1b06ca0e546884a2984ea1e92513c0491e51281e58b822504662c824fcc08713eb14dc12549e588320d0a3bac45907090956048805b00be1dd47a78254824b393409249db8bce3e9a4e4c49513910ae62e982b893a70244046826e939b0d547d483b693930fc40ac477b8cda153c3bd8fac82b3056423349c78392130a4d5c543070d08de03281b4845708c411b822a933703cc0f349898a2607e24c2c4b9018206d2406c80d088e20524bcc4ab095e26224abc44d088626224aac283055d254e8038596929f15cc27848c18cae1c7a444c279016a0f747a98eac8ef302dc1ea8565076d1b0e22e83848d4b024412c4337881a0cda34bc1bd02e912f60e183d31fb105de0de817687c70f8c86b8697097a288c57044bd8d2e028425e83e30862288c0d981a715aa03ac4e64697814212f41f184b3096e069c0d684b508da1a5c21886db031a11bc2408475130511be25984b7096a2224237888a8d2f12f41f190d713b60e9456844bd87c6435c0508975201e1a5c25e8ac307162b4225ed0d7201e1b6c34b8975096612dc0d381ad096a10c425e8ac108ae260c240839708fe222456e89850c6a063a25ec65f0ca612cc25b84b9097a25a41e6859b130d1a5e4ba8ae1158a10c432f8653096612dc25c8ad5076625a41eb859b12d5196677e8342880b16a4202453384f60372286c5ab20f9134e2d585c683cf00dc35281e6888b0aa40f343ff87fe282c1558a6487ff0a8c1508a0e87cb00041a1437786ee0f8e05083df86960d9a1bbc3df1466288c1bb8a3887bf0f7c1f1842721850f8e8538a3f12ea271c1d68a2e87bf28e44ba89c7074a28d21bbc38b1469078e20681e3080e0cde7748419153d078e51181e284071c7436641e3880e3ba420b840d15c1028605084f7040613cc0f190cd066d02860f1833701420cd60278e488143078c19b83df097212dc783820306ee028419a4377a00e429c4e983951465028625c84b707be3c1c101833106ee101c050899b0a721c3c343811710ba289a1efc0a106d50dde0f1833701420ddc027836e86ef078c19b850901420d241b74337896e12e47e24335896e12e484341e387c60cd451b83370142266c016837706ea078c1ef842d040614e438a86cf1cc50f8e25b84b914a23c1c51343df86ee02844cd822f06ea078c1b981e1096e12e41ef8f070db60daa1efc65f0ca616541218a3f0b0e22e21bbc0a1027e266a19ac0a1133627d4126c13f06e9080e25b84b915d5078e1a689d306ea12cc25b84b50972101c1ff8a3703c63c1c3bc8a95081e128455c41e386ea101c1ff8a37069a274c25984b503c628bc20784a11471078e20381d78a0e31ba050c24d156609341018a8d14a2162c329865f0b3628c40eb84e5022e135450984f9014208a44e99079155e078c1ba803705560f7a0f1c33503a212dc25a84b913ea28dc1f2894512a6255c0f1837707c63f321f2c29f054a25e45008a2a84070934528858b0ca6197c2cd8a3103ae139425a84d5142608a41f2834d06ea274c4fa84a320f228dc55c8aaf08ae23044ab8203047a1d54515829b12f10f961268a3109aa284c528805f03ae139c0d9803707be0a8c154897914560af411e829105ee1dca1efc11707bd02860eb84e709f202841f280372126101c774840d146d0f9625b84b501e203d42028a36849b12dc25c8f07146a09342c58a26849b12e425b8f0707ca281c1b28a2f049a0dd420c84f700720d0c387868703ae136c08b852b04223caa1f2c4b9096e3c1c1b28a2f049a0dd420c84f700720d0c3878687146a045c82c8a26849b12e425b8f07146a0d94517810d06e60e7c51f41d783ae25e41f290d9088a2a5412683750ca61974283842d0bea3e7a222d0d9088a274c1ca83ad155e429c55e4445a1b212d425c8e9b155e0e24559424d83ae25e41f28ab483af4364518805f0cbe06cc0d8865d0502093451582cd041a083c11d8a1304de0a6c0a090c7155e28c411d8a1309f2084414081d7022e12cc25b84b5069a0dd44e989f5146e168422284a31572115c4aa89c9129d111604890c7155e0cd432c81ad060a078c36286c30a660962126d0d9146208f479f824d09aa284a126c24d006e0a8c08b8ab314a20f7e27c822920b23d940f3424d8cbe06cc1378ab306e6431c55e838d155d045e28685130a22045c269899b21b20f7c1a6903506ea274c4fc824d12f20a7c5468183024210b41b3424d8a1a144c28884d3133643641ef903513f20dd408b83e514561a5c152842d08562a342d58af115b211141d4824c87cb43641f243df8a261444269899b022e143451883df09aa27e21efc2a3055225e41ef8a2a89ab08ec3c444d38a2214342698211045e08d44fc84d51d4a294226ac01103d5134e08b85110a26143426a897909a628c4752801113560a8c0f889f893571434289851109a628c426a8979022e0d3481a837513a627e414f8a2c89a7144c28884d512f2134c5158117096e12e478389ab13f20a8c14f837506e62a3412684a315b21b6c1d48af0935712e425b8f0700da08e475d836a89a7045c14d829d09a5135609f85110a26132c1a6903506ea274c4fc80fd008a00b480f8f7909aa1c4c29c905515e125e625b84b914511a5e08b85110a260d3481a837513a627e414d82a514d21a5c54644d3a06a) (ReplayFast.packedGroup 6 0x22845e380ad10360c2c3288319062a062463788950bfe43bc8768fa2a1df1704777889908f6227a74ac483098a3a540bc50ed88a243ae7ed889ea19b161c2f750b584f639248114f5d90360f5444b4bc78ca2173c05649919eba2182411c823114220d413a88d8931b2644223898c843708cc10d8c8e92c3161c5e3493b92c2239c16c893a92c30b7416a8960a15b378c6ed85871bb122ce45983cb11853f6626e84db1d663f64075505180ae2622817c0930155406e3c182d0a033335c5c7839519b53d0e4638449117922e645c844d11853bde20e843a84ab00f477b82549d1f08fc3c44b2188a2231a035c06b04152c3e587821f1641324e03390cc970301240574b238186414242dc84f0796216a17ec1ab05fa09aa17cc2f905292c7622888e69637161c7044b119622162c2c48c78962331b42c38c6a822b42b408a8b10962b114448f4b1193ea406c48f49f58ca2196c2fa4115a15a04544e1c2e70dc91f5e7d0890c84af276c17441158a1242b408a82570dcb247c134c4510dd6246212ac65f007a020c12a8f1084af195c328865f05c61dc487588e51142170448290b50226301c10f8bf6822b42b428481150646095c10882e105ce090c476891f03e63f1c37e86d311da04ac18f84df09b6197c41a81bf04d2236410780b5002200640338063036a051c5c0819f1386034c4cb426991da0c7c472865704ba15ec134826704fe23f483d86e5096202dc36c819f028e0c2447a8283029e32d44fa8c9284af0c8c12b87d695eb004480c47d79142137426d87d70afa236413a8f4310691f5e74788a1123e20d40398b230a0e2c6c228891921920eb457a425791420c8c26d82e311da095c46c820903ea323c11a8b0e84af3a3c47688e50bd622843eb84df09e620d40398b231642087c58782571c7e09a45888b1d20f6144458a8529050a40bc3a950eb8b823bd4874c90521cf113448c50e59f4e0b747bc50e3906609ec44f50dfa1be1144224890aa1c3035c1e6882aa1bf246c86ec447121d435613c8e48a1a7226413d882ca19302b4748c1891fb52e060be80a69047432413b827b104523260228b808e3b224413b88c88da7137426d8e9083f31b4c0fc46d78dae1c7472050cd85860832864c81b04f2223a856c509198d424e2e18898a10f023c0be80ae998f331c2c49086998f331c67550878b0e337a7a7c4491c810bf617e80971e9d420e17e8258a0fb3f3c48f507b8cbe0a4c14882f9020206d2837c085070541ae2a788e8a0c3061c090505f88a2235a828c09104d5409618b8294a0473e8c41b501f8892243280dced31f9d4026289852a9ff7043c0bc4feb865e071c0564f258cbe060c2ce4b2d9ef2239c2bd8b2c9d233a447924fd9818215f27e7c45112313f367388e1c9f8b010404081ea9f77072c1974fb988a2227a7bccfa5106d2cb6185883711de23fc7bc812b09620c6418b8877165a23da7d4cbed01a62d6a41cc8dd04f220e27d3c8c904f220927bcc923111a20da792cf430af92e060c1906102392cb608780ce862308d45964115862204545c0458d827207f416741158ca214246668f250b9e21d42c689210b86241409088e5022a301a7b0c11310dd3c962848f249ebb09ec40b4f5590ee3d4e22888729e4b162466f4f0f9d5631ba751c3d311f9392622888329a37248c228891c98df229413d883897030c442848cea963302fc135458d86262392285c7430ec21632188c65106520c4472485870a162e042838ea318de346c1218b191dfa3ba25c3cb8719a20e6c5c14b87875a0e4c5c34efd873e0e9c5c14ee999a60eb45c44b198cae00f458c80911d5e02aa5c0c6510a0e2e04751450b8a1608fc1b74e498622195c284850719ae392468d824319c20e84040807f171e2c64731c0910155346e26f84dd09b6195c68d82bd0526006c0ad820f04ce0c1a724c509199e19446638b8191ca2e0447a4cc78b16338258cc3071f76057c05743118a120c442c388a1043e08d426e84db1632141c663839f071a0e9c6428b1b19a2398c5c14cc78ca223945c088f51c9232225c0c30d0b9e21d258cc4dd09b6320c58c8f3f0af6141c66283ad07262e047388cc69d4733141cf8cc886231424751858b06213a8e2848ce09d4300f40554e639e7e15ec7384311999e228410f823519220c442de8e629c93137c26e865704ae346c18382bd020a0a4a637c65118de3924490425789ba136c12b4e6389ba136c591805f1e7e420c1338d1b196a326c17688f50a4e23da188c4dd09b61944591805f2106346c1884e4991ca0c4c71e887498df173c6374dff80a61c3438a870f0da21a54343906a84af099c105801904ad346e32b8303060a099c04b825686230cb42e78c6f04f6072c40b8829062220e2637c8751f9e248214bc4df09b60af4841801b052d0f1675083c495e3195c7dc41ff818e07fa575c543070907de10f81f695b300cc846485d89ea2172561c4711bfd2ad61ed8f60955f0c3c7924a8d94521e324abc44f12ad22260e1888894cb00cc0f24445806e1112528c4f71e1d28fe27a905e947b0c848114a379eaa3ad251ac41d1ff528ce33f832e866f101c19b4539805a398a262c1bd1eb90cc633984c483ab0cc429c408b83aa022a214c10d085128c62128fea892f12d424b437786ee28f2517cd4904be349a516c1a10356)))) (q (q (ReplayFast.packedGroup 6 0x1bbe26e84db0afa097427986ef0f0a079436486e91f5209f23c0c4dd0f0129d612e826704fa27e40698b2e8897112c5fa488da0d21b12413c1e514ca00b457f47d793f2022c125906f17c51bbe016803316011b9e5328ea913f1138606384e10ca220d405685cf1d62071c18589211fa622348648fce8d6720d4476891f04fe06fc7e3812b0dce1bf436386b103ca00b401b814489c3031c08a84e10dde01ec35986ef00f600f426e84db0fae209c2be48c99ef220a686a905e904f194432f80ad0156071c00f808d01260cbc0da83c305c20d6409d47d78ca200f405680ab038e2c8c11e832e8ddf08440f084db0492090c17087d70dde083a3ebc65f0ca2004400c806300ce029c2e781c71cad1dee283836e8ddf09742bd82670ef61e143778d4a8f0b162c8708b5c8ef7137427985890b0e2d646a4802d03ca1b1436c808b1ce2386a377c4dd16b638bc01684bf0d8a1b640458fcc8d6700f40478eff0d651b4e72180d88d6f145484c412983463942063c0c70252072c7ec46ab9f72228a31fc10505f10a5e373902082ef0f4444f4167961a0a8c5a1412f9b7e0a8c63c41298dd6194406381cb065a0c2c08a812f044e089404e84dd09b6197c0b3891911ca0a5c18c831710ea23d40de847b029205dc35b86ad0c7e15f406086d3007a421c0da81290d53043c0a2463f8ca2072c196831910ea0c2c04e847b062e23d40a481770d6a1cfc0de84dd0d4a3eec26d857b163223f47849087079600441aa820d0cd60b8c48f429782ce04540978651018e3eec48c81cb065a089426f84dd09b6195c32f89210cce0a5c31f857d1382030418d86d3007a421c18481b5057e41ea31fc1671232031c08a812f044a2484333829710ea06f432881cb065a0c2c04e857b11fa23941e5810f1d290a5e32881cb065a138426e84db0ac638f405180a502fa23d4472863f0bfe15f44c281350ac21f5c47641678ca2031c0e5832d0616045409782270452027413b816706320c5c14b886911ae233433681bd07ae12040a48f14852f137432881cb065a0c5c35283191f76136c3468b191e120a5c84380450d52170c35546af88a221da355c8e3089a237a354c8c91615059e0978277022a08a406384db0ac6059c354886911ba235c332854f1f5a0f5c28546a98396136c369868d8ca2072c1968fbb007a02bc84380911e123c420b3c65103960cb41858e3d014605f40c481830c7e1c7446688dd02ce235a31fc1cb0ca23eec05f8f091fa111f6221890c88f711f42e18904825f04bc375889e832b199435b86b90ede1dfc76e86210c864332097c0c7013a0454450819510c219440e5832d061619b40de847b062e22540a4812f02ee1ad439f83d706a911ee430865103960cb418588a10ef62292157c03703c9065632881cb065a0c2c71e8eb10312060c44a88a5112243ac0b3c54f0cca17fc1eb847f040a3f8c63b81950eee0a8c3c2412f88fa424a063c115018e04bc1578227042608a411288230af6137c328865b106a23f425880b708f60ca4769832f061624640d181c707a621d4472810f155e059c49088ed062e0b3453a8c4688f704bc15782270426089423d887511ca20d4411857b11fa18fc48c868d06463f7a31fc0b7096218fa346c0b709623ad448c863f87a6043c0b388ed05c62c520b3c1bb063e04ac0a286a90d5e1ab437a868d0d3e1d040fd80d90c7e059c1aa447b844e089432885cf1c7a239447a830b106a19440df847b1232113448285c1162911ee23d891f1cee113c482447b85c6126c476890502560a0c08986ef028904be157847b025e3b4c355412f84f620944c88227042608943558eb5025e209c17190230892113c4178fdb105a107436546ab84f620cc85a844d0b8220b2097c30b0372043c09581450d521aac37a8751056e04bc0fd8283105e190c414831718de3b242368477091220c4416881b87e23f7223dc2af04f6089c109822909be194471e8eb1038e0cbc23d883310360b8c60948c985462d0240dc8251052195c32f8651104e0a441418d070ee22d0223dc44d105a17042289022855f0abc450444b8b162fb2157c47b1322208c2bd86510cb63d7444882af06523b4c44f85f508950abe4c8865b05a6206c157444b91460c2c46485c3089523263bd8c6e90370b4c4c8881b021e232444f8bc705d243b445185c90892226c09c8ef71fb52f1e2e08121013e2ddc2c38b7891930c2c40d8aaf119231ba225c44b11312abe0dd8483098a3a543a0873f01a61ab435a8fae855f195c3288eb5065a227c0d0866d021e0abc78788c98b7a2322157c313155e131444a8741060a1bc414082ae88f722444508eb118de194471e88950bfe206c0e3832f0b9e0c2c23d889f178e304e73b85c8978f22542ff830b09be0b8c2e090ef11260a4483088990506044c2a78c3888f711ec44c85c111931144451477b89061dea12ac34b0879031e3288feb022a208c5e388c91f4608a41098227018e239412a8c1310e943b631b8fda84ab0c8c26d817d1e12095459540c7844e084c11488c904f620940638991182709540878b0a818f209428383231192138426f84dd09b60c6418a817d03121a9487685c91e1209ac6098b2b018e030c151803d004a341c084842e9e13195c32f86510cb6324c78450ed905220941718827052209541418b409f47) (q (ReplayFast.packedGroup 6 0x1dfc06c8f79028e1af20cac359178d051e0a380d90ca23b4c7d38eb506160b4c0e78e770d1a131c0dc810f08da12642478839032a05d40a588d504f220c235ec0d91191192e2bb894e828f03642bf8823028e192c1fc844d0dcd1a364348279102d192e06c8147089e3de20a3c8d104f220b206cc147018e03642b887d50fb23b5c5a185710d1a24643ea87d91dae407c328865b07e6192a346c5710faa1f6476b85b90d1903662b88147120a1af406c83f90ae2051c227891e8d7b051c58c464b825210ea2c6cc73081631821fcc1cf1fa5051e375814687630cfc19d843685df04e416886cb03be0cfc2da84f0828f194406c865b129a051c86f41fd85c23e4c0fe8e52828f03643bf81470cb603642c686510ae2031c70a891b07620fcc21d81a3065e0cb41698f471659051e2f580c701b2385432d858d0af6385c22888fb11d61e040a38f471065051e2e9812b063e12c433486570ca2158c05b81bf0ef21c9439187290e4e1be43b787510d7a192c15c814705de0a044798e3d060a0c5c439830b123a052c2f789130b0e0fe4233846d0c41385e0638e150cb60d2c70b8bc7089e240a70bc34b018e385432d8bc7076138562ba857919da11446a4c7db0fba13c2676c7cf0fa613c22c6c2e10b191f163e187c509e12d0e2dc891e963315c48744b1592ae352206ccb430ca23bd406c468d8ae22c5206cc0d9168628dc063865b0d1a1f242dc8ed68f930cfc19d87d3086e111c3e44a3783ba076c58c468d8ca2072c1968fbb018e02fc17490df0cbe04e44ed86cb036a0cec1f982fd03b63b5a06cc0d91686072c05f85791d6628dc34680ec81b32d0c676857121d2031c2ba85791a96385470b87cf0fa6238c27881130ca2072c19680c7017e15c42ba85b70ab23acc06c8b109c2f113470ac6511f76352c17180c703da15ec48188f907a2111c48080c70f8a15e42ba87c309e2196c2d484371c7e2c026a5cd49089e113448d4d498762240a693c5a90b9533b644f8c6f889a22625a1c6eb16852e5631b85c8968731bc5a185b91729304e223890c972b15c46098b9498df15c42ba8579018e31bc3c7827b0faa1f6476b478f8f1e1e342784c6f8f4a1e9c76b4c138ae211445034bc787e610da5a1c571172a11345a14ba187e61b2a5cad0e31231281e811891e8463281c1188b169687434c482486b90d6227a43ec6570ac621f44e4889c968320b413a88988d2710f43498436965f043c3574b2b88d606a421f4b218226219258fc6bb02e92c36114821316552c065808cdf0426349a585cf3f1e352c06114821f191129d611a821d044e323a415c82b079620ca443c10f110d270e37a89c294570b7448e866311f623cc47584b10bfe0a0c095909693871c0415b825f05e51dfe328865b129905e608781bf0626198c04f848b02f21ae43bf86210a9a165a4a6c2e70be9237e0df810f013e221a45fc13905a1031e06385010b2d221e1898e9490fb229444a8893113e226c2ff86671f4121ae419827511ad209e451883704ea236a3ebc8270fae21f2413c10f022225323ebc113110d1e163c28f6110d51e16087811111bd1e0648d82d911d51d263a483548ef72c84461473b889e114448146ef888e22fa374c06107851b9e419827911ad1b0e31c8fda8d6f1b5c35b46b3838a2612063c501018d1a4e099840288f711ec11a8229163d138609582b888f7337c1138b588897144481540d9808a3c92063c4e301b2031c040877a876f11fc48443b1889a11444834357826a0b341a9c105036909f628a835682c7058c0ad8402822b00b429c80550d250366063811509c209f441a835301b2270c769835d87b22462133c3cf11f90366036865104ce15ec46c80b513863b4c194832f1232071c43a809f061606fc06c869d0d3e1ad43a184c5124211ec7fd88e484cf137426d857d06ba137426d857d04ba23f40df821109e60ec411e826703fa23b41db8bc10dce34ea1dbc2d511c90ec603684f30ac61cec1d88a650d8a1b1c36c868713f228ac29585131c9e33b21d8c0b701b22e5434d85130e4214ac1db87530da21ada1aec25d04222fb47178f670d921ba413f4353822a031c270827d03c2136c121824906a615ec17082e7041e247c00c806306ba019c7e784dd0cbe073c7ed83c30d8606d21a9c4f3022a031c270827d03c2092412181f309ba136c2be825d03fa0b4c10882e70d6509f613e83530af642b4328865b076217d47bc43b18bd643921a9c57b0dde0ec410884f3047a112c2c485871a4e2fac53286c50d0a0d4c1cd8e130772386a225c3b109e6112c01981e50d8a1a143c0858b1a660d4c1d08e1706ca38423c0c3b11a520d4c70a836507723a12377c1e109b6092412182e1041e0d74283836a84fb084426e84f309b615f412e86ef04fa16242c3873b04ce2fac53286c50db227e46a4473b89e62fac53286c50db21b444fc8d271a921adc7278e131c360d9439d427d8dde137426d857d04ba08440f084f30f020904133844b0066079436286c90d8e1b64374868704fa035471790ad1a96021c12584d120b51e0612e821109e608f4225803303ca1b24374827d01aa13cc0f286c50da209747178d2920a238541b28781018609ac7278e848ddf137426d857d04ba08440f084f30486099c3778587104e1b1436486d90dd229d45d085370fad) (ReplayFast.packedGroup 6 0x1e9c5894887910e3a0463e4887845e085c67e487d967608b4589486b802a41d23d3c22f04322c92058c3b9016116d62da87a690730e341cf8d7290632f241c78dd28c3b2c7c30e474f8a02134a383c47f06a90c7618e85d305ae0a0c3a786ff0e0e1d8e15c819905e91c0e0e18702820f3b440838763075e0eac7014703813e120478a41d380ae074a37bc4891e61033e087812b05b20a0c0a480cf09c2191c38186f6904f153c7f1449189223cda0bac31302e9206e0d1832c8fbb092416182428fb30f3c4b747d384f224b23e4cc3b1b3a0a8c65b47c58ea2185a369c6d306a91ee61ac89da8f4f0424201427d80ae09f20cac65b032a192a3c7c78f126a111c498478f88a2112449747818f062a4421742bf857e0c223bfc017004202a239dc32f03460b3a1a9c6570cb62caa17cc65f0cb60b440da835305f11c9e280855686a7197c08083528e3b31d467382a31b751bf64c684510892261a379c51706c51b9e6f985871be11af61ca8c608d77153c56146b98d72162c2c38b5a8d732d642c48b5c8d6316ac149469781820f0a346c02d1cdd15161fa843a84b7151412d457d87623f22177c1a305dd12f62a1838288ef16ac76143f3811e02340da436b82f602ba145c1a11f1509560d1828a82eb17f423b814b02e905e624c8fda82e704444564171890205ca06cc1dd03b6077c76240b9932221d204ec1790efe02742b680b902e219440bc8ef50b2e15ac06380d919d905c604e856b02f2031c2cb81710b7e157a0b8c09d02f2165c2b6856b018e11343e280d98b6e157a05cc0d901721bac43540b9813a095406c8179089a16e40b8409d82f20fcc7ea836b02f202743ec87d5018e02e42bb8573028f16e427840b9813a19441b583f31dea24640e088fd088e243405c83cb0cae05e432883f31f760b8c32f8771013a228406381ed160102e61f9809d0ca23bd448c83cb01b2027446c80b902f219441f98ef51232158c32d85bf028e24841a5866708fe27321f9c17901b21dfc411436b86d60274482809d0ca23bd4873436b813a24140bc80d910460fe487342578c66157a12ac0c70ad615b43c780d904ae09520bcc6eb02f105d60ba86bb1db909562b6856b01b2031c3c782551e010c160d1843a856f3e3c1b74179856e19440bc8fbb013a247c48d836b089a241c06387dd0fb63c040e5865b05d20c1486f436b856e027448f80c70fba1f6c7808d4b1742437a15bc179013a031c2288919056e1f4c3e78f010ca23eec0e58d4b0cb60ba4224890b060b0fcc040843b05df06bc07642b78ca205e43738451013a246406380d90ada15ac0e5865b16160bbc86f428b835e03aa0a2c6570cb60a2c0a282d082f3027406c80c70ca2352c0bc8827123e1f6c3ee883712363c04182832f038e0dac47388ef05aa0ada1b5cba121b90c1604e891f0ade23fc48d80d911b6195c328856305a60b8447788e702560adc75885cf1c7a248c18588f70cce17fc1418fa11386243c39e89c9097a245a15bc8ef0256239c48d809d123e15bc47f83d309562cbc43b80cf11ee0adc1858317155e248a15bc651065a06840d182b6819f0c3406742b78cae196c18281930876437a0bccd4b01b21144419886b02f2194419781a3013a246406387cf0fa63c0432d844904c6242a0bcc0d911ae0c8404e89190ade19442b182e111c605e47588e3d145505e617088eb0256238c169809d123215bc47d84b1018e1f3c3e98f0110e6043c15b830b019e23cc18b817912390ade328865b065a068c86f826387e610ea12bc7b904ea1e9a12aca290f6d05c65a088d0828f10dc210836a81cf05241868eb8813b051c3288ef501b2039c32881471f760b8c7ea81cb065a0c2c38e82d30e4e070404e8eb11c7a1e04226868d07ae153c23f8ac3040a21f42ff82771199027606c80e7028e3f543938171018e196c418844d013a111c3e4868d0aee15cc41c819509e105c63db82770f4905160d48308813b036407381471faa11343468257013a16fc3c0409d87a203640738651028e3eec7ea871d021e070433682e302e204ac0e5832d06160b4c2b1865b0906111c41c84c5110e1d0439f809d0d5a1ad40a2869700da066c07289cd035e095212bc89704ee233a073c2630ca2051c06c81cb01ce139c2bf84eb0afa196c728891b089a095c4834263828e072c3288e5101b2039c273857f09d615f432d873b04af065486f40e781ce194477a814681cf031c0738eb10b8d039e6a58651028e072c196830b1f760b4c12b80d90cb6039c46d891b10ee1af447783210956070409588e7021e1ac418b88f702920a0c4aa86f30dda067c37a8263056d1ac643b88e7021e246c0e0830b0636248c86f80810d6212941eb80d11d2a06bc78c46b192463f041eb8ac31036245a0b8c8cb04ee224a073c651028e072c196830b1f760b4c12b80d908a2235c43988eb11c606e4095810f11920c5c479814905060ae437e86b90d6228f40b8814511f6027403680e69193031c2e348a38a76156244dc1db03be0b2a434c5451381095e06c8651028e1b9c35e8fbb018e072c196865b0b8e112418b88390272095c28b806b05a21e0c365483991a609dc44d483190c209dc4344781914a09dc46e4727913e09dc46b47238a76156a373c2e11f751af646d827711451a3646882771131051e2bf80d91046))) (q (ReplayFast.packedGroup 6 0x1bac08884a909560ee41ac83c711fe0fc4230880715960efa1dcc5a908ce06a476885a487631bac08884ad095e12ac4c1880b101225dc1d883b9131616ec30385c30c963e6c1be84f108d20d6c1e34469895612bc375880b101204444bb83b91316170c2dd84ad13060ec4303864b1f3606ac1dd846708b710841b343b98dd612bc255878b130e184c1d8811112ee12b44c183db10a603041dc8edd08421bda1dcc6eb022212ac257897707621e2c22d8987081e184c404880b095a260c254837d07721c9c34985070b4a13c222dc4ab095e261c1ed88530182153c30984ad13061a5c1e3837d0cae1c9c3498aed0842122c0ac888a881f12ac257857707b6214c1ad8ed4877f182c278837d08d10ec63c586eb095e12ac0888977095a260c249898b084e11b4404880b0c8e19044c3854f07b6185c429877d01821dbc37b837d19da22ec1d889790b7217045a1864b201a116a1d8c6490c82149c2f782d31f75065e20e8f48830f11647a44111889e0442089ca03074e0e7c4df900f13dd04461d886eb12f212b425584af1306044444589510226061c4c58497207e0efa0c3c4af0dd612ac1d889790222222c0c3830b038e3dac7558eff130d061e30984af0dd612ac1d8897912a2044c088888b095a260c203840f0b9a169c2d4819702b215bc45189870a9e280c0c38a92881f12bc25585070a02395c4c384891552280c549903f030e2b9c2078aec891316242c28a5c832f12a42d24111895e12ac4a884af095604440b284070c8e06740cb864102420efc4c5831309110efe25784ab1012202c25689830952181c61d8be50cc2257c2f882d513d10ec61d881a5035e0efc7af8e51095a12ac4c785db1cb53d7e1d881af080e17ac1ac8f8b1ebe396a7aec3671fda0db21dfc3b1077e10fc7ae8e43078211642f185db095216947bc4f8b8a0e0d9a7bcc4071ec2138c2e54f61867a2b2c78c4f5d877e0ec421f8a3d1c8719542198f14887f06bc254866106b210fc22f83c0877f0ec40d7865b077e10f2565ceb90a0e1a4a54bc4e309de1712349c693152d207e40f83db1185116e25486930cc2116c54bce4315411bde38f8a971e6e15bc4518aca891312247cb86f68d270e741d18aa886c315dc1b083c687630ec479886930b523d261ac8a3c8d27196c20383590d253ae619e85011d710ec61d88f3186b20f1a460caa908161054573845915d90ec61d885071e6e0ee41b343b1918216a432d83b10ae615dc79884f09e6f14042838a9715972b2c1c48aa89183196c51e843b07722302798c407002e0d247be4a97871a0e7c54b4b418ca2193c5a04f2589ce13a41b08f189e3705740124a77802629da78cc64b07820f1c1be81af0a9213c2460c1a9035e23042354f1583560eec2354a3d887210dc0d7865b078d0c1651e85db06093c3e1e083c30cb63c260d7843e9dff0f6c4294ef787820f0c32b8f949dbb118c23286571f310d4e1a983c08c17182c30684f09dab03041e34ed18cb60ee421f411f802e008c08f4ec98ce21662762c1a908753ae629f84f09d2b157c3388e85813a166a740c4af0956242a737c4e50ab5395e25884af095625a44bc8e538ade3f92553c685154d390e1cf8aec9c6b01841b34e1781c6261270ac0930049380e04880249be70234049871e9ba712c425790149b7712b425780f507d1367607f80249acb19f42604d0b80aa0d4267ec045030a3ca2143c5a1050d33c633a832899db072c7a44c3b8b6e16f43254be58bba19825e3c099211d2efe00b802101552ef671a820e8a93178c21e42ff85fe15222d7c5af05210a5e2d885ad0cc109fe14b827e8b4b169c2d28660928314242e6493f9cfe183c2a58306927b046408d8f0487c312dc25a84b9127e25041f0893c974315a40fa8264968717642eb84f096830d6472d81af078d2cbe33e859a965b19ec7dd4b2b8c0e180c32a85bf0b7a1a4c1af8e92964b10841a4498d8bb610f2110c679098108564c68215045a088463e4b1f8a36198258cc23f1d752c3e7f380251e0a017c1384b0d84260894685427383b609ca202c405085d26366b2898d193d2b0e29e8558956b04e44ed86cb00d6406a557cd6f1ad529d61f1818a947b19e47284a2b8cee166a514c16b02de30724f2c02b13c9273613c8ab489f713fc27d441f830a107a131c5df04c5138616c84e0938713f453249918cf23bd2035c51f00d525be01e896e842b33f410a8ca8931b0864678496f9e5a02ba4a7c3a7071a2efa487ce85121e0e7c1d3838d17a525364a6894f073e0e9c5de494f97820eb46e2494d9bb6372c1d08bc8920f15ec19e890709792036406845108922022498c39d071635ca497c21919fd24064818447120124b62788ced088e1f1a487c90f071e0e84701490f97b60e245f2490780423b5a46acb0111a9231646284491175082e02f820a91ff195c32d843f0352119a47bc39117bd1cbe5d9821917211416282872e91bb0e941d58d74916705dc45948d5994a364410c8cf88a33146410448cb8cda3b542c747a791961e9a377c4510ddd233e22388bc919b110c45d450b8cda142c1aa48979f962cf41178caa82ef05dc44b47238a061c8a465ca75161a2c3a464c44712d513ee27d84f719d522b627c84fd09fe3842105c5190415224e2898887843240aa20fc045083e3c4a3d3c8871676) (q (ReplayFast.packedGroup 6 0xa8465946e191a2125405746df8dbe321410f8cd48dbf08a41098d168d832c041d083890d76411c34c822904262e5a35dc6bb0452084c68f46bb99b2087c643469996020e845bd8695843e2e32349c1a504e11a4606080bb07050fee19d835f026610ec1fd84f08d1f1a0c640821f19811a2e74a85968d0708a4586464993a602ba323c64f0cb6166a320c4ff207118b631987268c37264404146198ade1bca30bc5db0be9182605f82708b8b176c21d45a78bce22fa2d1c4590b6916361ac8ed48b03144c84d40f381e63c1a282c505075a0e9c6d64557883a13622a4cbc70ece0e02282c3a70a0a1b6c6184539802a0efa287c5070b99141609f83a7167e0e9c1d78043087e36d226cc5a9099b116420144a982561a3c270418789ba061a24bc4271729124e12f89f8891711645184489896e3dba243c6651ce5039e24380e688d714042ad44698a9e232a21fc427077f141c1a44379838a063a199c03f1b390bd61eb86ba85e7182475b42d787b21c0a15cc95301d10ab63328826801f0c3c00740dd84f607d405a856704ca1b8406e428785c617742fa4273874a0e8c5ed41f981ee0a1a0e8c1d107420eb471741d19c220e9c703419d89da138c2af4199873e02220aecfc1123d054627684e30aad04560ee827281e71b2c71f408986821da41d0839d17e501d62c68419081a383202bca2916c605b45d4405380a626dc02b8a1f0ca6069c03a823f065d01d6044807515de2b5402b8a1f1d3a137483c838d1589022656a818b14b6162c32f86530b36015c50f8053136e01040d98505047628e413880891f66291c12f88d88113069c32981b30cbe2b540c58a5b0b16166c4ee80eb01aa20d203acaef15aa0e9c4ee405380ae287c81a802b00a601b4079818b022e2b5432f81b30ca6069c25a84b914b6166c076858b046a035c427879b0f3e01d442c86910d2a1a0c3ac837910ba04545624057831613e40ae805715aa162c52d408787ae23ea02bc0571546045c29587530eb21a1436781e50a72000401b89b713fe0d948678ab9207a2b8202bc057096a12e474d8ad507122b1202bc15d010e26dc4ee815115460d9455c8057158a429c57789c30d8e1a1c0c58a3f15a9015e02b84f90315015e4ee8089010e26dc0a88aa3006607440f286cd06ca2ae4199834d01e61a2c02b8a7482a327741ca8ac5075a04568538aee810f277452d822701a6021c55c81150315021e1138053006612dc25c8f071472054456290c7148e097c0434151871e2b52029c4b70972014c02a8aba81e703d4079815082bb062c1148a5a82a329c48598ae0829b140c8064087810e05320a7c15d021505360a684cd099607e4125414d83ca016436284d10db2092a02cc88d03c9003e16b82830ba617fc33183bf0dda1db43bb8955055a17bc30d8619006e074420b84f508da10fc382815105ea0bcc0cd8199033a05340a7853705720c7437d86ff0b02143c230822f043211442248469001e1c6c38c868900b21362234cfdb0fa1003e00787330d8201661f485a2801f1b7c007824b00b215a41a74461806e1a6221fc2830df21382207c67f0b290efe37a87010ec50ef618b8ee48773176c21b41478b82051a1d8c5790cc10df6780859a86c316a421085c482231bac25884ab022223ea0b0c1611e350d4e01e8e14867f176c19ec67b0be9061e27585cc82273c04515411182222d0408984af067a12ac404880b067e061c088865106a60d844c383db10a603047a043618cee19c42e24353895e12ac19e81131012202c19f818702220d4c7ce837d09e2103c4c3867102220cf425784ab06a6044c0c3880910160cfc7ce837d09e2103c4c386770b8d0d4e08984af067a12ac404880b067e061c08886510c9a109c20e835306fa13c41ad836682270cf419f84af0956141c280869306c210ac24a89510226043c4454361867a12bc25581110a02141c19f86930c5a262c79b89771182153c4c3867712ad0c9e0e58326867f044425684af09560cf45a08982867b1a040884197839a130a0c3c6eb0956065c25681110c9e19442d484af030e260a0cbc5a90222193432784af0956065c7ee846702b206840d4833d067e10ec4bb888b090e2b7c206840b13fa1b6c550433f822219342d4819708ce0684261433d898616ec2d5864f095e12ac131898b111625444b2848b062629bc547828312be0c9416641978222065c2478b411d01065e088862d0c9a065c19f833d0cee17221a9c3c11e2a1c7a19ec4af0956261c4c589770b52137c27590890aae153c19e846a867f044431686790b910cf64608ae70db610345014197822216a4328864f030f0d6478483c682230ec408885a9030e0d647874111876204442838f7c830f065c1b08187076104461d88197067a1bac08884a909560ee440383f11e910cf619f833d06760d4a1dcc64b1e4a3c6430584f106fa1c7c7218660832f0d841d886eb022212b4255819712f90d861d8835907620d842d48a3c86c312b437584ab06c2204440783b1022225f47c5864b078e06bc1dc8a3d0a92108475c869287731bac25584ad06c2203c40883b11e6e0ee478783c10b52192a1dcc35907610d861d8836106b23bda1b0c3b10dd6044425484ab06c206ac1de83bb0b4a10fc32a85e308ce0fc44038f6086c30ec41b086571e610d861d88361067a) (ReplayFast.packedGroup 6 0x243a1f6cd6f0dcd092e37788c483ef000c004c0150105001e03080828007000c004839f07da00242c581f7000613dc17680610676092c64885130a561d4c3ab86d10e260e845c780851936097c0038389073a0d0c66d8ce908160d4c0498ce509da1dd2125c3ed0012000c27b82ed0076092c1a18389073a101c20584bf0a26422c82c44bf9a4234c426c8d2c84971c5436784be801307dc1f6800309ee0bb40048ce1007640dc27b8089068600f42038419082a31b472a8e2c801313dc17683650b0e092c64485130a561d4c36c86d10012325c0428ee88497161c27b803b03ca0e4c1d486cd0d8e1c4c34383430a56101c20585131a46347426c8d2483ef07dc001839f0495134604189911171124e28d85db06c5092e1f68493049617b47478d088497124c1f681f70b0e0cec03081d90082009400184f705da144c295875304961b6436880090bda10642688c17214634ea268c365010a1842249c3ed03ee161c176800309ee14c412583650816402c48783ad0ed2155c5f3424b8eae1c4c3a986d103ee0cec03081d9008200941f6800309ee0bb41d683430726092c73d8bdf000e026412f8b9e84970cec03081d9008200941a980911a3a351412f800683ef0fb400184f705da07dc694851309261344125852c89a317b474790ac89270fb40fb8d290a26000c27b82ed0a56092e3ab87132016022627b8bed006a0e541a18e1d0112101c20584d91c5107de19d806103b2000c0fb83a117320d4c1c48d2083ef0fb42c5833b00c2076402080250006165c1768365074207dc1a980910b1613dc289852b0eae1c4c3a986d107120e746a38e2304be001c1a1840b0832387c20f8c6683ef13dc289852b0eae1c4c3a986d1121e022404c8095174609ac12f88a9000e08fc1a18bc9080e102c0fb8bef0b462eea001c3ed06ca018419d80031a32382428984931a8607740428bdb099a092c66b44cda0b23d947b3449387da0d940018d190a263824176825f0926335c45690590ea61d6436886cf000e0792249c3650006346412f83ed1c12162c2cb82ed06760764020849317b6035437d88a9010220f2249c33b00c20764020802506ca165c59188a9047e372c0a0900518c1092e0208611004902160ee8061067600f4701400380060d9412581dd010a334c249838d19a1092e17683ed0b0e000c26684f50a2614ac3a986d90da200241b280851929002612f853713120024125449386ca334c030833b06a63bf2042c3ed05da161c27a8003099a144c29587530db20d94030833b03b20104012808509260d4c048853509a20e342a886e089a337f44f38d3e8927161c27a85130a561d4c36c84d117aa124c3088d3e89a3021426886118132243a268c58709ea144c29587530db213441d38b9d0aa3097c12544d18a6e0e9c5ce44cd86ca018419d8d11190a07641c68d0f06a61332001c3ed0b0e13d4176836500c20cec308800303ca1b1436486c70e561d6c34385310a5617ac26885130aa234441c683a30c26343c68a83530126155c27681df152e0e146898d03080e11548384003867601841b282ed07da184401e858709ea165c37f8d110a261f5429580250ea6024436c8d3f04be000a37fc33b00c20d9417683ed0c22161c2cb86ff0faa0d4c1c68d0e8dff161c2cb83650a2641643a986d1000e0e3412f87d50dc300f4030833b06a600940488d3c8c2313d43708f6703ca2e4c5ea80270a2641643a986d1000e0e3412f8bd30c222e72370c58709ea1b1c343852b0a263444266c3a717250fb61b281d106ca0fb445682ed00c20cec01e86e1004a133482781dd0b2e381c70887010b1228dc3b3879d079e2002266c1dd0b2e1334136826b146e19440d28e510dfe381c70885890e071e741ec88128dff13bc27189070dfd133627781dd0e021bfc266839f145e1eda266c4070816105471884cd1c651c060ee85971c0e345c7088d410b12097c3f046e181261bfc3708e068dff1bfc22e83891c491bfe71783931c351b8622e8e1087db0cec1f681d900821bec3708fc50b2e208c11f90ad0282401458846fb9e0a027413846e19f8a0cec03081d9008200942cb8365106a02740e880911646024c04688d90e3e099c51741d183a22fd434cc1d10d322faa22ec39f08b91b0642382d505ba212442f85dd06791a660e8839f17b10fb61b28cd519be0e7c67542ed86ca0bb41f68b010dbe0e7c2cf461183ba0264012459f8b3e087c1148c908b3f33ac1098d3287db08443c443bb87da0ba42d383ba88bb0e3470043ed8b8a0eee1b181cb13090bb61b282ed07761b7c205841507da087c1098ce3146a339a1f6c3ed045234ac51a8d2e87db322c51a8c8c8777084485842ed842242c4176435b88564182176c3650dbe2c04108806106760e841ce83890d821aec29f82ed09fe00ec1148213068634bc5cb870d202600f40498e7f0e5634ac22a845d20e2341c0ef80250202385c04142ed96020d9436f83890d7614fc36083bb1c760d6c25c839d0422018419d8699007a024c73f8fb308aa1b846478c8d09ee404c64583ed004a39940ef8c7f18f6184464182ed0f7d0fb607880230dee2fdc01c83430e1a1cac1f6859f1d711bde01e8e4d01c6020a370cb0106ca1b7c1c486bb0a7e1a6473f86c1077638ec7d98093007a0e7410f8c9919ce097c37046ed980e))))) (q (q (q (ReplayFast.packedGroup 6 0x31742068e0a8c53102462d461b85ce09022d8c67b0b9d037603980dc8427089c1098b268b231774165430182ae0c022a4c2a513950fbe25784ad07dd15162e3849b0b9914ee33d83288a2b13fc0f2433b9cc20d0a0e9c51503a5085607c821486730ce419d836688d30c542344533837e01cc29940b78cd202dc1ea856504f6149c2c844fb838e3f4a26cc1c71665134614184a8897f027c06f44738ade0f021e4c0cb079111a671c85ce88c343143c18105024d117e171832887fb16c41fe43c587ae11a21ddce3f1ea10ec65c3901886bb181c2df8402852f198422f829685db18c43148660852f0a5c201428785d23eea10dc8f3001e23aa098c1bd08e61d2207cc68304361a3a035c06b04261a52035cb9704522dea001c131000619dc742400380d603e4001882304c718d4757406b826203e4337806b0006018419d8f51092616dc28086230c6a3abc1968083034a069c00b83b101a107a619d835f20a617120e2c53b0a7a19820a7cf3b0d5504c603582ed01f71bac35540f38d260cb2063c4ff209d01ae03580610006147c7528e3f0cea18d43118cf1058a0274330406b80c2000c28f8ea501f203ec03585710b3619dc035851f03b6031c72583c501e610d41318e8281f701ac07c85710b3619dc33e8d4a81f3157400140d19dae13c42a0826e818f14fc2808eb90b76157a044c155038a06d407580a3026900262df855c800f14ec2a08f2e80070d94030833b09b204c4004807d000e000c012851f1d4a027479789d30132031a003c01f01a200240408131000e03e428f8e9f192602240a780f30a92392a044c0f90a3e018475280890262002405f85970206073448c8447089a24341fa890481f302240988009017e020403e80070b2e01841768f5104e2196c37981330bae10ec17483f509a103460988009017e0204003806101a203fc07e80f901f607a41388517077507a604080f31c2e3aca068c131001202fc040807d000e1364030833b0006047428f8c9302aa071475281b4818f12fc1e24089801201f41b2898101aa331c29a803b0112031c80b81e9080e105420584fa818f02240988009017e020403e84d900c20cec06884070242048c0aa81c501fe03e44c280f3018d0346044806106ca260406a8007026200240408cc70a6a02fc82782ed04523a7c0c582871c6e0a7c1f680d103a10a1e4c08cc706ca14d406a904f04520024040800705da3a7c0448db71c5e0a7c1f6835b075238aa068c1830dee39b2044c3650a6a260466380090102001c1438b1105da08a420c8e9f20e60a8c71b8db6801304c4003898106ca0224068858b0012084403f823d08c20a1c00181d1003e0d72230c23d1ea20fee1eb83db079a2132133c26710690d760548333830a271a0fbc8351d462462068c0890b2e20d4375835c811304c412e800709b20d944c080d50012084403f823d00060224068833307f6381c0fb8c6a87f70fec6888c590a2611821fdc03b209e079436386870a5610642898c108667300c6448cd319be106401c8513213a0d0a068c01f06ca018419d833301aa03446698ce11dd2418c0c283a919b9034606887530eb21b4436781e5000200ec68889891c0d03460688d112012381a068d04f081615148048d22811303546638535050e413c01d8407082a102c0f28f4d01110026030800900c20fec04180130006001c28f8f23058a324c1b286eb05c6437c1ac890f1a9603441c0461189ba41022a8c2ff064a19821fdc0611e2d0a1e06a8cc70a6a2c440fbc419209d031e09884d900c2000c7a882710cb61bcc2ba80c707f504c64c08131198e0d9429a803b000e1544001801f002a0bb426c80d500c20cec82781e5080e102c20c84150d9a2c4438983330112162c2a24131800e1544176859703ee04c437588c28263165c003855105da07dc46780070aa20bb42cb81f7026201840018133002a1844463828709a118462f582e883ef001c17381f68263001c17080070aa2000c176859700c204c22ebc5a702121b2a098c131002a175c08486cb117a3d0c223861b1185175e16885a70bba3d0a2a8c23d00d5152e1cf8cbc8a8b38c41cf8e2689f71b343898089073e162c1c48e311c663bc471244f38552106432044d983b6008c001445982661712222c5f50cde1732143c5db0a89035645684fb19ae13d466a40858b6e16f4278400793020d94030833b0dd60214003821100fe4284120851f1d4a13642f58fd30cf606940e38329050e17d480e865b0bb6175c1e2826f0132152c77c8025028e13cc2de84590242165c05484a7129a07440cc858b0a621b043ac80d50d9e2dac2228b8288b3071c090809903460684385831b05ee042c1fe84590ed114de4ac83d9108d022629a80890b0e1a64715841f1c4d02267148e2f1c5a03fc7898185011114d629a858b163513664c0800704220214375836503ee331c85688ad09b217b429a803b1a96101c82645359c0e162470844d9a15a239c41b827905aa236c0fe88ee83ef1bac2cb891f0b2e3f3a003c08500c207dc71f800706af19ec14340078b2e1bac042800720fa00fc29a90ac810b1bac19d807d0102072c7dd864f0ca2194c33d84d903b601ac71f80bf1d663cbc4e9835701091366040859705da000c26c90ad049604cc21d80ff0a6b050458844d981021dea25fc3591c9e) (q (ReplayFast.packedGroup 6 0x1b0e04f8bae8b3319f406c809d0d861662182c67d09de007427184e90b8e1734260841d084e0c141b18366890f036418c84868f0f11443ed477d92021134221890a846f0fdc08c842e80d301a411b475782aa063239bc0c90049058e31b85a902c63b922efc43713b6177c14945298a2214a43a987570d0a1cdc1a783cb08a50de673884dd1e423a6c30680930092289c0558e99092a0de421181588daf140c29f855f1eae156a1b5c08f06d50f1623f83c483a71b5c0e945319ff21a143a9844f1fed14be29884cb0a5d0ce628b8b1e82270ce408940d186720342044c3390111021619c8084828f0ce40a3435386720d4a305c3390c15164e19c859282c30ce40b0437d86720df23bdc339161d1dde19c893c8ec70ce474b4155867205523adc33916551d2619c8b42832b0ce40ca464b8672192a05ec33901791cce19c8ed68e170ce47c6470586723c02380c3391d4d1bfe19c8e92826b0ce409a456186721582012c339004913c619c84f088b742fc47341f583b2076c10a81d903b61e9c06c83230c5e08440ef801d002e020c0fa82e90b4e3bd440641f58422005c00e81d903b61e9c04180d9064618dc05981df004616fc4c881230e0207d437f845b194e105c3f888070b4e111c402445b83be08646ab845b1b2d1c060ef81d903b633bc63e8cfb1816116e15184170fc90c8e06c84ef0046138c0ed80170b8e17342f8832308b61c04605811d085610b40c18cfb19ea0eac5c8470183b2076c63e81df19de138c27785c704221e9c00b801d010626442e682a30fde1fac22387e70e020d643f183cb11a91c060ed84371f7e10743f4847119f5116e19c821103b2076c3d38017003a020c4c884ef09c613b42748003125a116c21b4323816607d406c83231d0e1ef237fcbf9043230a237dc5db213d0676109819d0b2d1bde25b85a484eb09d45d045158076145222fc67b08bd1bce54680b285ff024417f4111822227da334c11114a918f60888a9a8c4304444d7459182222b5a2b2c11115a513460888a6a89530444540449d8222285a181c11113ad0c060888ada8593044455f428382222b3a135c111156106f60de8748819f0c34067426187b2237a109c31901b106de6d88505176d0546060871e81b3054475880d882a33ad40ef81dd01b23c0c0db87bf0426054413087bd1d5e0b2413587a484c30a0c3dd421383be077406c8f03042506de05981b704c2077c0ee80d91e061efc3d087cf029206f425583011d5e1e32180c1df03ba036478187bf01660c840ec81db019a2a34164861b060506de0ef81dd01b23c0c05983210042005c33a8eaf065a0ca43c680a7036e1efc3d087cf016a05242558301151a0b2417383038f7a1eec26887da86031e840ee809f1735054605981df03b6077469b8d4f04be340206cc0b303be008c0ed81dd002e036418187a50fbe07d40a883010f421eec189810f023a30320a8c0b3060603643d281f503be076c3df81510f760a0c68043038f7a077c0ed85a70f8e0bc422487da85e3077c0ed82f081b303640e581df03ba0b247ea832d0c9a0c0c195c7bd0fbe1eec3ed800f0f7d036606c84ef09c614ec2e340d981b20b9c165c4e309de171a164c1df03b60b8416582c90c9e068c195431d85ce14ea06cc01d002e1e9404180d885e30b8c2c8426b803a07640ed8017194233cc04182171669084e3dd87bf061a1e820a8c7bb0fbe0c3c3df40d983b2076c3d340cb98120a7465a40b38f6e02cc06c8a37093a032c1e986210f39036610987b703be076c0ee8fe704d6196c32b81ab01b20c2417887ad0f5605443d442f18f6e02cc7f3865b01b207740ed826b034a0bc47e984510fed0bc63db80b303be3f9c32b81dd03b609ac0d58309034a3f4c58e81df08a21ff40a8c283013a3552065c0cb03b607743c38800816705443db80cb0ffe084c3d786211026159425881df03b6077451b8fe704d61e6424e865b0ca2195c05981ab034a036418487f30ff20c7c1968fd3061620543f581bf0cd20c741418d3905e212a2310c1db03ba1e1a109c7b703b607743c387b7019628dc31e8213093a1e741e988008427077c3db8fe70cae07740ed826b03560c2432d80d9146e08440ec80171e223a34310827b0f2a1e4c3c88283042632c2310c1df0f3a1fec3fa86210fd918f63db8a37042205440ec81db03ba005c409879904f612747888e8c8c430a0c0398b3e893b05443db80cb0c4212743cc462182a21edc06583dd07aa1ffa2a2ccb1197a0a74601449d87a21e5a24cc09f0f45121e27784e30a89045627784e30b99032e065857b022905460ee81db0f6e09ac7f381a5016619442b187871ea228dc27784e3120e0544263849d09321f543d0878d013a1f7c04f81bb07b6121a24ec01709c60d243db8a3703b63d440ee87871fce13bc48381510efe243c248c4e309da156a0a8c65109c6005c73b83491dde195c248849d02a22efc3e087cb013a0dc434c41cd839a0cc230fc6210c7a187a377c3390cee164a373c4271e151b8628984f9043214b236cc4ff09ee32a2369c5d90a411b4636889311b0e0e246bb46d19b06363c1c88d7480af015c6b646c9979637bc0b58c4e8d8306f424083d9013e1b4a34ccbad1ae60eb46c54695862e33c2349c6751f750c0618a83008d1f0b6c16f88e68d071f1439f463195e6) (ReplayFast.packedGroup 6 0xac81a8429049a0dca015c1b1096612dc0158211031640d408b80e5007213dc0d38407217e19620d3c08b00a629040158211206a08e41bb80e50d02062c0d9865f04e206c425a81a7136a104c1f08949124a097c4ce90c706e226b20d3c4f700721a72072c3350056293c0d9865f047209c41bb818b0362194c07290070b2a13a4494825f1486270426e8ebe81cb293c4d481b30362069c25a84b901ca274410180d3214a210c42083711531080e4d489d1031606c432f81b30ca6069c0728a4f0b2a13a406988468057062c81a84291d760e1c27b802b066e0d0c7c88ebb096e12e41018ae506ed080e0d890c10316045c2378ed883b306c425984b708b506c652f808b00a6290431b83750406186c0ec818b14ea045c0d88a1d1422104c01c84f706861c3438786850d0e137c50986a321b2136c16741b18362297c04580530c6e07640c5811714ea16ac30d837509463a3c23b8941005617ac203813f1352268427b821f0cb107660ec820306ea06c45058e8f027e268a101c3b50406297c04580530c6e128c0ec84270a0e17342d5824d13450ed61018375076a0e1e09f89a8840729d40c58219070e022c0298a41076a0ffc4e88a9f090e136c28090d915562a544e1820309bd121e1da81d907fe299c1c389d114be022c029818b14ea086427c81170c6e134c2f5852d0eb21b3c7b38a4e87ff297c0458053031629d410c84f9022e18dc2518a4103b2125c213850706ca17ac2e6852d0b561d4c53684ed0d0a137a1dac34114ea062c10c8375066e031a1c3c4a514bd0dd62ff8a5e859f134c2f58486856b0dd4086824c83e3102c06341b18baa0764531808b00a606c432e84b5097216ac53a81f3059e1d54149801f03e20ad431b83b509ba141c280838714f62a241c98a7e876b194c32e904483e317540ec8a630b5619740d88a7503e60b3c149801503e107660ec82a1053e0dd60458053096612d481a8375069a10ac25089c483b30a042ea85df03b229e41ff8e8f093107662ef81d903161754045805314822a141518a0d07c60ed453e840d0b310ed6284808b00a618dc329865d0bea171c27390d9076907662ef82a30116014c0c581d9148229d450e840d0b321a84351c13f13311a86509808b00a6290450e840d0c6e045c85d90d91422136c273803909ee0d0c2e3870f0bd61a1c2968211000628220ecce8f0a1207b42ef810d0116014c520818b022e084430d802b027e26a44da833709ee16841a1870d0e1e1cac343903303b11a7608b8dff13c91a0609f89a08c37022c5118052894b022c0298637096612d40c484a48bbf177c2ffc3750116128c02945df93da022c029842b096612d41a684a1139d17561698a48860f094418345d1807e42f2015c02b007200bc4ca402b93e200ac4d442b5856a17444f582a513d9174615482ab14f10ad650689e3054e283a0fcc2b503f1166621884df205a3fd22b4c4e51e7d13b64f982a314d1121e243852c89d32aac2c38a4e89bf10c47204499827e269a243c21f04322822237c21f044626821dac13f06e705044d2432b83e6399c111899885e300dc44341ad89d6137c2ad408b835a0cac1c58391153a06b419583990716062c17880a113b22acc0248365031626c40d981a714ae03b47318a4504be42bc36a86dd01150bc617881ad06560e641c589d91f1e101c53a837321ae2b4422b80f5086241fc72042f185e206b625a84b9214e06b41bf432b86562a641ce8ac086570cac1788ac1074a27547c784b3096e15742df90de8663140c2ad432b8cbe194c2cd430580224192178c2f107460e5c56042f1959a0e2c56e41ad89ca12d425c90cb1d360e04178801921863a94178846d034e06b4216818d060a281457489e1157a10c40b5846e860b0e8c1d789d885e30bc455583af13a10bc61d483ab13c109d60098e5e8427111c4b641d981ea104c1f540db8bbe04cc21c401d875e35ea00bc0b301b6005c3c682790fa9005e0ec80170ade00720ecc0170ade28aa06dc0db03ea1e9206dc4e309de036c2e381d903b6186a06dc0db04261dfc3d086c30f1906ee213836e81b71bac00b80db0e060f6c1eb879881b715bc515801d81b213bc2718ebd1d92171a00bc0170f1a1bac1e783d90ffd005e0598017003a1e340dd81c3016a09e433687290e421a8c39e875f01b60d541d78faa83771e3400b81bb0f820ed400e80b30cda09d43b28fab072e0e6c4444275838602cc05a827901b21a8406d827510060c6424c4275838602d413c86a101b619b43a2835507320ed20ddc78d003a070c00b80b304f204762b383c481cf09e42b381c3078900763e780e7003a1a043d08e770229039e00e80d906321e8200ec78d003a005c05989cd0fbd007600b801d037602cc05a8279013e036c34e86b50f761efc3e780e7039e0cc43e1401d803a036418b87de803b005c05989cd0f19005e18280170de607640ed82f10f9d005e3c683050f9e09d43dd8017004600743d0832b0f4a0474041810f00e62c12195c1d903b60bc630d878684eb036418c87df060a1e343e780d906320c543df87c10bfe199c25580b30642077c0ec81db0ad2121c371874d05e21f1c2d387bd065609d430d87a485e313bc27184ed09d217442ea8d4905e21ef2243c66703861d1438343058faa121c1828021002e029c3d0878d0b32))) (q (ReplayFast.packedGroup 6 0x3ef4224896886e316bc1b88d83072a2eba217c03d20ca020a202c42f0809133660782a31a0512de60f8ca3054635420bac1b902e90b361d48d8e826b0b3444d813488cf051470c8be9072a38120a2c467028912262448bb51e4e2eba244c4891aea0eb46c94489874e0e846bd442f885e0e741d18dca890f08a46ec442f9bb637141d48dd6880b37846e4839f1bad041608280ee82bf007c0af8f688647144426642fb9aba0e845d342f98cc617ba168c3230f5d0afe80e82428573158421d42b7885e040c20242038cce1a0c1aa41458b8a3b3c2ac4085828a02142cb8081090e09220a7ca8b06f902161018085029d080e0a28428836b09047c08246833b122408b4145828a19fc0e5819d047a08e425b8f1d05162bc4101419d839619fc0a28f1d16162bc40da4145833a051415b82ef0b2e191c168874f05c60ade0a282b70572090a15bc59701d202143d282e90cee166c2b6813b056d05162cb8145057e165c54582e31d050afe04082e9010a1e9433b89910b36227c2b6813b18dd0a363a48623022d082e17d8290810b02140cec597028b18d47bb40859eb202142b880e90ada08442eb8ec10f4d021603c8f590ae2084410586570ca2196c0428f771f76072c14680e110d2067418d814505f206a415f419d833a186a146cf590ca23eec747808500fa01e42b88211041615bc04e856d0ad6196c12a80eb05a202ec0ef8025051a13c42cb88d52122140c2d740a5814602940124287876e240a042c08504220a1a042c6770b2e166c2b5856d013a14040fa80850abd11e682f88da841306d410443b788f20eda2e2ce051d9e2f5a232c4210b8905860b084648c37028c0528135004a03bc08282d08c2b0e3c6f64467874a0e2c1ce8bd283b3076423341138a02044a050c0a1162d0a1e33f82868bc700e45af44e98bc613a22ffc6390da1179e3978b7c8bcb16fc1a445e1871a2f8a2efc1891e51175e0e58b0a8bab253c41845af86e20e841c48bac8b4b06fc40c4097812e420a2cec2f7052213ac3524595838e28ca12fc09110d2097a2bcc1830a5515d60e2855a8ab30e245f0455181461d8a2a3c5012085150612680ae82b7056c0778101061104ee2b581468033006409d4175821e05d2296c22b1d8512de1708248840706d410144b3896e045a106ce3f06d907b666184b3189100460f581ed00220832295c86b1cd91486001836681b7064c06d451d82160092244c4890bc613c2276cdb105463182274c35f0a41139e35e8c6689732dac5bc839316dd12de2f285e109e112d612e80b30af215d40a344b385463682252c8e708a2252a251c5f10be6045a250c54109e104ee00f813a893f0f5c42244998abe180c278449793ea3f92106c4db041906c60d88558890f401c0744477841a055409a80ee88df051c1a44467827603ba12bc50104ad116e281855e83631d240d840ab809202aa075c1cb01d510a633b89f50b35083e0da820e87ff093405543f38a02157a1f1c05b0dd10f866c28d7d19ee16646a943df87be2e3c27a8b8c87bf13e427e8bf4876b0aa465243879bae370c30a8dda86ef0ddc154829b18610dde62182a31b3d0dd626184c103463f821b9cdc5028231621b8cbab1aea0e3c6b9424f9d1220e46c583891af5019e127815f1eb609ba031c06700c603ba1a6c5071649021e1e68086867310ac7ff4337887604cc091418b807e062a195c3830702151c23342ed81de05540c540698bce04e455a85d7004a02f40af80ee805700ac03442cf80560ce215ac02b0b5d071601581c4852f00ac14b427180560bb212fc02b0aa102260158088849b00ac1f9422b80561692101c02b177907e60158be4824b00ac09241038056040a0f1c02b0e1507660158e78836b00ac28e41b380561dc20d8c02b0e01062e015859c82ef00ac726411780561982077c02b03690286169822b046221f2045c0930dae4242029c053116e111c45a4053889a2332015c37503b2062c27b81170056084401c80a1073e0e841c481e306861c3c3438053159a275478f80ef20b2294a029c1d901420e841cf90a712ea2782015c1d9007202840458053096612d4015839f031613dc1d08343071242dc203849f12ea18cc56640ef814207641c4839f096a12e451290a5142900ae101870f0d0e1c3407781b3014207640c5811709ee14ac2c58a090142062c2c2858b0bd600ac0d8808b00a605dc11f823b14c229341bb8633148211dc52c81f9149505de25c84b302ee0282101c70f0d0e07640c581171db106ce0ec80a1073e0e840d989e1071225d456641b38116014c0d881d90c82101c85c40a184062acc0c580a1005606cc1268a19206a295c0a08003047e2a0a126c1d903620864320420383b20d041ef41b383b2022c029840b0365076625b84b30c3600ac5248e8f1422022c02981d913a2400c4f881b1031629d408b825e83b3022c029861b049a10ac4f8820303b1097e85f82f0849b0d3425984b7162a080e30d818b022e29d401581b10ca619742f585f505e23a3c50841b394822b420d3c6c701cb1a1c82b402b81ca07640158999036217ac0c58a75034e045c370902b05e21d6401d89950d9e26a401589990362022c029900f21a2264c74589bc834f00ac0c5832b14e904c60a5813081cb07642f5802b0362062c08b83e306560ad4016902a8057) (q (ReplayFast.packedGroup 6 0xba47dd8651064e3b04769803d0d5603e4103861b1dd6274c2ce84e504b211a432440bb85d23eec328864d000e0c9c34980e101c602ec081831b059618440c58eeb0c120f2c4e0815a8317136c7864103810a24ec1748007064e3b0434980e101c600f405183150306157423b82150f4a0f2c08081030426175c2c28e37053a30aa081c8e705b222aa05dc2e91f7619440038ec10d2603840718d5d080a062c16584bd0796040c0808653017612ca25ec03d0c92081a202c693064e02140c4855d0809037e0b680de8043148401044b981661e9413b87d482ef05dc0c5818301b20292010c0070972008427184ef03ea1ecc2e3896f08a21eba25cc007085e038403c803d0112139c75784bd10d612e400344e7885e01e4003803d01c20224435842f00f2001c0428353049e17fc2ae43cb800e02141a9855d049d04161e588fc8203040408244bd810a157225cc353049d11de0ed84770112139412c861a896708543208c9e885f10bc0034487896a18221d8c3b105520cc21e8cb1d11c50e0e4ed90de84f71aac13d8a06866312e4273839b075a315a13ac4f91de508a611480c684ab17c42ba41d18556074200ec255175600746bb425584aa0ea41d58bb484ab36641d68bb083a30a8c6a74113897a1a62075c6330ab901a620a8419184d010620c840b1849001e034804303a2001c00f80210cb9001e03481d10dd6001c7598ebb0966095407583650082044c1c184e51e7e2c04808898d0b190746034811301d6180c13a80430d0103ae07580411b2601a45d78043075e10fc6c740eb80d2001c08982fa80d314840208baf000e044c24488dd0a7e18b46c74041800e044c02080691d76010c19883d11da63acc07584b30d2215a40e843d18106017c07c8486866301a4020811306620f447698b2d09661a3c45943d180862e9c1d283a71ac61b9c6b3433180d2010c75d80410226020c02f8215090d0bee29f833080d314840348007091214fc34880ea80d3044c03482fb00063edc41142fb8082044c17d84890d0642c41e8822d090f3b4c1da43d196fa0e8465143bb8c6a33c2133c5ab0b99074610a88b28177327c60d82a31a9901a6003811304ea424424481d10b16099a020c00700d21bac02083bb145a09540e580eb130a02ec1c043bb80860d940038113002e020c0fb805b090d010603482e30dd6001c0898041145a095475981cb01d6081c4c280bb0d2222cc84884dd09123cac306404180d20b8c375811300820ed40fb83bb040e0d9c00185e707420f42243c3c70a860efa03ec0430cf101a600382e90dd6121c03c807d1d66072c075869109ca3cfc03490de890f1bac174811303ee15dc24387b9162915de1b289db0a4d121e08980070dd607dc00b84870912149c00189da8a87150c2adc577028d12ce06080ea890f14fc39385010cea16ec311864b096510f6021843e87332f541cc8dfc876b207c1ec83d710410896119822519bd0dc637084f92115092e4ac83cb1289084e1da8c2280d7061c39340078dd6092c12a800704263aec1b2898d06e23acc1ab820700d640421b8c3fb0426001c0898503008617942ae42138a420dc2003c43d0426001c75d86ab00d72c0435d838f00d510f6003824b04aa000c86f89db0ed50f8e2438cbc84271484003c789000e092c1b883650d2e0954089821313b610f4174864f1f75001e1b8824b02260fec28180070ab501a603481df0b4d092e1f180410496010c089860304ea1a022bec67b0bba16ca1f1c0410a42092a020c0411d76198a125c6eb07f6044c1b883650086020c02f83e300ba005c28186a10bd615f412583491b222ebc6bf8ca51b0633e41cc86e11b1e1d4c20d868509be3632350c50304260d2421084388caf18cc2a345758aea15722c6c25521be41f421e86570cb60f341eb858d11f519e633c843f09810fee35086a307f62ed2351c3a7071a2eb2350cbaf1b060e6c6c943fb871e362a125c3fb10b6092c3ec452790ae0f6c37e400789ca001c79f424b879623220fbc3fb03ed084e12586fd11aa1a8410983cd0a4e25c2350cbb3071e3622330c03b0cc11a766f78be902d231a2341cd7917660e846c8460d8b3e1b7c1d6806a897b12f47b88bb4897b0e4c3414381897a0e0c1c0860d09450eee1dd8fb68d070e6c5d54681813a1dec41146639c6a020a2f1c0350bc51986019803716d5110e4868443120915f62ed898d0afa095413a465f925e32aa32ec0bd01d509ee83e827b1c91194e6ae8c1b08263582146c66f0519166667c8d7f1aaa16646c644938e3e124a1e8c6531af1084e1e882128cb3192c1e3465791aa1aaa2bac5010c5615d2329ccf50432328a31cc4db1cdd186e02f8207017e1dca301c0151dd917be2f782ab053e30da2f7cda90546314a2ebcc2919520a8c6ab427f89f208a413f45c591c6111c47043d3920620b41e988f88b670b8c39d45af9ac62e9c1d58d5c86bb180c1ae40d18ae2034209dc56d0275058e20e8162846f125411b420b8b66082a033c0c300cd15c651b80168abf01fc03d8081002e00920f4c1e91319156620387d68227021413a8ea10c8e165c858808504ea005c2af83650086140c1a480830afa3dfc02f81130dd602142ac4113810a005c2dc81128abf021413a8f590ade12f404e837085e3144c17845598496215c46a83cf07b2) (ReplayFast.packedGroup 6 0x187a0fdc66708fe19ec1e9808503963f5443a88610a9e07041aa87410e861be43b08b2d1d0e0cb4169886d061604ac10286430c8a07ec2c7821f0a150f4e1eb83d910ea021440b43b78a7e11aa03bc07700050dde7a2837681db000c0764377800603a21afc6610bc50c9e6e38dc908163772188c11705820ad2085c1ab0215092e188824a85b319ac16c42c5822e0b1410742d98cda247a058cf350a2e02c2082c48102090b2e219851b0b5a17a215cc3ed155d07a60f485870e390a1e1db82868497366c5ae821d1a6505160a28cc4847f0ddc2a2405f8bde1bb402f421388563dca080c1ab02021ac2070c0e10495041621d8912810f021c082891881f303e46588327199107a66748c77054636f2085c1af021603120cec39d1af503ae63c83ad16ed01ae60a83ad16c1002600b80eb00fe1404004819d0bb617cc1b3806b0b6e1d6c165419d8a02151c2e586350c560672004c07f001207a403f80eb002e195c2a385bb06ce0d7c75c86d083d3129417384a506de08f4075809d09d201fc00b86570a8e18ac37b8eb909c501fe07584a506de08fc03f80170c8e097c27282b90a0207a410982d9099214047cf8ffd0b9612dc2d48af285b31294108836f047a08fc12f84e501d6005c1b3835903d215fc1e982d88427140400b8213099319dc1be85b7151507a62808d6509922cbc7fe81a30ad607a2272c017094a03ac323836706be0b9c33f81c5046e12f216ccd9119f235d465285130db242745a5425f813a3d6206dc9db01b503ae12f82d909ca1df4075822089cb129416c836f00f612cc1b342d984be0b642729049098319cc31984c089cb097c58a42d986de0d9c12f84a500f60b6212fc25f0b7e097c0bc90de84bf12941b7807b04be0d9c2ae84b38cee12ca12fc4a506de01ec86f836704be15720cec4eb0b52206c0ce44e39d6202b401044bf853e3062242c8371f4a247a10dc21b1235074660e81d1194111d600b802508ea029a1dbc3b7090a2472165c1c5059512f62808a8b0b8d12ce30c859a894b000c1b744a195f2088c5c8449f9aea106461143e3895612bc2588968844b127c11283e2893f3644652822d1abd048e0228122890f32946b582ab184508ce1168233194105c6360819b02e10b6630c8b2f16290ae616c8ff1057111ee1af860a88ef113443344118e9217d204ac0950cb1079e07a841103cd11d60aa810a819303247c441a983ba128204dc1a9035e026a233c3131149116632785ce8233046c08c802487970f2c34e443b88ea21ca21cc14102862c221edc3db07ae0f6441a43db90660f6c48c42138426129220dc481097d0dd61ba8449079b0f341ed83cf12e50f3642f83cd10a10dd61ba83db079e25aa1bac855079a212a094c12908360dd2094c4370872193c094442f885e00c401b8b88885f300c0198b7087970f2c36443c7818a0f1a211c78f10ae09e437e440598be0a8c6d743fd818a0d4c1e140818102000a1f0c23d000500ae0bf802a879705b40b78b7081f303e4155829f18610e660b5816f18a50afe17082be87070a840e88c9c870301cc453433f88f632946c8822f16710c9e1508c02818b031439b42ff837e03720cec19d08750b6600990008137026c2b042d18c0e0ff20acc75d02b10b3e01a8b88833b195432d819c85970b3c278417782ee14da15bc2d505ba23ba122c245033109ce419809f10e5097e30c8b2e84b311fc101402b823205ec015802484ab091c0cc42378b76170c2784215884610da109c44f11cd06667698198840f3f0c45041f58736373a0eccb49027e310a092c04d024906ce0ec8832816f01cc0df80b6833306cc0cc86aa83b3114441b41b383320cfc80841518c9605420cccf830141062e149819308b105de1ed849e82b7192c1e041458546368a08fcaf30c62105c314411d875a2dd208acdb70546337a081cb7705462ee207ccda50546313a071c769033209cc70783a717ad00860a2846700420e62070c3d7079a250a057c615179d01e65b4838f1899017e2f78ccc80472ff420c8cc480430eac47b400781b2060c08f40038046000c057807900be0084003842f0046027404280031daa1b4c0578b2d1d8226441a282550842128c1dc8709202223542cf838d0d7502be2908023815e008c7f740798a0e3d72011c0af06ca017c010857d000e10bc071803d004603e421083b88047001c21780e3004219ec196803d015e421c1a2840706ca2cb4760807902b6017c2be899101c202140518eb11c7a15742dc842105220ee40ec80230cb20e0480888d50b8a175c1f0838d0cbd02be003842f00422cb4071807902b6017c4c880e1010a00f408e8255015e3ac408a8176815f040c0574177800e038407185510ef904761b3867b065a2cb42be8991010a121c2f885b90b7e097c0bb82d1016607d43da87b1038204720bbc177015e03e418d835f028e183c0af41778aa202940c48237056d056e07080e302ed040e049824e81f302bc00c8540817716146154083830205f4077405f8042001c01e805f0106038c33d8e87065a06cc17f861a81132434223891880430084375808901763aec10a86aa81770ba4010836513b61bac86f408980421bac21780890d2602ec0c58eea81770d941c14089800e10bc07080e300f200f417481db01120b0c2a04021800e10bc01080790176)))) (q (q (ReplayFast.packedGroup 6 0x12b42578ae30816400c5a5836b0e1a1c5c39583e907ce0fbc00680f109ae29cc7348e6d06f62a440ac893f158d075e0ea9005144107560ea900509390756141840b001708a43344005895e001400581d7068e1a14386825713662b8c10b81d50a6227ec108822f03de286a12bc1d7068e1a14386800b006a1644310821703aa044420a80ff0672159210bc1d70016106409f83791371075e0eb800505063fcc08841d7801610641bc81d714423a3c0a08a8683af002c20c837916961c340a08685150e09f41f08a3a8017002c31e4123810212da07bc02d042e0792005c035009200141a68282800b001409184070812103400581d707de03da091c1230e5a1c646e9859083af1cb438c80050db6374c5524123800a12b42578dbb07d203c40918111085a18f2091c0350246002e01a81d713dd001625884ad095e102c12b83e907ce00140054257896212bc39686890e321c441a7835109960f9207bc03509a2095c2b2400b8016133c19d8350806b0c0c1d58301006a04441ca842b1ffa12bc1648283095a0e8401a8111072a2b2426880f707d21cb439a84ab0bd6114a1d0c40b07550e561d58341074100d618183ab006a0c061d68300806b00d414182c987560d041d083ab0606104c1ca82c8882714fc3ba801f0aad00d618183ab006a104c6dd86890e220f8c2c843ab89420eac31e4517827e18821d5c3030a2e18842c883ab066a12721d5c51b0d8a0eaa28dc6851ba60d941354517827e0442250c6db0c790d1e6e9834713710fbe2d080f707dd0f8e27b834286f30de452843c9883e2ada1dcc4b109560f8c1f8896684fb12c4257827c87573d9c33443a1860615941d5863c86f339846e94347896212bc6854285850a17e479e42efa0d6239214bcb4d16920e9c57d428999720eb4661415782ae0c540c7424b8832102c63841338bb615ec72d8359079204cc14b83b8846b0af4105422385360aa46164051868e014209ac015051204d210fc59703ed07ae10880030f4e07ac111821d04223ce41d6824a843b07ac3d38211043e08d410e8ebb1a2d087e0f587a704220bbc10f8ebb16510bbe3d382111d762d5a111c22303d61e9c10882ef043e3b0457b42ef84461e9c1088ec115fd088e0f587a704223b0476541eb8f4e084411181eb1d822eca0f5c22303d608443d38ebb1d8e3ce41d68d9a844707ac10887a704460bbc7608b9085df07ac10887a71d763b1c11183ad1e7233fa0f5c2110f4e2cec75d8b3703d6011c25082ef075a2cf2177c7a704223ce20f5c21103d61e9a145c29f1cb9095e07e833880f301e462a8c4f04ae0e9c5b44257989e0bbc626828b1896095c22d42ef80f20e3462a428b80f231541cf8c4e84af020412b42718b0e41f212bc07918aa313c07482ef05160e341cf8c4d1896289c359837880f301e460e809d01b2313c12b8c4d0712312c7c78151015a02ac7d88df30949095e03c853f0116312c1ce825718a101e660e809d16d2313c03c83a1074a312c62882fb09ca191c13842a781020d940044299854a0a641538bfa8a1f36442888d7e82d705ac04d450b813a103a21dc5ab087505be2108d2682d705ac62a8b7902de31da278c42d0b9105ae0b5816d02d22fca0b5cbd102d637da1cccb7718ea0e6404d407980f2313a277c53f04ad13ae0018b0489d3139c1d386db18d60ebc715843f008604fc5ac44e78db62ddc5f583a317e210fc021813f15fd12960438085079d120e241845d88ba0e4c252838d1c0d1296807845d072e0e34715445d9c36117424183a3201e3882241c483074e1782241c4a517d5096e026905483bb077412d43fd85ca000a179c31705e50d7e1a0835e8203068408043858682093a15fc2bf04910e0e01e83fc80570114015437f86160e0a0e6c4830cda052c2fe81310b1218720d6c5d90be901fe2b5807e812b0e1404a837e82a302140d6855d1f1e05440e6808682a3140c17d815089cb140c83640a7804e029c01444e38a7e1a2a264c211000512de01e902e894b0e6c70d40578322015a1bec085002e155433885bb06f90416082809a89332f040b58c42891b1f4c4bf446b882e1232200c4550b6903b606d8400817f02fc076446585462e9222dc049205d10ee213850e879f20ac1e783d911f510ce040836e843308641b841f58baa376c0fa8bc082e705cc590886282e7043c0b943ed8a7a1262008c2bd0021089e113868c845b08b427943d78a022b0c45184a30a8d069e27c81a7055d01fe042845b00fd0f4e0628f3284b71ccc12d43c599760e4c66141fb802e005400d90670ead025e3528096835330bc1c98c2c812f025c0c6413b8482000a02bc057013502e612481988137026c43a86eb10e60f1443c80b907a621dc1e288790dd607ec439409b87a621dc04283c502763f940568a8b20960f4c43b83d710e2176c04286eb10e61e84226909f10de002428081a9068e119475c809a87af1bac223887287a71bac7a943c5878a1bac43984510b7e21da1e2c6eb10e61134437413b8dd621cc7a9813b10ea21dc226886f03820f1209dc8731ea621dc226886f0f4204ea1e2c09d0ac60f142df887886ab000c0cc40b988fe199c1e9881703860d5439f87510a9e081440b847f07a6070c2a7857f0172080e1e28645040502e625d80b907ae19ec35743d786520b9c7aa42058616) (q (ReplayFast.packedGroup 6 0xf34044c1411b8501f602180d91fde0d940ca807d000e394c1a2814f0572022203ec07d032b1bac003859701b2010c7f78365068a053c7db80810846149c04a414f947a06541fa83c6817b02fc04a4007829e001c7f7842106ca053c06b86470179053e04080d706ca073c0fb814f015a026c0adc43d04d5042e0ad83c30b5216ac08541d39d621722080c0790f920aa414e8cae81eb370c2f68df0812b013461180f500063644112804d184608440808cf903a63294121803706ca35fc04a8d5505461d1c178827b8d8a1a147a74095812a0894283810103a601346118ca5006e33e46c88f9f00a617ac243889283a7025472282248203089419a804d1846329407a804d184600dc1088d91044a0d9411e850f1abe17b4154902a80a716ac02985cc812b02540268c2301eb04fc59c4095809a308c112821101020d9400b8095047a05046af4095844a10846c68d7f0862013461180f5084e363c2038d910a0e33e42cc84df03a616ac38d868505661a243a983eb07d2133c22a84572102360c2f58bc7012a04043088fe901523b82112c36f009a308c6ba8039093e364427b82250a12277c6af825f09aa33e2112c04d044a32946ba849f06de0f840f580c6809b401436d8277009a32940638d7484ef0844001833e809b01346ba84150816363c6c68277009a35d42058d8d082a28d46c7404d880e01341df427789160e12112c2251846357c65284f31ae9076621c81d884d71b6c1e5425f8b023e441f14257813e026a122c4d31fd21bfc0548306824b06bc0d1842d09e23ac4092423188ba31e2117c0bf00ad08761d384e6839f0bec39183c0839b120c71941cb9d6204820e2c62b0589053e758855c81af1404260814f09821572045cc431836022c06b839f1891035e1c4839d188213bc622408b987a310c0458b0701ae31241d1843d1889035e0458b0701020d940218c43188e162c2818349013a035c17d837d09c9035e61f8c4318820f041d983cf165e23f2045c08b1892310c1d183a7188a403c5b3408b988e140c62180d700da162c0458b6701d20e3c41a84e31881022e621808b18820e2c8078c4482af071c0ab40bf817e075c33d821d0afe12e404e86eb113e404422685db1132045c0e281cb08f63efa0e5c0bf03ae072c44a8891043a15fc25c86eb2022227c04e867b0bb6045c3ad88a5061e070417a889c839702fc0eb80030332224433d821d0afe027471e809b0372043c0e5889f039e3ad4263830b062e229433281cd113a17c473a41cd914a11b40a585fd040e18720e5c0bf03ae224433d8e3d0136043c0dc821d0afe12e404e84bb2022176c08b8e750eb622744528467039902fe10e857f0dd609ec0e580bf0dd61aac10e86eb04ee11e210ec21d04be228210ec25f03ae1b9210bc3f708e908362f881110b6e16f439941f99fd202920ebc1d703bf0b8c0eec211000608340f541d783ae0844001823083af08447c1414f8cfa021400b814f0b2d07261698594838b136c26e814682d709940f9857c80bb1dcc0f5405b95ea017402d415f80d2105c60f4127835230e2076c3c51971020e0c8816a80b7016c04140c5a01603a2054ceb1018a014c31b86350b560c5c8128781003e02a45c080e8818b014c31b8635010202a418b87808163317463083af16d5014e31b863500a602c404e80c50102072400e40c580a60dba058c5ab0162172c284862f0c4e031405c83170621031600181110b5602c42e58509018a0b040e240b18c5e189c05881f9018b0c5c7f440b180a60dbc2d5863f0c6e18d431785bd03be189c02985930e6602c409389f5018a02041fe81c91fd2057c575810680a716ac31b862f0c6a189c1a085070152014c29c829280a7020477d80850b56172c0ef81f90e6602c436580ed03320af410e805281db172c2ee82e5088902c6084878301da02c420140c58b560bdc4dd801f03b902a62d58317052202a4088862f0c4e0c441638335018902a631b81c90a0e16ac18b829503be192c230801f135602a20eac4df16e5074624c8dd683933ac405641c5858e09020cfc085002e1c12059c25d01661cca0cec1eb00a505666ac8cab054630aa002c005050904ee002874a826f00140cf41118c5e189c08b40ff8cde03c630b877c818b04ec12240bd886e437a054c09d07f502960e8837f097e2fe2047c08f1b2606746cc408f811e35d41d18d76811f0e7c1664065983e30841c98c2a806b238c22088e0801b4254281800880172fac2c38bec800f10a400386770be207142808085002e16dc382828c800f19dc2f881c507e500160058005006a402c510400580ca001c0028419027e00344cb8229133d0196003800b093a3a3c0a084a88017001c002841900161642006d00b00690016002826b0c7a001c1b28516800f04442508035001a0444022842500ca023c0528035008a10942d48ee7000e005c07f903b0049029601a84250b523b9c0028093049a10d420f8ab707222ab2047c1c91e25019601a842501fe0194047817f1605019601a84250b523b9c003801701fe28c40228005011a031401283b900ca10541e4408f806a10942d48ee7000e0114052808f02f602a2052c035084a16a47738005095603bc21a841f156e1054481400781fe0114789800702f605fc05280bd026e03ba006c11103ae075401a80450962) (ReplayFast.packedGroup 6 0x37608782e700fe22da061c82d0dd603a4067867b009a03bc06f831d10ca075c03980dd11a204cc44080c30d361c843bc834b1036263206ec3dd0cf6185c17382e310ca037443f40df81de20b40748121063a2264001804d03ae01cc03f8b3502d2037a077c82d009a0f7433686eb01d20c2c077831701360a1c3c28ead037a1d0c0cd869f0a6601dc44c40ef81de01dc082886481df23c4026866d0616052416b40e9838e03a433d85cf01de0134079830b062a0c6407a847f088e25ec082c67b03be185a07acead0e7e1d4448482ad11e103ce0e38fd3113103be37584fb116e19ec0ef8e7c81d313ec74381dd103901fe0eb807309d5002600480e900fe3d62074c0090ce21e2c2cd809d012a034606b84a48013034406b809300120254064c2e7014d00260048093066a0bec281801701ae03440fb855d0c721c8c1f681cf0192392c15381c5048503660fb8359039d034606b80bd01260f6c068856f094903460498f5907b5033e0dc81c10b49030e1ea8e58814f001401840a38cf6000c197807b034a0d9c2fa89f5092501a6034815f1aed027e2c5852e813302fc5828b3105463e0c58940098126002204bc587001d024e21980850126124436d808101d205440ec409384c602141eb404d8126013423e4093920a024c026890d012e23944c88099021e05940078835015a095c7ed842b16c5026604c804d0885026604d8269123e126c049c91918260136375800f009a0252007c0bf001e0b8404940978892247a049c0931da62462007c09312323ad40498919001e3cb404d88ed017e0fe418b891f11ca23d40678f4b1069003e00780931fb62462007c92111da024c48c80bf012e0fe475a891f062a239400788f4812f248404d8093123202fc1fc891f11ca113c0ba8905091e2452049c4bb017e41f4223890d00ef176c173833c80bb120404d404d87b602041b68359094900ae108805c8033060c0bf818500ee3dd404c801904b60dba00cc09705c205fc03b818301b200ac12680190126028c1738f6d030a3dd4199804507c20f4c59181f70062013204cc09705c2060c0bf818500ee3dd406c817b06da078c196824d0032193c10a8366812f05fc0bd81830666025c07785b105d204e486f409780ee10b4001818301b20234015836880ef01dc0c185b080ef01147f88333162a060c0228459066d01be1ec806e80270d7c009405b80ee016a048c0a909a5007e00f813480e3141c0b7406f813e05c2033c5c1082101661b2819880a300ec0634047810202b201dc419011500ce27b825e80631214414907c805300a401d803317a900a61678cd2804f3ac40c340258ae6156a000c35f002600a400085eb00de00941b2842f004e011c0198b7316ee2db45bc83df086200c2023c00100a201640338047086213d4018c5850a222a9c15d402780de00a41af801306ca10bc01285eb006e00c4028805900ce011c1ef8431081a1614294402586be004c014842f004a0bec281802701020d9406b8017021607da037c35f0026009c1a6402586be004c515856b004a021400b80270a0e11ba033cb8f0062302202ccc0500622e2a028cc0700622e32023cb8500623002012c56d1455004e3308b8300622ffa006c10f0135001605f82e105ce0b4c04480a70186034468d907d000a20dc48d88e7001a098404d400d817e0b9c04488370386239c170809d03fe15c40e3805900ce00340098051015600240238155004a063c19282b50a5a18440f4809708e209bc48b81af042d011e00a8047051e11fc0f440518ae206340a987570322157c028823905f9004e2b8801313a61d5a006c09d03fe02242b887770236046413782ed0122003404c8125020d019e2b8831500ce04640ab4059892a245c0ae85fd04b10016002845111d5001668d907d0cca101c044825d063e174c22887cd0fa2238c419821b02560164392806f0dea1db417c85250a46161c2c190df089204ec00285f70bf617f435f89130e620fc44e483e70aba09cc0568bee80df0224419825d017e08447e381f31ea223ec22486b70ef1016609581bf0ba602fc10886ad0de21be43b784e11f8e0be414085130a4a11a404d810f06261aa4158807100de0162068c08907b5030e05f82e71a95029e33a80bf013a08ac05386350a020cb407981a504020342053c09d017e0b9c0ff867505c2022406180f307c208e40d9809d0cea0cb40d2826f017e03cc1008eb1011215c40568257014e004c129809914ee08dc3c283bf0661029e05f809d0cea03cc100832d0346068475880890ae2097407a82370f0a04845bb8b7916be029c2c3827e81eb19d426e86051f0a091408b8eb704261074028851c818718dc04e8111062e189c7588089017e0b9c170809d081e06cc056825701ea3b7c137876704da06ac061832b07c20b2c1b640f5820e141c0b78463020a07341388bf281133d1c05f407d827e30aa003cfef084e10b403e819101122c64003822f0422026c041815b06ca0e8c094407d8102116c7f78427084201f4003804301b20c140568597057205847d888fd12323f5c48a40899fde01f407a8427000e08840448081092e07da044cfef085a022403c40f59fde10b407a41299bee37d46658def1bd62b645e640f586ca01f40038fef0102053c07a8597043e04a41ba414f80f2020403e80070b2e))) (q (q (ReplayFast.packedGroup 6 0x13200ac0b3002a02e400b808705e60d5c7ed80a7002a007c33782e7017e00b431d80cf03f200d2016c2e7017e02cc1ab80a7002a16fc758866f0bd6189c09b820903ba05cc5828bf91852302c0168370802b16f47238017003e16fc00a804f009602742ed80aa813b032c025804f002e007c088809d00d1032e025804f002a005c00f866f010e032c31d40b3816627d405dc2e7000502ce2df8fef0166128c75885bf024202ea065c35d023d02ee00b801f0b7e033c168811e8167005c7ed85bf01fd02ae771811e802f16dc2de8017015618cc31b801f0b7e3ac4090807905721562055c5b70b7a02ac0cf80b3019a18dc00f80bb01ae00d4070844d019625644938077115e0bfc22f8938817716dc2de80ab0cb6007c2df8eb1088a0b9c05d80d708ee16dc2de80ab06ae02cc32d85bf088a0b9c28c81ea81af18dc75a40bb8c6e3ad418680ab06ae16dc2de80b30cb616fc22282e70a32007c05d818b022a07ac06b411582c63b141de40d7889a22c205dc0ab06ae16dc2de80b30cb616fc22282e70a320672055c6370c4a128c3378328814f16fc0e5401f8b7e036400f4061870202f200bc061002d023e2838360811b06441cc408781ae00241dd405b9622016c614406386b6038a02dc0bb0129012614f8c2c805700ac0568189001202fc173850b1fb6029a015c02b015a0624004808e8057436c01580d9015a06040c484c3012a00641b2805b010e04b4095402b815a06247ed802b015a060402481250fba0454121800906da407404a8767026500ae06c813b0056046c04a402b815a05f40c081eb00c607ac02480ab022a049404682c3005504ee74880ac802f005c377405580aa06ca064c0550191029e02a80a6803f015400f403180aa00c2012c017004904e602a845a826f005c106413580aa149a099c055043d04b602a81fa80cf005c033412b802e0e0a094c05502ed049602a83fe823701541da40ab80aa02aa08cc055205d045602a8e62821b005c0a3410b802e0d4a06fc05520cd033e00b875a819b005c32540ad80aa02b2065c0551089031602a88248183015441940bd80aa20ea04fc055107d020602a882e802f005c02ac09f0102129402a40819e9602040cb40b58b0a0872040c991010206ec2e4409f81820204300409383da033c065402380b2024c0038079017a02d465b8023198a17b427b803906861c3c3438ca10466027c66440b580f202f400380b50282370205ac07900b208b420c80b4817b016400380091bd2333c20c82291ae102d61148d5a8127024c1b740af81b22282049cb4f012602245a940a3854601e2049cb4f07460e9c5a8900f15f90226049810a80ff372c03f8d5c810b378c007405580aa028c00480af016a0204062405581be13f40f080a3001202bc0408085019a02f404a80890d72025c1138055057e384a06fc3770146002406f8c6d086610b405180190241037e0518009010204fc5ad40a381be050c05140df815e025404990ac8147020404980a3015f021402640599be202bc06c80df1bf201646f3839d071237d46f6853f0c59037e2a680d901bd042e0308058815f37c408580af0092024c6fc83a3087e37d2057c10b1be202145e7821d015e0e946fc814d0c6637d2085c0931bce37c41cf8df881bf0ae402640d187fa064a010c5070121002e06c80d10682002c2ae83b70c660082005c00b009903660308596802308e400840d197aa0cd45c48beb17aa03645b880d100de037c0048bc10bda0aa42258bdd1f6a02f206fcbed01be2faa06cc6db17a9035e030855c81a3043419a842e80c3018406880d680c301842b784730b3619c4272836681af00242148501097a154c345809480c3035c00480d92096042c783806106c5042e06b80d91efe12cc25e40d99ef6035c004856f0c323c1c030c06104a9035e06b835901b215542a9868b020f129404a40d980121bec25e40598aba035c02c80d90b7e149a02cc0d70a0600240fb83491c8a073c021824900b10406080829901160aac1508cac820b045463540f5803214aa079c07d1679037e06f80948017002c04a40ef8d8e1a1c84083651b9903a636d8028816b331c04a40a38d720252037c029206209da014c095017e03bc014823b01d238240048dc5215202d2014c02901ea043404a80bf01d23824004824900da03cc04d8dc51c0e027404080d70bda246c7ac883705b201ba014c0f5012a02fc0748e09001209246e280ef03b6084404e8a2b0052147c28081b10a7e028a014c5eb19a6381c6fd8511204e09d4152829b005237947358dac81eb03a4704800906e503ce0748e09001237140e48eb101d2157470440ef812a02fc0748e09001206d2074c54d012a381c06fc597012d037606e83a7074a378206ecbc907462f12065c0cb1985033e154829b1871032606480be81870a245bf40b596aa04f462c407f8b12003a00fc6eb01d2030c44186eb01d2033c41680c3003e048403f810f0d4d01fe05a82e7088e01fc45a40b581160d5c223895b05aa251a00fc121009a22144a5810f01ba022c16d82d5116e25740fe88d1091a159c0b5894b0242221408780dd01160b6c45b82d512ba07f446880b5064217744bb812d0dc604dc0a4814b12c625f400f8ee31fba1a5425340c381d2048441686eb018622144a5810f01ba022c16d8077116d) (ReplayFast.packedGroup 6 0x4037806d005a132400580c7008e101c75885c901a20102007c03b000201bc036802d009a3ad401c400b800200ec60f82ab1ad1000601d806d001e0d040438001001603a40028035053638dc00b400b808610b47c34001803a00ac0f0800f003a007c043803b09920d94012802900b602bc11e800118f208740824001810e016c26484f9005e00047b383a70d8e0394631400189f2021c02d84c903c2002c5b08b6d201242343a980010d0a01c40ea402f96f231b41918c6480530094043803b054600a45dc85051b7d00a601d82a3006e132427c90ab0d8e1a1c0148587015e069c804823d1a0900a66dc905d1b650096043803b005e02541d3846516c5007e28380210152014c1fe85f30be210ec1058117004a088401c8106803b003c01d806d068200d415480870027016c00b400f80260014009803f0992003c0638407003a060c83b401d810e018a007c0130af2003c01d806d005a0a6c04381b68027007c0158065017e1324043800f003e01940f0801301aa079436386870052031c203823d007a17ac2e486eb1d62007201ec4c9018e07840098087083203ac10c806a8053078406a803b099213b42028587015e402411e84cc803f003c043803b00da07840168093013a0a6c15483ad03520ea45b2803d1869003e04784c9001e031c203801f015202ec2e4401f8992003c28a86c70d0e031c2038069010e00ec03681e1005a0aa405485c90bd602fc03d801f005214bc12582310212042a014c4c9010e011200fc4070762007c07585a30a5e161c03a400f80d2003c043802880d31324032803f1f0e101c06380fd010e00bc54889bb05d634d40348e69175501a627e84c914ca3aa4842406580ca00ac0268065810e00bc01d84c900da00b404b82a9018e0eb40348b63007a019204ec03b00da088c01a4097807601b401a82a9183d01260f08048812307c46d3408f8ba20c54548407d807601b401a82a50536368a037c2a500dd012602482ab02890126024807880ef07ac030c087017e01f400a80fa80331bac00c404b827e00b200cc4790032223c46b8077088e234a019c08701110066108808f003200cc37589348067084400c8061009601cc05f841b006621ea030c019013e0844047401980320844375845100c100662f5821100321bac3c787b905be0ba4016401980321bac22880bd016e24aa00cc6eb08a20062047c88f00ff0774171835480fb01f4017406f855201e202ec0f50a5615e476d401d85a62e5400e403b8dd600ea028c2790ace1b8c13281f304822604123403b87a20054474807f11c6031400b803b1d5a1cfc3a88051040a0c72028c8e3018a005c01d81c300a202fc101403b80ba238c758803a80bb0174471403b88fe23a200ec0ad00720072016c03b00590146375806e809f31840f88c72808b13cc02d403b808a00ec036803509920142022c06d006a021c4c0854b198500ee001806d006a00ec10880c700da00d40228981010e0d0406180ed075233f465f4045807601b401a8981010e330c0018211018d00ee036803b006a102c2038341010e3fcc6ef83271fe601b401a8121030a0eb45e14029805214d46bc858b008900f601e85de8067021c0178eb1009d0076019801d001216ba044c54f005d021606c8096801f0364007407f81b20bba03ec0d9040d01be06c8128809f03640ae404b81b224da00cc0d91265001607a800502420024216842b01c500160048019009e01bc002804a80df013c2158fda809f01bc00c804e80df3ac42e484fb017d013e36d804d80121222025c42d08560072019c03301b2012c807804d016a0252025c04b012a0e8c1c681391b0d012e0258bb107460252025c3a7012901162c2802e800b036400280be806300e404a4005800a13ec018403981b20322019c087005f00bc01c8d7a805f0114655802f167a00cc0018ff3042207c46ca4045a00a00ca01cc6db006500be01986db005d00ce0798c2b1b3600cc1b28d810a2201146b38039066a32aa022c04500660d9461580030422366c6c08e8f01b632ac01b8511012a012c2f58274809703642838f9f09a605e409a404598563a3c655803707c233fc0018d9b00660d946c0821102b21d1c13d844a806730ac6bd8419006500e601b85ed205100ce6158039000608440228d6709e632ac11d8cff0066366a022c00304223a3c0638caa805f35ec0278cab09fe011461589e50e2a1b3c65584ff005e01b444b81e4808b012c12780450231012e6bd804f195613fc5da8113003a012c5a587150d9e0d6c6b8828b01ee15246ac8cff1402359a027d00500f9012e205848b1b2900ee01d8035806a021c06c807f005100d619a802d006a012c0378139009d01be04381f507460e348078dd0809f021c21e80dc8097012c6e7839b0016403c1cb8dd68097376427a8cbd00de010c0438507087e375c36d808b009e022404285eb0096184c1c3808f0122375411f81e68113270c09c800a810b03bc6ec404b8116141c65e85eb009608fc1558084809717ac20b80370a0e37643a3899b0d9a367c02580858122001a027c165144e0742025c739082e05b415581e7133611446ea8d9f08d610842004035810e376c6b380d9010900b65a4802d168a02245a6838d052e04e45a3402d805a021c5a6402d873e2d2200fc0b1082a047463b401781b2)) (q (ReplayFast.packedGroup 5 0xcbc1858637021e06840d181311ec6245a000c0170012001c01d8087123a246c75882dd0136043c000800500b5000604580010059002600482e70cf6001c2238617002a2442004c007002a2472003c017010e001c01c8088800f005c01d80870012002c00982b7005a003c069800700ba006a003c2b7000d003e01980168017005c00480e70076246c16e802d000e000602e800b01a64014000400ba00a002a004c017003a0f7427d809b098a1d1402886130a760c6c7e981a50cf606b407880190012003c086401d8c2613ec01d853b06363b347e981a10cf60074009801f0eaa0484184800f00cd007600b84fb0039007e47582d50116043c04d84d91db60c5410d401d939a026a00dc9611791006625a8018802707f400c400f84a20062000c00116fd00360008b128017000464f400984de0062003c04b01150006003803b0002002400581e1000a017a004c005002600ac01d80010012002c202800f075a0032009c005005600ec004800109d2003e005812e801b002c081400180760004004800500160784052800f010a0032007c29f014500360058dab055630e2000c005005600ec00082a30012004a000c0170012002c000800f001a161c598400f801204fc0058c390a0a2d92006c00b0002059a005c00d00020784005800d003a008a006c1e100020924121800d01be1432006c03b0036003c0f080010492002428386db004a109c00f81910019006e00781e1000209241218235057a16ac28380a9004214342e685f30946006c25a820e804b3e7c00a826680470774030401d857a01da007c00106dd001e003800103c2002e0508060800f0784124800180da00ec000800b001e001400e807d006a0a94003401d801e3fcc002800b000200ec264806d005a0a9414d8090801f003c0058001007607840808009003a001c80782ab053e03e461c83a31869007600081e1001600ec08085ef0012029400784c90092007406381f100f2101c20a829f015a30d40938c33004e404a007c00b000200ec264806d001e00147f9802d054a0a6c0038da703e2368a007c00b000200ec0f08101014a00242f78085010610f4007400b800200ec264806d001600fc7c38005010e101c216802d018e0a946b48de9010a0162005c0010076002c04380070556004a00fc05701060214046400b80760004007800b00b20aac00f81230905002e005808700760004037806d005a0074042801f801e00ec000806f00da00b404384c918c2013c0638193080e0ff40e980ac803b078406a800100761324036803705560abc36686c70e261a1c0118587015e402411e8d0d08320f8a005c00f0076) (ReplayFast.packedGroup 2 0x1bac0008055000a0004173867b0182185c2238080800300ec000800300c2001c03980bf001a07bc05f8099001a00440f5400780020d52002c07f00c1000600b800107ba00c400b800107ba19b400480070076114486f8d4b12463ac433a8cf10136))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24255 : (runProg 6 (evenMask 217) (s24255,get4 s24255 0) p24255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h12 h22 h38 h44 h76 h86 h88 h90 h96 h100 h102 h104 h108 h116 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s24255 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4638,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z950,(R Z6160 u116 116),Z950,Z950⟩,⟨Z2133,Z7044,Z2133,Z2133⟩,⟨(R u63 Z3140 63),(R Z7745 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u100 Z186 100),Z5165,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1235,(R Z6467 u104 104),Z1235,Z1235⟩,⟨(R u38 Z2363 38),Z7176,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5397 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1494 u95 95),Z6729,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z7321,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3589⟩,⟨⟨Z711,Z5848,Z711,Z711⟩,⟨(R Z1919 u102 102),Z6906,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2860,(R Z7537 u88 88),Z2860,Z2860⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4781,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z979,(R Z6223 u116 116),Z979,Z979⟩,⟨(R u122 Z2170 122),(R Z7087 u88 88),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R Z3203 u58 58),(R Z7812 u116 116),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z5205 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1294,Z6555,Z1294,Z1294⟩,⟨(R Z2396 u102 102),(R Z7204 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3397⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5416 u22 22) u86 86),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6761 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2645 u116 116),Z7375,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3680⟩,⟨⟨(R u79 Z742 79),(R Z5976 u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1937 38),(R Z6943 u116 116),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2932 49),Z7576,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4126 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4818 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z6296 u88 88),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u44 Z2243 44),Z7110,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z335 79),Z5304,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1371,(R Z6604 u104 104),Z1371,Z1371⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7235 u116 116),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3465⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z5561 u90 90),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1712,(R Z6815 u116 116),Z1712,Z1712⟩,⟨(R u113 Z2733 113),(R Z7450 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3760⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z6032,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z2024 u104 104),(R Z6975 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u122 Z3005 122),Z7633,(R u122 Z3005 122),(R u122 Z3005 122)⟩,(R (R Z4282 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5057 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1132,(R Z6396 u88 88),Z1132,Z1132⟩,⟨Z2339,Z7135,Z2339,Z2339⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z380,(R (R (R Z5334 u22 22) u86 86) u90 90),Z380,Z380⟩,⟨(R u96 Z1425 96),Z6660,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2528 113),(R Z7276 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3536⟩,⟨⟨(R u79 Z659 79),Z5650,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1808,Z6885,Z1808,Z1808⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7506 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3829⟩,⟨⟨Z864,Z6096,Z864,Z864⟩,⟨Z2084,Z7012,Z2084,Z2084⟩,⟨(R u127 Z3057 127),Z7683,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4678,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z965,(R Z6180 u88 88),Z965,Z965⟩,⟨(R u44 Z2137 44),Z7051,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3154 127),(R Z7752 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z201 1),Z5178,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,Z6488,Z1273,Z1273⟩,⟨Z2367,(R Z7181 u104 104),Z2367,Z2367⟩,Z3324⟩,⟨⟨(R u65 Z452 65),(R (R Z5402 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1499 u95 95),(R Z6741 u104 104),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z7336 u104 104),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3613⟩,⟨⟨Z717,Z5858,Z717,Z717⟩,⟨(R u38 Z1925 38),(R Z6910 u104 104),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2875,(R (R Z7543 u88 88) u116 116),Z2875,Z2875⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4787 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z983,Z6244,Z983,Z983⟩,⟨Z2180,(R (R Z7092 u88 88) u116 116),Z2180,Z2180⟩,⟨Z3211,(R Z7821 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z295 u102 102),Z5219,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1302,Z6563,Z1302,Z1302⟩,⟨Z2401,(R (R Z7212 u88 88) u116 116),Z2401,Z2401⟩,Z3432⟩,⟨⟨Z512,(R Z5428 u90 90),Z512,Z512⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z6769,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R Z2668 u36 36),(R Z7381 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3688⟩,⟨⟨(R u79 Z747 79),Z5992,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1941 38),(R Z6948 u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z7585 u116 116),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,(R Z4198 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z6340 u116 116),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z7116,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1388 u95 95),(R Z6620 u116 116),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7241 u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3491⟩,⟨⟨(R u15 Z621 15),(R Z5567 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1763 u102 102),(R Z6822 u104 104),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2744 113),(R (R Z7471 u104 104) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3764⟩,⟨⟨(R u79 Z788 79),(R Z6048 u88 88),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2029,Z6980,Z2029,Z2029⟩,⟨(R u122 (R Z3014 u90 90) 122),Z7648,(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩,(R (R Z4292 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5073 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1174,Z6416,Z1174,Z1174⟩,⟨Z2345,(R Z7154 u104 104),Z2345,Z2345⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z5339 u22 22) u86 86) u90 90),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6668,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2533 113),Z7288,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3547⟩,⟨⟨Z688,Z5824,Z688,Z688⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6890,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u63 Z2826 63),(R Z7512 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3841⟩,⟨⟨(R Z889 u22 22),Z6123,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2105,(R Z7018 u104 104),Z2105,Z2105⟩,⟨Z3068,Z7695,Z3068,Z3068⟩,(R Z4402 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4696,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,Z6196,Z970,Z970⟩,⟨Z2143,(R Z7061 u104 104),Z2143,Z2143⟩,⟨(R u127 Z3166 127),(R Z7766 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5194 u22 22) u86 86) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1283 u90 90),(R Z6524 u116 116),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2378,Z7186,Z2378,Z2378⟩,Z3351⟩,⟨⟨(R u12 Z472 12),(R (R Z5407 u22 22) u86 86),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1510,Z6749,Z1510,Z1510⟩,⟨(R u49 Z2597 49),(R Z7355 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3637⟩,⟨⟨Z722,Z5869,Z722,Z722⟩,⟨(R u38 Z1929 38),(R Z6918 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2884,(R (R (R Z7549 u88 88) u104 104) u116 116),Z2884,Z2884⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4794 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z987,Z6260,Z987,Z987⟩,⟨(R u44 Z2191 44),(R Z7100 u104 104),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3217,(R Z7840 u116 116),Z3217,Z3217⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z5254,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1314 u58 58),(R Z6575 u104 104),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7220 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3437⟩,⟨⟨(R u79 Z550 79),Z5497,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6793 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2673 u36 36),Z7393,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3704⟩,⟨⟨(R u79 Z753 79),(R Z6004 u104 104),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1977,(R Z6955 u88 88),Z1977,Z1977⟩,⟨(R u113 Z2955 113),Z7595,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4242⟩⟩,⟨⟨⟨Z87,Z4881,Z87,Z87⟩,⟨Z1064,(R Z6368 u88 88),Z1064,Z1064⟩,⟨(R u44 (R u12 Z2261 12) 44),Z7124,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,(R u127 Z3250 127)⟩,⟨⟨Z359,(R (R Z5320 u22 22) u86 86),Z359,Z359⟩,⟨(R Z1393 u95 95),(R Z6632 u104 104),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2514 49),Z7249,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3498⟩,⟨⟨(R u15 Z634 15),(R Z5573 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1787 u36 36),Z6835,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2775 u22 22),(R Z7491 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3774⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6064,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2038,Z6990,Z2038,Z2038⟩,⟨(R u63 Z3024 63),Z7663,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4299 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z5082 u22 22) u86 86),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R Z1180 u88 88) u95 95),Z6436,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2351,(R Z7160 u116 116),Z2351,Z2351⟩,(R u127 Z3292 127)⟩,⟨⟨Z406,(R (R Z5356 u22 22) u86 86),Z406,Z406⟩,⟨Z1467,(R Z6704 u116 116),Z1467,Z1467⟩,⟨(R u113 Z2540 113),(R Z7308 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3566⟩,⟨⟨Z692,Z5833,Z692,Z692⟩,⟨(R u38 Z1873 38),(R Z6894 u104 104),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2841 127),(R Z7520 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3861⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z6132,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2110,(R Z7031 u116 116),Z2110,Z2110⟩,⟨(R u122 Z3101 122),(R (R Z7715 u104 104) u116 116),(R u122 Z3101 122),(R u122 Z3101 122)⟩,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z974,(R Z6208 u104 104),Z974,Z974⟩,⟨(R u44 Z2151 44),(R Z7082 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3199 u58 58),(R Z7799 u104 104),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5201 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1289,Z6540,Z1289,Z1289⟩,⟨Z2386,(R Z7199 u116 116),Z2386,Z2386⟩,Z3378⟩,⟨⟨Z492,(R (R Z5412 u22 22) u86 86),Z492,Z492⟩,⟨(R u96 Z1542 96),Z6753,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2633 113),Z7360,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3644⟩,⟨⟨(R u15 Z731 15),Z5964,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1933 38),Z6930,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7562 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4798 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z998,Z6280,Z998,Z998⟩,⟨(R Z2237 u108 108),Z7105,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3223⟩,⟨⟨(R u15 Z320 15),Z5295,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,Z6588,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7228,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3456⟩,⟨⟨(R u79 Z557 79),(R Z5517 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6799 u88 88) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R Z7416 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3747⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z6019 u116 116),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2015,(R Z6968 u116 116),Z2015,Z2015⟩,⟨(R u122 Z2994 122),(R Z7616 u104 104),(R u122 Z2994 122),(R u122 Z2994 122)⟩,(R (R Z4256 u22 22) u86 86)⟩⟩,⟨⟨⟨Z113,Z4895,Z113,Z113⟩,⟨(R Z1074 u86 86),(R Z6380 u88 88),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2326,(R Z7130 u104 104),Z2326,Z2326⟩,(R u127 Z3255 127)⟩,⟨⟨Z375,(R (R Z5324 u22 22) u86 86),Z375,Z375⟩,⟨(R u12 Z1404 12),(R (R Z6644 u104 104) u116 116),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u49 Z2524 49),(R Z7269 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3517⟩,⟨⟨(R u79 Z648 79),(R Z5581 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1796 100),(R (R Z6866 u104 104) u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2801 u86 86),(R Z7499 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3800⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6076 u104 104),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z2045 38),(R Z6998 u116 116),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3049 127),(R (R Z7670 u104 104) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4304 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z5087 u22 22) u86 86),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1192,Z6452,Z1192,Z1192⟩,⟨(R u38 Z2359 38),(R Z7170 u116 116),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z5390 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1479,(R Z6717 u88 88),Z1479,Z1479⟩,⟨(R u49 Z2545 49),(R (R Z7313 u88 88) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3575⟩,⟨⟨Z697,Z5841,Z697,Z697⟩,⟨Z1886,Z6899,Z1886,Z1886⟩,⟨(R u127 Z2850 127),(R (R Z7528 u88 88) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3874⟩,⟨⟨Z940,(R Z6144 u104 104),Z940,Z940⟩,⟨Z2121,(R Z7039 u88 88),Z2121,Z2121⟩,⟨(R u63 Z3125 63),(R Z7730 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4646,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z952,Z6163,Z952,Z952⟩,⟨Z2134,(R Z7046 u104 104),Z2134,Z2134⟩,⟨(R u127 Z3151 127),Z7746,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z188 u76 76),Z5172,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1236,(R Z6468 u104 104),Z1236,Z1236⟩,⟨Z2364,Z7177,Z2364,Z2364⟩,Z3317⟩,⟨⟨(R u65 Z447 65),(R (R Z5399 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1495 u95 95),Z6731,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2573 113),Z7322,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3591⟩,⟨⟨Z714,Z5853,Z714,Z714⟩,⟨(R Z1920 u102 102),Z6907,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2866,(R (R Z7539 u88 88) u104 104),Z2866,Z2866⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4784 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,(R Z6224 u116 116),Z980,Z980⟩,⟨Z2171,(R (R Z7088 u88 88) u104 104),Z2171,Z2171⟩,⟨(R u122 Z3208 122),Z7813,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z275,(R (R Z5206 u22 22) u86 86),Z275,Z275⟩,⟨Z1296,Z6556,Z1296,Z1296⟩,⟨Z2397,(R Z7205 u88 88),Z2397,Z2397⟩,Z3399⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5417 u22 22) u86 86),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u96 Z1644 96),Z6762,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2652,(R Z7377 u104 104),Z2652,Z2652⟩,Z3682⟩,⟨⟨(R u79 Z743 79),Z5980,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1938 38),Z6944,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2935 u58 58),Z7578,(R Z2935 u58 58),(R Z2935 u58 58)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4821 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z6312,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z7111 u104 104),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z340 79),Z5307,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,Z6608,Z1375,Z1375⟩,⟨(R (R Z2502 u104 104) u108 108),Z7236,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3467⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z5562 u90 90),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R Z1736 u36 36),Z6816,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2738 113),Z7451,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3761⟩,⟨⟨(R u15 Z767 15),Z6035,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2025 u104 104),Z6976,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u122 Z3008 122),(R Z7636 u104 104),(R u122 Z3008 122),(R u122 Z3008 122)⟩,(R (R Z4286 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5059 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1135,Z6404,Z1135,Z1135⟩,⟨Z2342,(R Z7138 u104 104),Z2342,Z2342⟩,(R u63 Z3265 63)⟩,⟨⟨Z390,(R (R (R Z5336 u22 22) u86 86) u90 90),Z390,Z390⟩,⟨(R u96 Z1427 96),(R Z6663 u116 116),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2529 113),(R Z7280 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3542⟩,⟨⟨(R u79 Z660 79),Z5689,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1817,(R Z6887 u88 88),Z1817,Z1817⟩,⟨Z2806,(R Z7508 u88 88),Z2806,Z2806⟩,Z3830⟩,⟨⟨(R Z886 u22 22),Z6104,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z2095,(R Z7013 u116 116),Z2095,Z2095⟩,⟨(R u127 Z3061 127),(R Z7685 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4390 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4680,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z966,Z6184,Z966,Z966⟩,⟨(R u44 Z2138 44),(R Z7054 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3162 127),Z7755,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z213 1),Z5179,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1274,Z6496,Z1274,Z1274⟩,⟨(R u38 Z2368 38),Z7182,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3325⟩,⟨⟨Z455,(R (R Z5404 u22 22) u86 86),Z455,Z455⟩,⟨Z1500,(R Z6745 u116 116),Z1500,Z1500⟩,⟨(R u113 Z2577 113),(R Z7340 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3620⟩,⟨⟨Z718,Z5859,Z718,Z718⟩,⟨(R u38 Z1926 38),Z6911,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2878,(R Z7544 u88 88),Z2878,Z2878⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4791 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z984,Z6248,Z984,Z984⟩,⟨(R u122 Z2181 122),(R Z7093 u88 88),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u122 Z3214 122),(R (R Z7827 u104 104) u116 116),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5222 u90 90),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1305,Z6564,Z1305,Z1305⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7213 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3433⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5484,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z6776 u116 116),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R Z2670 u36 36),(R Z7385 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3697⟩,⟨⟨(R u79 Z748 79),Z5996,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1942 38),(R Z6949 u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z7586,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1046 u22 22),(R Z6352 u88 88),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2254 44),Z7118,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z5314 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1389 u95 95),Z6623,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2509 49),Z7244,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3493⟩,⟨⟨(R u15 Z622 15),(R Z5568 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,(R Z6826 u116 116),Z1765,Z1765⟩,⟨(R u113 Z2745 113),(R Z7472 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3765⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z6052,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u38 Z2032 38),(R Z6985 u104 104),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u122 (R Z3015 u90 90) 122),Z7650,(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩,(R (R Z4294 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5074 u22 22) u86 86) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z6423 u104 104),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2347,(R (R Z7155 u104 104) u116 116),Z2347,Z2347⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5348 u22 22) u86 86),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1447,(R Z6692 u116 116),Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R Z7290 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3553⟩,⟨⟨Z689,Z5825,Z689,Z689⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6891,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u127 Z2834 127),(R (R Z7515 u88 88) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3854⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z6124,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2107,(R (R Z7019 u104 104) u116 116),Z2107,Z2107⟩,⟨Z3071,Z7701,Z3071,Z3071⟩,(R Z4406 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,Z6200,Z971,Z971⟩,⟨Z2145,(R Z7065 u116 116),Z2145,Z2145⟩,⟨Z3177,(R (R Z7779 u104 104) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5195 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1285 u90 90),Z6527,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2380,Z7189,Z2380,Z2380⟩,Z3352⟩,⟨⟨(R u12 Z475 12),(R (R Z5408 u22 22) u86 86),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1519,(R Z6750 u88 88),Z1519,Z1519⟩,⟨(R u49 Z2598 49),Z7356,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3639⟩,⟨⟨Z723,Z5956,Z723,Z723⟩,⟨(R u38 Z1930 38),Z6922,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7550 u88 88) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4795 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z988,Z6264,Z988,Z988⟩,⟨Z2229,Z7101,Z2229,Z2229⟩,⟨(R u122 Z3220 122),(R Z7849 u116 116),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z300,Z5289,Z300,Z300⟩,⟨Z1341,(R Z6576 u104 104),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7224 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3451⟩,⟨⟨(R u79 Z551 79),Z5503,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6794 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,(R Z7395 u116 116),Z2700,Z2700⟩,Z3706⟩,⟨⟨(R u79 Z755 79),Z6007,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1978,(R (R Z6956 u88 88) u116 116),Z1978,Z1978⟩,⟨(R u113 Z2956 113),Z7603,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4890,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1065,(R Z6372 u88 88),Z1065,Z1065⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z7125 u116 116),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,(R u127 Z3251 127)⟩,⟨⟨Z365,(R (R Z5321 u22 22) u86 86),Z365,Z365⟩,⟨Z1394,(R Z6639 u104 104),Z1394,Z1394⟩,⟨(R u49 Z2515 49),(R Z7250 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3500⟩,⟨⟨(R u79 Z645 79),(R Z5574 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1788 u36 36),Z6837,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2781,(R Z7493 u88 88),Z2781,Z2781⟩,Z3793⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6068,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2039,Z6993,Z2039,Z2039⟩,⟨(R u63 Z3025 63),Z7665,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4300 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5084 u22 22) u86 86),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1181 u95 95),(R Z6439 u116 116),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2352,Z7161,Z2352,Z2352⟩,(R u127 Z3293 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5359 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1469,Z6713,Z1469,Z1469⟩,⟨Z2541,(R Z7309 u88 88),Z2541,Z2541⟩,Z3569⟩,⟨⟨Z693,Z5835,Z693,Z693⟩,⟨(R u38 Z1874 38),Z6895,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2846 127),(R Z7523 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3866⟩,⟨⟨Z917,Z6136,Z917,Z917⟩,⟨Z2112,Z7032,Z2112,Z2112⟩,⟨(R u122 Z3110 122),(R Z7716 u104 104),(R u122 Z3110 122),(R u122 Z3110 122)⟩,Z4454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4768 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z975,Z6211,Z975,Z975⟩,⟨Z2167,(R Z7083 u88 88),Z2167,Z2167⟩,⟨(R Z3200 u58 58),(R (R Z7800 u104 104) u116 116),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z244,(R (R Z5202 u22 22) u86 86),Z244,Z244⟩,⟨Z1290,(R Z6543 u104 104),Z1290,Z1290⟩,⟨Z2387,Z7200,Z2387,Z2387⟩,Z3392⟩,⟨⟨Z503,(R (R Z5413 u22 22) u86 86),Z503,Z503⟩,⟨(R (R Z1551 u86 86) u90 90),Z6754,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2634 113),(R Z7363 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3647⟩,⟨⟨(R u15 Z732 15),Z5968,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1934 38),(R Z6932 u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z7564 u88 88) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z4037⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4809,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,(R Z6283 u116 116),Z999,Z999⟩,⟨(R Z2238 u108 108),Z7107,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3227⟩,⟨⟨(R u79 Z328 79),Z5299,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,(R Z6592 u116 116),Z1366,Z1366⟩,⟨Z2454,Z7230,Z2454,Z2454⟩,Z3458⟩,⟨⟨(R Z562 u76 76),(R Z5518 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6803 u88 88) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),(R Z7427 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3756⟩,⟨⟨(R u15 Z760 15),(R Z6020 u116 116),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2016,Z6969,Z2016,Z2016⟩,⟨(R u122 Z2997 122),(R Z7627 u116 116),(R u122 Z2997 122),(R u122 Z2997 122)⟩,(R (R (R Z4258 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4898,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1075,(R Z6388 u88 88),Z1075,Z1075⟩,⟨Z2329,Z7131,Z2329,Z2329⟩,(R u127 Z3257 127)⟩,⟨⟨Z377,(R (R Z5325 u22 22) u86 86),Z377,Z377⟩,⟨(R u12 Z1408 12),(R Z6647 u104 104),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u113 Z2525 113),Z7270,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3519⟩,⟨⟨(R u79 Z656 79),Z5632,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1797 100),(R Z6867 u104 104),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7501 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3813⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6080,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z2046 38),Z6999,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3050 127),(R Z7671 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4306 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z5100,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1201,Z6456,Z1201,Z1201⟩,⟨Z2360,Z7173,Z2360,Z2360⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z5393 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1480,Z6719,Z1480,Z1480⟩,⟨(R u49 Z2547 49),(R Z7316 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3577⟩,⟨⟨Z702,Z5842,Z702,Z702⟩,⟨Z1897,Z6901,Z1897,Z1897⟩,⟨(R u127 Z2852 127),(R Z7529 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3875⟩,⟨⟨Z941,Z6147,Z941,Z941⟩,⟨Z2125,Z7040,Z2125,Z2125⟩,⟨(R u63 Z3126 63),(R Z7734 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4502⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4650,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z960,Z6164,Z960,Z960⟩,⟨Z2135,Z7047,Z2135,Z2135⟩,⟨(R u127 Z3152 127),(R Z7750 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z194,Z5174,Z194,Z194⟩,⟨Z1239,Z6472,Z1239,Z1239⟩,⟨(R u38 Z2365 38),Z7178,(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3318⟩,⟨⟨(R u65 Z449 65),(R (R Z5400 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1496 u95 95),(R Z6734 u88 88),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2574 113),Z7323,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3593⟩,⟨⟨Z715,Z5856,Z715,Z715⟩,⟨(R Z1922 u102 102),Z6908,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2871,(R Z7540 u88 88),Z2871,Z2871⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4785 u22 22) u86 86) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z981,Z6228,Z981,Z981⟩,⟨(R u122 Z2172 122),(R Z7089 u88 88),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 Z3209 122),(R Z7815 u116 116),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z284,(R (R Z5207 u22 22) u86 86),Z284,Z284⟩,⟨Z1299,(R Z6559 u116 116),Z1299,Z1299⟩,⟨(R Z2398 u102 102),(R (R Z7208 u88 88) u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3417⟩,⟨⟨(R Z510 u90 90),(R Z5424 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u96 Z1645 96),(R Z6765 u88 88),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2658,(R Z7379 u104 104),Z2658,Z2658⟩,Z3683⟩,⟨⟨(R u79 Z744 79),Z5984,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1939 38),(R Z6946 u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z7581 u104 104),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,(R (R Z4190 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4822 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1020 u116 116),(R Z6324 u104 104),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨(R u44 Z2248 44),Z7114,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z341 79),Z5308,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,Z6616,Z1376,Z1376⟩,⟨(R Z2503 u108 108),Z7238,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3488⟩,⟨⟨(R u12 Z586 12),(R Z5563 u90 90),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u100 Z1752 100),Z6819,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2739 113),(R Z7461 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3762⟩,⟨⟨(R u79 Z786 79),Z6036,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2027 u104 104),Z6978,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u122 Z3012 122),(R Z7645 u104 104),(R u122 Z3012 122),(R u122 Z3012 122)⟩,(R (R Z4288 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5066,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1154,Z6408,Z1154,Z1154⟩,⟨Z2343,Z7143,Z2343,Z2343⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z400 u88 88),(R (R (R Z5337 u22 22) u86 86) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1429,(R Z6664 u116 116),Z1429,Z1429⟩,⟨(R u113 Z2530 113),Z7281,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3545⟩,⟨⟨Z671,Z5694,Z671,Z671⟩,⟨(R u100 Z1848 100),Z6888,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2814 63),(R (R Z7509 u88 88) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3831⟩,⟨⟨(R Z887 u22 22),Z6108,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2096,Z7014,Z2096,Z2096⟩,⟨(R u127 Z3062 127),(R Z7690 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4394 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4686,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z967,Z6188,Z967,Z967⟩,⟨(R u44 Z2140 44),Z7057,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3164 127),Z7757,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z221 65),Z5188,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1277,Z6500,Z1277,Z1277⟩,⟨Z2371,Z7184,Z2371,Z2371⟩,Z3327⟩,⟨⟨Z459,(R (R Z5405 u22 22) u86 86),Z459,Z459⟩,⟨Z1506,Z6746,Z1506,Z1506⟩,⟨Z2594,Z7343,Z2594,Z2594⟩,Z3632⟩,⟨⟨Z719,Z5860,Z719,Z719⟩,⟨(R u38 Z1927 38),(R Z6914 u116 116),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2880,(R (R Z7546 u88 88) u104 104),Z2880,Z2880⟩,(R (R Z3986 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4792 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z985,Z6252,Z985,Z985⟩,⟨(R u122 Z2182 122),Z7097,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 Z3215 122),(R Z7828 u104 104),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5228 u90 90),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1310 u58 58),Z6571,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7215,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3434⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5490,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z6777,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R Z2671 u36 36),Z7386,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3699⟩,⟨⟨(R u79 Z750 79),Z6000,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1943 38),(R Z6951 u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2952 113),(R Z7590 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1048 u22 22),(R Z6356 u88 88),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z7120,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,(R u127 Z3248 127)⟩,⟨⟨Z353,(R (R Z5315 u22 22) u86 86),Z353,Z353⟩,⟨(R Z1390 u95 95),Z6624,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2510 49),(R Z7245 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3495⟩,⟨⟨(R u15 Z630 15),(R Z5569 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1783,Z6827,Z1783,Z1783⟩,⟨Z2753,(R Z7489 u88 88),Z2753,Z2753⟩,Z3767⟩,⟨⟨(R u79 Z793 79),Z6056,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z2033 38),Z6988,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u122 (R Z3016 u90 90) 122),(R Z7653 u104 104),(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩,(R (R Z4297 u22 22) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z5075 u22 22) u86 86),Z141,Z141⟩,⟨(R (R Z1177 u88 88) u95 95),Z6428,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2348,(R Z7156 u104 104),Z2348,Z2348⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5349 u22 22) u86 86),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1452,Z6695,Z1452,Z1452⟩,⟨(R u113 Z2536 113),(R Z7300 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3563⟩,⟨⟨Z690,Z5826,Z690,Z690⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z6892,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2837 127),(R Z7518 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3858⟩,⟨⟨(R (R Z912 u86 86) u90 90),Z6128,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z2108,(R Z7020 u104 104),Z2108,Z2108⟩,⟨(R u44 Z3091 44),(R Z7709 u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R Z4410 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4714,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,Z6204,Z972,Z972⟩,⟨(R u44 Z2147 44),Z7066,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3197,(R Z7780 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5196 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1286 u90 90),Z6536,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2381,Z7192,Z2381,Z2381⟩,Z3359⟩,⟨⟨Z478,(R (R Z5409 u22 22) u86 86),Z478,Z478⟩,⟨(R u96 Z1529 96),Z6751,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2610 49),Z7358,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3641⟩,⟨⟨(R u15 Z726 15),Z5960,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1931 38),(R Z6925 u104 104),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7555 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4796 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,(R Z6268 u104 104),Z989,Z989⟩,⟨Z2230,Z7103,Z2230,Z2230⟩,(R u122 Z3221 122)⟩,⟨⟨(R u15 Z308 15),Z5292,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,Z6580,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7225,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3452⟩,⟨⟨(R u79 Z555 79),Z5504,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6795 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),(R Z7401 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3726⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z6008,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2001,(R Z6957 u88 88),Z2001,Z2001⟩,⟨(R u113 Z2958 113),(R Z7614 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4250⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4891,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1070 u86 86),(R (R Z6375 u88 88) u104 104),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2295,Z7126,Z2295,Z2295⟩,(R u127 Z3253 127)⟩,⟨⟨Z369,(R (R Z5322 u22 22) u86 86),Z369,Z369⟩,⟨(R u12 Z1397 12),(R Z6640 u104 104),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u49 Z2516 49),(R Z7254 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3501⟩,⟨⟨(R u79 Z646 79),(R Z5577 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1789 u36 36),(R Z6841 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2790,(R (R Z7494 u88 88) u104 104),Z2790,Z2790⟩,Z3794⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6072,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2040,(R Z6994 u104 104),Z2040,Z2040⟩,⟨(R u63 Z3037 63),(R Z7667 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4302 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5085 u22 22) u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1188,(R Z6440 u116 116),Z1188,Z1188⟩,⟨(R u38 Z2357 38),(R Z7167 u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5360 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1470,Z6714,Z1470,Z1470⟩,⟨(R u49 Z2542 49),(R Z7310 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3572⟩,⟨⟨Z694,Z5838,Z694,Z694⟩,⟨(R u38 Z1879 38),Z6897,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2847 127),(R (R Z7524 u88 88) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3868⟩,⟨⟨Z922,Z6140,Z922,Z922⟩,⟨Z2113,(R Z7034 u116 116),Z2113,Z2113⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7727 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4777,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,Z6212,Z976,Z976⟩,⟨(R u122 Z2168 122),(R Z7084 u88 88),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3201,(R Z7801 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z247,(R (R Z5203 u22 22) u86 86),Z247,Z247⟩,⟨Z1291,(R Z6544 u104 104),Z1291,Z1291⟩,⟨Z2390,(R Z7202 u88 88),Z2390,Z2390⟩,Z3393⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5414 u22 22) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6755,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R Z7370 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3649⟩,⟨⟨(R u15 Z734 15),Z5972,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1935 38),Z6936,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z7567,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4810,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,(R Z6284 u116 116),Z1004,Z1004⟩,⟨(R Z2240 u108 108),Z7108,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z331 79),Z5300,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,Z6596,Z1369,Z1369⟩,⟨(R u44 Z2465 44),(R Z7231 u104 104),(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3460⟩,⟨⟨(R u12 Z579 12),(R Z5559 u90 90),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6804 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),Z7445,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3758⟩,⟨⟨(R u15 Z762 15),Z6024,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2019,Z6972,Z2019,Z2019⟩,⟨(R u122 Z3002 122),Z7628,(R u122 Z3002 122),(R u122 Z3002 122)⟩,(R (R Z4262 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4899,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,(R (R Z6391 u88 88) u116 116),Z1129,Z1129⟩,⟨Z2330,Z7133,Z2330,Z2330⟩,(R u127 Z3258 127)⟩,⟨⟨Z378,(R (R Z5326 u22 22) u86 86),Z378,Z378⟩,⟨(R u12 Z1410 12),(R Z6648 u104 104),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u113 Z2526 113),(R Z7274 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3521⟩,⟨⟨(R u79 Z657 79),Z5634,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1798 100),(R Z6881 u116 116),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7502 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6088,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2050,(R Z7002 u104 104),Z2050,Z2050⟩,⟨(R u127 Z3051 127),Z7674,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4308 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z5112 u90 90),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R Z1203 u22 22) u32 32),Z6460,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2361,(R Z7174 u88 88),Z2361,Z2361⟩,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5394 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1481,Z6720,Z1481,Z1481⟩,⟨(R u49 Z2548 49),(R (R Z7317 u88 88) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3578⟩,⟨⟨Z705,Z5843,Z705,Z705⟩,⟨Z1911,(R Z6903 u88 88),Z1911,Z1911⟩,⟨Z2855,(R Z7531 u88 88),Z2855,Z2855⟩,Z3876⟩,⟨⟨Z948,Z6155,Z948,Z948⟩,⟨Z2130,Z7042,Z2130,Z2130⟩,⟨(R u63 Z3127 63),(R Z7741 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4658,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z964,Z6172,Z964,Z964⟩,⟨Z2136,(R Z7050 u116 116),Z2136,Z2136⟩,⟨(R u127 Z3153 127),(R (R Z7751 u104 104) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z200 1),Z5175,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1259,(R Z6483 u116 116),Z1259,Z1259⟩,⟨(R u38 Z2366 38),Z7180,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3320⟩,⟨⟨(R u65 Z450 65),(R (R Z5401 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1497 u95 95),Z6736,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z7329 u116 116),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3596⟩,⟨⟨Z716,Z5857,Z716,Z716⟩,⟨Z1923,Z6909,Z1923,Z1923⟩,⟨Z2872,(R Z7542 u88 88),Z2872,Z2872⟩,Z3884⟩⟩,⟨⟨⟨Z35,(R (R Z4786 u22 22) u86 86),Z35,Z35⟩,⟨Z982,(R Z6240 u88 88),Z982,Z982⟩,⟨(R u122 Z2179 122),(R Z7091 u88 88),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z3210 122),(R (R Z7820 u104 104) u116 116),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R Z294 u86 86),Z5218,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1300,(R Z6560 u116 116),Z1300,Z1300⟩,⟨(R Z2400 u102 102),(R Z7211 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3420⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5427 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z6766,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2665,(R (R Z7380 u104 104) u116 116),Z2665,Z2665⟩,Z3684⟩,⟨⟨(R u79 Z746 79),Z5988,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1940 38),(R Z6947 u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7582,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,(R (R Z4192 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4823 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z6336,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z7115 u116 116),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z343 79),Z5310,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,(R Z6619 u116 116),Z1382,Z1382⟩,⟨(R Z2504 u104 104),Z7240,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3489⟩,⟨⟨Z618,(R Z5566 u90 90),Z618,Z618⟩,⟨(R u100 Z1753 100),Z6821,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2743 113),Z7466,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3763⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z6040,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z2028 u104 104),(R Z6979 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u122 (R Z3013 u90 90) 122),Z7646,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩,(R (R Z4290 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5069,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1168,Z6412,Z1168,Z1168⟩,⟨Z2344,Z7150,Z2344,Z2344⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z401 u104 104),(R (R (R Z5338 u22 22) u86 86) u90 90),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u96 Z1438 96),Z6667,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u113 Z2531 113),(R Z7287 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3546⟩,⟨⟨Z680,Z5819,Z680,Z680⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z6889,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u63 Z2815 63),(R Z7510 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3832⟩,⟨⟨Z888,(R Z6116 u88 88),Z888,Z888⟩,⟨Z2104,(R Z7016 u104 104),Z2104,Z2104⟩,⟨(R u127 Z3063 127),(R Z7694 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4398 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4694,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,Z6192,Z969,Z969⟩,⟨Z2141,Z7058,Z2141,Z2141⟩,⟨(R u127 Z3165 127),Z7764,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z5193 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1282 u90 90),Z6519,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2375,(R Z7185 u116 116),Z2375,Z2375⟩,Z3345⟩,⟨⟨(R u12 Z471 12),(R (R Z5406 u22 22) u86 86),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1507,Z6748,Z1507,Z1507⟩,⟨(R u49 Z2595 49),Z7354,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3633⟩,⟨⟨Z720,Z5864,Z720,Z720⟩,⟨(R u38 Z1928 38),Z6915,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2883,(R (R Z7548 u88 88) u104 104),Z2883,Z2883⟩,(R (R Z3988 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4793 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,Z6256,Z986,Z986⟩,⟨(R Z2184 u108 108),Z7099,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u122 Z3216 122),(R (R Z7830 u104 104) u116 116),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5231 u90 90),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1311 u58 58),Z6572,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7216,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3436⟩,⟨⟨(R u15 Z531 15),Z5495,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z6790 u116 116),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R Z2672 u36 36),(R Z7392 u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3703⟩,⟨⟨(R u79 Z751 79),(R Z6003 u104 104),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1944 38),(R (R Z6952 u88 88) u104 104),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2953 113),(R Z7594 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4238⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1063,(R Z6364 u88 88),Z1063,Z1063⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z7121 u104 104),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,(R u127 Z3249 127)⟩,⟨⟨Z356,(R (R Z5319 u22 22) u86 86),Z356,Z356⟩,⟨(R Z1392 u95 95),(R Z6631 u104 104),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2511 49),Z7246,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3496⟩,⟨⟨(R u15 Z632 15),(R Z5572 u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1786 u36 36),(R Z6832 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u38 Z2767 38),(R Z7490 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3773⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z6060,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u38 Z2034 38),(R Z6989 u116 116),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u122 (R Z3017 u90 90) 122),(R Z7660 u104 104),(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩,(R (R Z4298 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z5081 u22 22) u86 86),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z1179 u88 88) u95 95),Z6435,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u38 Z2350 38),Z7159,(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5350 u22 22) u86 86),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1466,Z6696,Z1466,Z1466⟩,⟨(R u113 Z2538 113),(R Z7307 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3564⟩,⟨⟨Z691,Z5832,Z691,Z691⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z6893,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2840 127),(R (R Z7519 u88 88) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3860⟩,⟨⟨(R Z914 u90 90),Z6131,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2109,Z7025,Z2109,Z2109⟩,⟨(R Z3093 u58 58),(R Z7714 u104 104),(R Z3093 u58 58),(R Z3093 u58 58)⟩,(R Z4418 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4752 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,(R Z6207 u104 104),Z973,Z973⟩,⟨(R u44 Z2149 44),(R Z7075 u104 104),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z3198 u58 58),(R Z7794 u116 116),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5200 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1287,Z6539,Z1287,Z1287⟩,⟨Z2384,(R Z7195 u104 104),Z2384,Z2384⟩,Z3372⟩,⟨⟨Z484,(R (R Z5410 u22 22) u86 86),Z484,Z484⟩,⟨(R u96 Z1530 96),Z6752,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2632 113),(R Z7359 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3642⟩,⟨⟨(R u15 Z730 15),Z5963,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1932 38),(R Z6929 u116 116),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z7561 u88 88) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4797 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z990,Z6272,Z990,Z990⟩,⟨(R Z2236 u108 108),(R Z7104 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u122 Z3222 122)⟩,⟨⟨(R u15 Z309 15),Z5294,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1362,Z6587,Z1362,Z1362⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7227,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3454⟩,⟨⟨(R u79 Z556 79),Z5506,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6796 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),Z7412,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3730⟩,⟨⟨Z758,Z6016,Z758,Z758⟩,⟨Z2002,Z6961,Z2002,Z2002⟩,⟨(R u122 Z2992 122),(R (R Z7615 u104 104) u116 116),(R u122 Z2992 122),(R u122 Z2992 122)⟩,(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4892,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1072 u86 86),(R (R Z6376 u88 88) u104 104),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2300,Z7129,Z2300,Z2300⟩,(R u127 Z3254 127)⟩,⟨⟨Z372,(R (R Z5323 u22 22) u86 86),Z372,Z372⟩,⟨Z1398,(R (R Z6643 u104 104) u116 116),Z1398,Z1398⟩,⟨(R u49 Z2518 49),Z7255,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3505⟩,⟨⟨(R u79 Z647 79),(R Z5578 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1791,(R Z6845 u116 116),Z1791,Z1791⟩,⟨(R Z2800 u102 102),(R (R Z7498 u88 88) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3799⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6075 u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z2044 38),Z6997,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3045 127),(R Z7669 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4303 u22 22) u86 86)⟩⟩,⟨⟨⟨Z173,(R (R Z5086 u22 22) u86 86),Z173,Z173⟩,⟨Z1189,Z6444,Z1189,Z1189⟩,⟨Z2358,Z7168,Z2358,Z2358⟩,(R u127 Z3295 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5361 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1478,Z6715,Z1478,Z1478⟩,⟨(R u49 Z2544 49),(R Z7312 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3574⟩,⟨⟨Z695,Z5839,Z695,Z695⟩,⟨Z1885,(R Z6898 u116 116),Z1885,Z1885⟩,⟨(R u127 Z2849 127),(R Z7527 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3873⟩,⟨⟨Z939,(R Z6143 u104 104),Z939,Z939⟩,⟨Z2116,Z7037,Z2116,Z2116⟩,⟨Z3124,Z7728,Z3124,Z3124⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4780,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z977,Z6220,Z977,Z977⟩,⟨Z2169,(R Z7085 u88 88),Z2169,Z2169⟩,⟨(R Z3202 u58 58),Z7806,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z5204 u22 22) u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1293,Z6548,Z1293,Z1293⟩,⟨(R Z2395 u102 102),(R Z7203 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3395⟩,⟨⟨(R Z507 u76 76),(R (R Z5415 u22 22) u86 86),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6757 u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),(R Z7374 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3661⟩,⟨⟨(R u15 Z741 15),(R Z5975 u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1936 38),(R Z6939 u104 104),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2912,(R Z7571 u104 104),Z2912,Z2912⟩,Z4039⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4811,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1010,Z6288,Z1010,Z1010⟩,⟨Z2241,Z7109,Z2241,Z2241⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z334 79),Z5301,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1370,(R Z6603 u104 104),Z1370,Z1370⟩,⟨Z2478,Z7234,Z2478,Z2478⟩,Z3463⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z5560 u90 90),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6811 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R Z7446 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3759⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z6031,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2022,Z6974,Z2022,Z2022⟩,⟨(R u122 Z3003 122),(R Z7630 u116 116),(R u122 Z3003 122),(R u122 Z3003 122)⟩,(R (R Z4266 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4901,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1130,(R (R Z6392 u88 88) u116 116),Z1130,Z1130⟩,⟨Z2338,(R Z7134 u116 116),Z2338,Z2338⟩,(R u127 Z3260 127)⟩,⟨⟨Z379,(R (R (R Z5333 u22 22) u86 86) u90 90),Z379,Z379⟩,⟨(R u12 Z1414 12),Z6659,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u113 Z2527 113),(R (R Z7275 u104 104) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3525⟩,⟨⟨(R u79 Z658 79),Z5639,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1799 100),Z6884,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7505 u88 88) u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3826⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6092 u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2083,(R Z7009 u104 104),Z2083,Z2083⟩,⟨(R u127 Z3056 127),Z7676,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4310 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5120,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1204 u22 22) u32 32),Z6464,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R u38 Z2362 38),Z7175,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5395 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1482,(R Z6728 u116 116),Z1482,Z1482⟩,⟨(R u49 Z2551 49),(R Z7318 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3579⟩,⟨⟨Z708,Z5847,Z708,Z708⟩,⟨(R Z1918 u102 102),Z6905,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,(R (R Z7532 u88 88) u104 104),Z2859,Z2859⟩,Z3878⟩,⟨⟨Z949,Z6156,Z949,Z949⟩,⟨Z2131,Z7043,Z2131,Z2131⟩,⟨(R u63 Z3128 63),Z7744,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4634⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24255 ok24255)
