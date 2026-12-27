import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s33713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 108863597101106) (lf 57349)) (node (lf 57727649128487) (lf 837761893560287256) (lf 57727649128487) (lf 57727649128487)) (node (lf 981897982089117834) (lf 1080980466318344244) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727597867061) (lf 945837295004172300) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11342520453) (lf 119859854393372) (lf 134154378182736) (lf 11342520453)) (node (lf 1071961176664227982) (lf 927833887449874460) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 8855392031758801862734) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315707) (lf 11141283878) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 1135020368882270286) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558581) (lf 6862972514117985091624) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398294557) (lf 891817740586237988) (lf 51133398294557) (lf 51133398294557)) (node (lf 3162371) (lf 16375775348) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 819734300642934800) (lf 1319063) (lf 1319063)) (node (lf 516155) (lf 1116988373152989230) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 16375513183) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 7453376409769309945894) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3359103) (lf 7453376419664914595896) (lf 1597579)) (node (lf 92919941079177) (lf 1135002771930857496) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523139655) (lf 8855364996966898057270) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135043461982863572) (lf 828739301008605196) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1155085) (lf 927837191689322542) (lf 1155085) (lf 1155085)) (node (lf 32439284441139) (lf 1116988373152940060) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206611) (lf 9298140915524447191126) (lf 134705007206611) (lf 134705007206611)) (node (lf 141304224719069) (lf 846774596413128754) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14228299908) (lf 756683904919994384) (lf 14228299908) (lf 14228299908)) (node (lf 35737953443865) (lf 7084369471799921393704) (lf 35737953443865) (lf 35737953443865)) (node (lf 17248788689) (lf 12818645040) (lf 17248788689) (lf 17248788689)) (node (lf 3522833) (lf 6936777502612443775012) (lf 3522833) (lf 3522833))) (node (node (lf 12953329809) (lf 9297978747454954586128) (lf 12953329809) (lf 12953329809)) (node (lf 869299194305118368) (lf 9297996778346138517550) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15772246187) (lf 6125057697579801018376) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 111062083518506) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 954870333050617872) (lf 114361826410556) (lf 11074117765)) (node (lf 15772016811) (lf 954865381221548056) (lf 15772016811) (lf 15772016811)) (node (lf 1071970524325265550) (lf 9298023806540972556346) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577781943) (lf 7453367388276404027404) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 113262784528436) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864371) (lf 1116992771199516700) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839151175) (lf 105012756086796) (lf 5839151175) (lf 5839151175)) (node (lf 1007711) (lf 909830488754569276) (lf 1007711) (lf 1007711))) (node (node (lf 10330428900450345598984) (lf 819734300642738192) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550665770) (lf 7896071247040891846696) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990885) (lf 105015977771068) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 882795693897973796) (lf 3178789) (lf 3178789))) (node (node (lf 10773348927598900822020) (lf 7896134284241535614992) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14295801989) (lf 9298122879135705120814) (lf 14295801989) (lf 14295801989)) (node (lf 1974385) (lf 882780298319101960) (lf 1974385) (lf 1974385)) (node (lf 3195219) (lf 1098979471933243440) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208417415) (lf 116561319460888) (lf 111063962566726) (lf 11208417415)) (node (lf 12617810060) (lf 1117009263874179096) (lf 12617810060) (lf 12617810060)) (node (lf 50033618231379) (lf 7896161332227578953792) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153058410315284664) (lf 801730903557947428) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 82209907429028706310520840) (lf 954870335869190202) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 93696104730989123407855638) (lf 1135012667535654940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072629275) (lf 107762072412228) (lf 67626072629275) (lf 67626072629275)) (node (lf 8658067577) (lf 990902978628780106) (lf 8658067577) (lf 8658067577))) (node (node (lf 10478164998020239958042) (lf 7822176171160722800656) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 35738222026805) (lf 8855401018067335692328) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258149) (lf 13557555274) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 7231889380094826070054) (lf 3359023) (lf 3359023))) (node (node (lf 127005875314855) (lf 9150666003643397701648) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027382981) (lf 1080966172666970164) (lf 14027382981) (lf 14027382981)) (node (lf 7852679251) (lf 936823496263729160) (lf 7852679251) (lf 7852679251)) (node (lf 3309923) (lf 114356189265968) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 155655) (lf 3449251) (lf 11946229810) (lf 155655)) (node (lf 31339370061861) (lf 963862685005709336) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436432453) (lf 1080981565829988404) (lf 5436432453) (lf 5436432453)) (node (lf 112434676557187077582389300) (lf 6125057699778824273932) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 2885787659) (lf 783718705078321192) (lf 134155183489116) (lf 2885787659)) (node (lf 62125695688745) (lf 1080956277062172700) (lf 62125695688745) (lf 62125695688745)) (node (lf 1744981) (lf 9298122896727891165262) (lf 1744981) (lf 1744981)) (node (lf 9298289549712696230074) (lf 1098971777499824170) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161191059) (lf 1080980471888609364) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558569) (lf 8043564134837543878696) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369941) (lf 105014367158308) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 7231871364596804927524) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 954842291477315600) (lf 1269903) (lf 1269903)) (node (lf 1564859) (lf 7822239238048180518958) (lf 1564859) (lf 1564859)) (node (lf 62129454227497) (lf 76974940848136) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375425) (lf 936839988938145830) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3473791) (lf 936849884542795832) (lf 1089541)) (node (lf 101166412513444) (lf 113254932578328) (lf 101166412513444) (lf 101166412513444)) (node (lf 100949364644899552838074382) (lf 8855401025763917086774) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023543) (lf 945832893065068556) (lf 2023543) (lf 2023543))) (node (node (lf 79174300680324) (lf 963865988708352046) (lf 79174300680324) (lf 79174300680324)) (node (lf 92487031319405306755432466) (lf 105557411659804) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704470319253) (lf 9150666044325327929434) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153060609606975708) (lf 945853788215459890) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5838921751) (lf 837748699420622864) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719529) (lf 8855256902879259574312) (lf 106115288719529) (lf 106115288719529)) (node (lf 14765654176) (lf 134148203995184) (lf 14765654176) (lf 14765654176)) (node (lf 3375389) (lf 7231952429390097743908) (lf 3375389) (lf 3375389))) (node (node (lf 319523) (lf 8043618164838932889616) (lf 319523) (lf 319523)) (node (lf 1153027620231119008) (lf 8043645202929371578414) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584210991) (lf 7674584199774221926408) (lf 7584210991) (lf 7584210991)) (node (lf 3342663) (lf 134151828045866) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 1116999919636250640) (lf 12617318460) (lf 13221798021)) (node (lf 102816082649227) (lf 954868679756480536) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434513) (lf 9298113878533520130106) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528440393833) (lf 7674755338759085572108) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7600842263877932630150) (lf 136347495456820) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 954865381221548060) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211594469526) (lf 12818939916) (lf 118211594469526) (lf 118211594469526)) (node (lf 2105595) (lf 1098981673104474172) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 954842291477118992) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648923) (lf 9298023796645367906344) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 990899676537126980) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 7748542328248197529636) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 7896161305839299887120) (lf 1368103) (lf 1368103)) (node (lf 12027736550504854511682) (lf 9298239972726016966702) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13577380161132323209264) (lf 1098953083654111240) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3424599) (lf 103361072824368) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 131954482479128) (lf 115462277578826) (lf 1122313)) (node (lf 61026184060971) (lf 1117010363385823256) (lf 61026184060971) (lf 61026184060971)) (node (lf 102158438020455122562727954) (lf 9298113881832055013440) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2056315) (lf 891802896105521188) (lf 2056315) (lf 2056315))) (node (node (lf 79724190736521) (lf 1135014320964337722) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669491) (lf 963886874261880860) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 115461539922002) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034753) (lf 945870280889876560) (lf 8658034753) (lf 8658034753))) (node (node (lf 270363) (lf 9150341744470226436112) (lf 270363) (lf 270363)) (node (lf 68723570860085) (lf 9150566937645734903848) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 114362027933776) (lf 16443547845) (lf 16443547845)) (node (lf 3162419) (lf 91266444820518) (lf 3162419) (lf 3162419))) (node (node (lf 6715398561535624495238) (lf 95660598853656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13960265924) (lf 954868679756480564) (lf 13960265924) (lf 13960265924)) (node (lf 16577896691) (lf 9127657480) (lf 16577896691) (lf 16577896691)) (node (lf 3260777) (lf 14764703792) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 846777891995222072) (lf 1204357)) (node (lf 57728185999397) (lf 1134999473395925016) (lf 57728185999397) (lf 57728185999397)) (node (lf 6241738765) (lf 1135026961187029044) (lf 6241738765) (lf 6241738765)) (node (lf 136905641320661) (lf 7674584201973245181964) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11476770955) (lf 1116999921246863400) (lf 11476770955) (lf 11476770955)) (node (lf 35737416572945) (lf 819750793317302300) (lf 35737416572945) (lf 35737416572945)) (node (lf 51132995625029) (lf 9298276019115222040654) (lf 51132995625029) (lf 51132995625029)) (node (lf 14020102025499227619388) (lf 107762072191024) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14161240211) (lf 1080981571400237142) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136297) (lf 819747494782468136) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853205) (lf 860288695306485802) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 93469494558756) (lf 3211529) (lf 3211529))) (node (node (lf 855771900466610318) (lf 1116971880478572560) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 35738222010417) (lf 9150404811357684154414) (lf 35738222010417) (lf 35738222010417)) (node (lf 13282196226605860044840) (lf 801722106659618824) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3506497) (lf 120957419880486) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 107212047581200) (lf 120958627840056) (lf 2483134469)) (node (lf 101166412497032) (lf 131948911951896) (lf 101166412497032) (lf 101166412497032)) (node (lf 131405666967751) (lf 9298239977124063477814) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986667575) (lf 6936804511016068513804) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301723147) (lf 1080959579020197934) (lf 5301723147) (lf 5301723147)) (node (lf 133603213598867) (lf 119852807651356) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470204565) (lf 1564767) (lf 134704470204565) (lf 134704470204565)) (node (lf 1139548161054572732) (lf 846777894948012088) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14429642887) (lf 963849490866044944) (lf 14429642887) (lf 14429642887)) (node (lf 105565532897448) (lf 7822257249148155150376) (lf 105565532897448) (lf 105565532897448)) (node (lf 843877) (lf 936846585403932722) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 9002839860469435924516) (lf 3490077) (lf 3490077))) (node (node (lf 1368227) (lf 7600923328666862616592) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 7822347324439237607470) (lf 680003) (lf 680003)) (node (lf 16175194319) (lf 6936723444023752441864) (lf 16175194319) (lf 16175194319)) (node (lf 3490125) (lf 11945787440) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4764803079) (lf 13086457880) (lf 111063828348996) (lf 4764803079)) (node (lf 11476967565) (lf 1116998268757737496) (lf 11476967565) (lf 11476967565)) (node (lf 16174948559) (lf 9150666026733141884986) (lf 16174948559) (lf 16174948559)) (node (lf 8121131065) (lf 9002956940865608237068) (lf 8121131065) (lf 8121131065))) (node (node (lf 26939175837705) (lf 927848737836482614) (lf 26939175837705) (lf 26939175837705)) (node (lf 11363464596172608782372) (lf 1116994970222805020) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8120885333) (lf 91269397995558) (lf 8120885333) (lf 8120885333)) (node (lf 2056439) (lf 990899680093896772) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 1116971880478375952) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 9150512894450206359592) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 13154115652) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 936838889426518052) (lf 3227943) (lf 3227943))) (node (node (lf 30239724199943) (lf 9298113855443775946768) (lf 30239724199943) (lf 30239724199943)) (node (lf 98531217821735768159698950) (lf 954863182198259764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13577380161131920359472) (lf 7231952413996934955016) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3359067) (lf 936856480001851440) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740061028098481635332) (lf 107213658325020) (lf 134153975529546) (lf 9740061028098481635332)) (node (lf 91277957943849737030778894) (lf 1135026961187029016) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 118211795902611) (lf 9298122889031309770816) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389615675) (lf 990882087907852324) (lf 8389615675) (lf 8389615675))) (node (node (lf 114909770817677) (lf 1080969474624847936) (lf 114909770817677) (lf 114909770817677)) (node (lf 100617327796375) (lf 981902372551442460) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855771) (lf 9932963935) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105597) (lf 990907376675291218) (lf 2105597) (lf 2105597))) (node (node (lf 221207) (lf 6862972500923845558288) (lf 221207) (lf 221207)) (node (lf 68723839311901) (lf 9298275998224501112872) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 115455701016658) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 828753597881057318) (lf 3506485) (lf 3506485))) (node (node (lf 8486322024707295297670) (lf 105557411463192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13960249480) (lf 1116998268757737524) (lf 13960249480) (lf 13960249480)) (node (lf 16577880275) (lf 747678911399510028) (lf 16577880275) (lf 16577880275)) (node (lf 3375473) (lf 6936804531906789441586) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 7748515317645549535288) (lf 1204359)) (node (lf 57727649128457) (lf 864786790262095896) (lf 57727649128457) (lf 57727649128457)) (node (lf 6241689613) (lf 7822284278442500816950) (lf 6241689613) (lf 6241689613)) (node (lf 136905641205973) (lf 7305658327697637818380) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11476885643) (lf 878301994572759086) (lf 11476885643) (lf 11476885643)) (node (lf 11215908654132681310224) (lf 954858784151683100) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 7852499029) (lf 9150666041026793046100) (lf 7852499029) (lf 7852499029)) (node (lf 14020102025498824769596) (lf 9932963888) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 116558232961156) (lf 1117012567442522202) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524816023605) (lf 963862685005807656) (lf 66524816023605) (lf 66524816023605)) (node (lf 138553297944788) (lf 108864469516336) (lf 138553297944788) (lf 138553297944788)) (node (lf 3375377) (lf 90166933192740) (lf 3375377) (lf 3375377))) (node (node (lf 4362346525) (lf 7896026197850478526480) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268288176160) (lf 7896044228741662457902) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943819) (lf 936830095480979464) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 11408900138) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 878301992559493136) (lf 8117459208518689669180) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 954863182198259736) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071971074416656582) (lf 7896071256936496496698) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16712130743) (lf 828739304229896204) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956871) (lf 107214597963828) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376418857106) (lf 864791188308672540) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098995421161226388) (lf 74773770788872) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1056879) (lf 101165002719288) (lf 1056879) (lf 1056879))) (node (node (lf 1677910025) (lf 1134986279256260624) (lf 1677910025) (lf 1677910025)) (node (lf 1116998273120780456) (lf 9150422822457658785832) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942183) (lf 891817741928415288) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 7305793448880598712356) (lf 3440927) (lf 3440927))) (node (node (lf 10773132748219717271556) (lf 8855301925681393827856) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1728707) (lf 8855392014166615818286) (lf 1728707) (lf 1728707)) (node (lf 16040911055) (lf 93467615510536) (lf 16040911055) (lf 16040911055)) (node (lf 3490127) (lf 936849882931986480) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208302727) (lf 107214866432024) (lf 9002956971651933814852) (lf 11208302727)) (node (lf 12617859236) (lf 1117005965339246616) (lf 12617859236) (lf 12617859236)) (node (lf 1974481) (lf 7896134310629814681664) (lf 1974481) (lf 1974481)) (node (lf 136905775554745) (lf 134149814779916) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 44533509398537) (lf 1080971125167358006) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 963875879145439260) (lf 1499191) (lf 1499191)) (node (lf 189124053745748) (lf 105015307042866) (lf 189124053745748) (lf 189124053745748)) (node (lf 2023615) (lf 945864783331737670) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569883) (lf 6715371526736136437776) (lf 51131384569883) (lf 51131384569883)) (node (lf 9224227824150620029082) (lf 8855392010868080934952) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 108864469794886) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 9002956954059747770404) (lf 3162411) (lf 3162411))) (node (node (lf 100617059377319) (lf 9298122862643030704144) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503909063) (lf 864793387331960884) (lf 15503909063) (lf 15503909063)) (node (lf 140753663541456) (lf 103363220307976) (lf 140753663541456) (lf 140753663541456)) (node (lf 3539291) (lf 13153894448) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9731907719) (lf 107215269134364) (lf 120960238452816) (lf 9731907719)) (node (lf 131403384938639) (lf 783718697226534940) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361377491) (lf 9150666030031676768320) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599019) (lf 91269397610534) (lf 16980599019) (lf 16980599019))) (node (node (lf 936836693155233932) (lf 954876383787122766) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651925142) (lf 1135039055815114780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020867820241050) (lf 860280998322323492) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17249018049) (lf 14765162588) (lf 17249018049) (lf 17249018049))) (node (node (lf 778263) (lf 8043564121643404345360) (lf 778263) (lf 778263)) (node (lf 16980091067) (lf 927837185984856110) (lf 16980091067) (lf 16980091067)) (node (lf 16040911047) (lf 14764728412) (lf 16040911047) (lf 16040911047)) (node (lf 3473719) (lf 103365233573926) (lf 3473719) (lf 3473719))) (node (node (lf 22542605918217) (lf 136347495137304) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107521035) (lf 1080977167783411764) (lf 6107521035) (lf 6107521035)) (node (lf 16309182643) (lf 882786900220870668) (lf 16309182643) (lf 16309182643)) (node (lf 3482023) (lf 8117414167024857743410) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 7748569357542543196210) (lf 155653)) (node (lf 31338833174537) (lf 864783491727163416) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053955576127045770) (lf 1117009263874179124) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528306044981) (lf 990873291277959180) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 11342585993) (lf 131954482479132) (lf 14093713490) (lf 11342585993)) (node (lf 8781505959233624260750) (lf 954855485616750620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 9150539936938691559502) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846250203) (lf 801734202092830762) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659219) (lf 963886881576763476) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 7084333443002902364200) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369947) (lf 936853736860024868) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 747687701318516772) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 837748699420852240) (lf 1319055) (lf 1319055)) (node (lf 516151) (lf 1135002771930906670) (lf 516151) (lf 516151)) (node (lf 1108016365720617126) (lf 7231754255613330292744) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440955) (lf 909818391173873702) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3383707) (lf 108863999754296) (lf 1335443)) (node (lf 101716168335497) (lf 100059182432280) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465414) (lf 9298086854736732602422) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1117027414004498644) (lf 882782497342357516) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1946296333) (lf 927848737299611694) (lf 1946296333) (lf 1946296333)) (node (lf 30240126951443) (lf 1135002771930857500) (lf 30240126951443) (lf 30240126951443)) (node (lf 121510330785941) (lf 9150666042126304673878) (lf 121510330785941) (lf 121510330785941)) (node (lf 141304224719037) (lf 882803393432158258) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1237015) (lf 783705503086870544) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 7600878305864728363048) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832771233) (lf 1564720) (lf 14832771233) (lf 14832771233)) (node (lf 3375385) (lf 7674647265562168016932) (lf 3375385) (lf 3375385))) (node (node (lf 1319057) (lf 7084387473004291375120) (lf 1319057) (lf 1319057)) (node (lf 1153027620231151800) (lf 7600923345159537033262) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1126030764498567338) (lf 738665108900970504) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3211591) (lf 114360618450986) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 963877532305375248) (lf 9002947960054632546364) (lf 13221601413)) (node (lf 12550758539) (lf 1080966172666970136) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 9298086856935755857978) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 107761535320076) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 116561319460916) (lf 11745222791) (lf 11745222791)) (node (lf 33538661834789) (lf 1135007169977434140) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038389123694614) (lf 860288693293219852) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974959) (lf 990895282047385660) (lf 974959) (lf 974959))) (node (node (lf 1269787) (lf 837748699420655632) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 8043645199630836695080) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 1098983325056270396) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 107763145932836) (lf 3195173) (lf 3195173))) (node (node (lf 11342749829) (lf 8043708236831480463376) (lf 11342749829) (lf 11342749829)) (node (lf 1026937276495052932) (lf 8855419035764380090414) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129856913457) (lf 936823494652854280) (lf 62129856913457) (lf 62129856913457)) (node (lf 3277139) (lf 882808885621522480) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355901063) (lf 117658683621400) (lf 9002920943954426413126) (lf 13355901063)) (node (lf 1433647) (lf 1135023662652096536) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222141603906) (lf 8043735284817523802176) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905708437688) (lf 828752501322219556) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 82209907429036952849072140) (lf 963877535123947578) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93696104730989123407757334) (lf 954876376337989660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104575551798932480008470554) (lf 108864470155334) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658067569) (lf 111060607369290) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280076) (lf 7895963147455695224848) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 9150548923247225389096) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 13556768842) (lf 7852564549) (lf 7852564549)) (node (lf 3506479) (lf 828753594659766310) (lf 3506479) (lf 3506479))) (node (node (lf 127004935774343) (lf 9298239956233342550032) (lf 127004935774343) (lf 127004935774343)) (node (lf 13356277897) (lf 1116994970222805044) (lf 13356277897) (lf 13356277897)) (node (lf 7852679219) (lf 114358336749576) (lf 7852679219) (lf 7852679219)) (node (lf 3342691) (lf 13959299120) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 134152364916786) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 981877083783626776) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436432397) (lf 1117010363385823284) (lf 5436432397) (lf 5436432397)) (node (lf 112434528969722038816768052) (lf 6789140486433576091660) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5033517067) (lf 864783498371137576) (lf 16375513192) (lf 5033517067)) (node (lf 35737416622097) (lf 1116985074618007580) (lf 35737416622097) (lf 35737416622097)) (node (lf 6241820755) (lf 9298140911126400680014) (lf 6241820755) (lf 6241820755)) (node (lf 2072701) (lf 97866467393584) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 1117009268907638868) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 8855220874082240544808) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820701) (lf 12819136548) (lf 6241820701) (lf 6241820701)) (node (lf 3326211) (lf 7453232293481722200100) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 963849490866274320) (lf 1237135) (lf 1237135)) (node (lf 1564855) (lf 7896026214343152943150) (lf 1564855) (lf 1564855)) (node (lf 66528037642281) (lf 738671711876317192) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408193) (lf 114360350015526) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3506559) (lf 114361557975096) (lf 872488965)) (node (lf 92919873962120) (lf 116553870114840) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912858300615) (lf 8855419040162426601526) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147479) (lf 990868890009862156) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171471) (lf 963877534318641198) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 113254932578332) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007206597) (lf 9298239996915272777818) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153060609606975676) (lf 97866467835954) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12282159251) (lf 864770297587499024) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 9150404808059149271080) (lf 136902151184567) (lf 136902151184567)) (node (lf 17181671584) (lf 860288695843356722) (lf 17181671584) (lf 17181671584)) (node (lf 3391773) (lf 7674674287159932289060) (lf 3391773) (lf 3391773))) (node (node (lf 352291) (lf 8855274904083629555728) (lf 352291) (lf 352291)) (node (lf 1597507) (lf 8855301942174068244526) (lf 1597507) (lf 1597507)) (node (lf 7449731119) (lf 738665112659066888) (lf 7449731119) (lf 7449731119)) (node (lf 3375437) (lf 828760191729549360) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7231862348606289805445) (lf 1134986279256350736) (lf 1098981670956892220) (lf 7231862348606289805445)) (node (lf 129204361715851) (lf 963875879145439256) (lf 129204361715851) (lf 129204361715851)) (node (lf 7583965201) (lf 8855419042361449857082) (lf 7583965201) (lf 7583965201)) (node (lf 8121147497) (lf 111060070252556) (lf 8121147497) (lf 8121147497))) (node (node (lf 1187857) (lf 138551552344116) (lf 1187857) (lf 1187857)) (node (lf 64325524332597) (lf 963872580610506780) (lf 64325524332597) (lf 64325524332597)) (node (lf 135254360342678) (lf 9396019212) (lf 135254360342678) (lf 135254360342678)) (node (lf 2105591) (lf 891820488291565636) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 963849490866077712) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393267) (lf 7822347321140702724136) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892547) (lf 107764958167108) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 909817291662245924) (lf 3326245) (lf 3326245))) (node (node (lf 30239724216359) (lf 8043735258429244735504) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027664488512300269574) (lf 9298276001523035996206) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13577312605488242360368) (lf 801715507442368520) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3178841) (lf 12616958000) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13745036271623) (lf 136350381572120) (lf 9002956974950468698186) (lf 13745036271623)) (node (lf 26941189316623) (lf 1135024762163740696) (lf 26941189316623) (lf 26941189316623)) (node (lf 102158438020456222074355730) (lf 8043744292016778559552) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615731) (lf 909817294615035940) (lf 8389615731) (lf 8389615731))) (node (node (lf 114908697059469) (lf 927848738507571264) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107859607) (lf 1080980466318344220) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 115458653806674) (lf 138003542139083) (lf 138003542139083)) (node (lf 8657969217) (lf 114359142252624) (lf 8657969217) (lf 8657969217))) (node (node (lf 270359) (lf 9297915697060171284496) (lf 270359) (lf 270359)) (node (lf 68723570860061) (lf 9298140890235679752232) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547813) (lf 114356189388880) (lf 16443547813) (lf 16443547813)) (node (lf 3375413) (lf 11140464678) (lf 3375413) (lf 3375413))) (node (node (lf 8486322024707362447522) (lf 3489890328) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114362498449544) (lf 963875879145439284) (lf 114362498449544) (lf 114362498449544)) (node (lf 16846332147) (lf 1098953083654569992) (lf 16846332147) (lf 16846332147)) (node (lf 3309929) (lf 852016) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 103366441533496) (lf 1335429)) (node (lf 57727112224777) (lf 95661001654296) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241787973) (lf 1117024657037197364) (lf 6241787973) (lf 6241787973)) (node (lf 139104664576213) (lf 7748371178268217606156) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624254603) (lf 1135014319756378152) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446953) (lf 837765192095219740) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327672045651) (lf 8855401042256591503444) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792889672658288700) (lf 108861583835184) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161436819) (lf 1117010368419266646) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136281) (lf 837761893560385576) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 12819185706) (lf 16980353243) (lf 16980353243)) (node (lf 3227913) (lf 801730896981262372) (lf 3227913) (lf 3227913))) (node (node (lf 1318945) (lf 1134986279256490000) (lf 1318945) (lf 1318945)) (node (lf 96716463925156082222497824) (lf 9297978763947629002798) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13282196226605860028456) (lf 828743704423890952) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522881) (lf 11140923430) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 107212047613968) (lf 12348883000) (lf 4630618117)) (node (lf 1400875) (lf 136347495333912) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 9298276005921082507318) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712130803) (lf 7231952416195958210572) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301723143) (lf 1080971124630487086) (lf 5301723143) (lf 5301723143)) (node (lf 837769598262853778) (lf 131948911951900) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653364932) (lf 105013293678600) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153060609204125884) (lf 882806691967041592) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14429905047) (lf 981863889643962384) (lf 14429905047) (lf 14429905047)) (node (lf 1116998273120780456) (lf 7896044225443127574568) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 876645) (lf 12819251250) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 7674692301558441803812) (lf 3522845) (lf 3522845))) (node (node (lf 1400995) (lf 7822284257551779889168) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 9298086850338686091310) (lf 1614019) (lf 1614019)) (node (lf 16175194287) (lf 747672311913824264) (lf 16175194287) (lf 16175194287)) (node (lf 3359055) (lf 846777889042399280) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 95668450738200) (lf 936856481612562500) (lf 4765048839)) (node (lf 12684976269) (lf 1135012667535654936) (lf 12684976269) (lf 12684976269)) (node (lf 14027448465) (lf 9298239979323086733370) (lf 14027448465) (lf 14027448465)) (node (lf 8658034793) (lf 120955675049996) (lf 8658034793) (lf 8658034793))) (node (node (lf 44531361882121) (lf 954870335600754742) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337380) (lf 1135009369000722460) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167513) (lf 105014770171946) (lf 5839167513) (lf 5839167513)) (node (lf 2056431) (lf 13154549828) (lf 2056431) (lf 2056431))) (node (node (lf 14698111115) (lf 1134986279256293392) (lf 14698111115) (lf 14698111115)) (node (lf 138001260109995) (lf 9298086847040151207976) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 936857586962661446) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 114360215797796) (lf 3309863) (lf 3309863))) (node (node (lf 88859811120685952419553314) (lf 8043744265628499492880) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14430101703) (lf 1080963973643681844) (lf 14430101703) (lf 14430101703)) (node (lf 140753663541456) (lf 828737105206640648) (lf 140753663541456) (lf 140753663541456)) (node (lf 3391835) (lf 945863679390810160) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740061028098951421958) (lf 95668450738204) (lf 8117513262709334491216) (lf 9740061028098951421958)) (node (lf 96218744414351) (lf 1117024657037197336) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361361107) (lf 8855419045659984740416) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255266907) (lf 90169886441508) (lf 8255266907) (lf 8255266907))) (node (node (lf 720655664502898824) (lf 1080971125838446656) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 1080983764853276700) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407790235) (lf 1564820) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050817) (lf 115458653880402) (lf 17249050817) (lf 17249050817))) (node (node (lf 221199) (lf 7084333429808762830864) (lf 221199) (lf 221199)) (node (lf 68723570810909) (lf 819750793317351470) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274567) (lf 14093639762) (lf 7047274567) (lf 7047274567)) (node (lf 3359031) (lf 101166210285606) (lf 3359031) (lf 3359031))) (node (node (lf 1384489) (lf 116553869918232) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1135012667535654964) (lf 1663051) (lf 1663051)) (node (lf 16577880243) (lf 81373256089612) (lf 16577880243) (lf 16577880243)) (node (lf 3408241) (lf 7674674294856513683506) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 882806689014251576) (lf 1597575)) (node (lf 57728185999369) (lf 954858784151683096) (lf 57728185999369) (lf 57728185999369)) (node (lf 1495245659191197708) (lf 8855301946572114755638) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 139104664461525) (lf 747674510937079820) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13624369291) (lf 837765199141748782) (lf 13624369291) (lf 13624369291)) (node (lf 11216124835161333678120) (lf 963865983540641820) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 7852433477) (lf 9298239993616737894484) (lf 7852433477) (lf 7852433477)) (node (lf 139105067245789) (lf 1212464) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14228299922) (lf 1135026965952036954) (lf 14228299922) (lf 14228299922)) (node (lf 31339638497305) (lf 1080956277062271016) (lf 31339638497305) (lf 31339638497305)) (node (lf 778331) (lf 108858027065392) (lf 778331) (lf 778331)) (node (lf 3408145) (lf 11006246948) (lf 3408145) (lf 3408145))) (node (node (lf 2214797329) (lf 8043600150440423374864) (lf 2214797329) (lf 2214797329)) (node (lf 96718788228421268019740704) (lf 8043618181331607306286) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040943787) (lf 81372988112904) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 103365502009386) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074084997) (lf 878304191582781456) (lf 108864268189756) (lf 11074084997)) (node (lf 10994736881380117200906) (lf 1080963973643681816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 936862535504150670) (lf 8043645209526441345082) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577880279) (lf 101164465455116) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745239183) (lf 107214866432052) (lf 11745239183) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 927841584031383580) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002017000365523092) (lf 12818907144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1056863) (lf 12349243448) (lf 1056863) (lf 1056863))) (node (node (lf 31338296188937) (lf 756683904920027152) (lf 31338296188937) (lf 31338296188937)) (node (lf 136352328261800) (lf 9297996775047603634216) (lf 136352328261800) (lf 136352328261800)) (node (lf 106994141370981130044981282) (lf 936853738202202168) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 7453367401470543560740) (lf 3473695) (lf 3473695))) (node (node (lf 10773348927599102173218) (lf 9150449830861283524624) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1613893) (lf 9150539919346505515054) (lf 1613893) (lf 1613893)) (node (lf 16040911023) (lf 801715503818473480) (lf 16040911023) (lf 16040911023)) (node (lf 3539279) (lf 990893079265738800) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355786375) (lf 107215269134360) (lf 120959433146436) (lf 13355786375)) (node (lf 11409850508) (lf 1135020364117164056) (lf 11409850508) (lf 11409850508)) (node (lf 1712273) (lf 8855365002464456196160) (lf 1712273) (lf 1712273)) (node (lf 141303956283577) (lf 747687708029403172) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 44533509529617) (lf 1116999922186387510) (lf 44533509529617) (lf 44533509529617)) (node (lf 31339772796967) (lf 981890277923356700) (lf 31339772796967) (lf 31339772796967)) (node (lf 189121772027928) (lf 97866467762226) (lf 189121772027928) (lf 189121772027928)) (node (lf 1958079) (lf 13288767558) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569869) (lf 6862945479326081286160) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150619963546) (lf 9150539916047970631720) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 13289119814) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 120957285662756) (lf 3195179) (lf 3195179))) (node (node (lf 96218610196615) (lf 8855419019271705673744) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430036103) (lf 927843783054671924) (lf 14430036103) (lf 14430036103)) (node (lf 140753663541456) (lf 107761266884616) (lf 140753663541456) (lf 140753663541456)) (node (lf 3318163) (lf 13288128560) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11342520455) (lf 113262784528412) (lf 9003002014245277368400) (lf 11342520455)) (node (lf 855780147877691534) (lf 92362466721820) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953375891) (lf 9298239982621621616704) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599003) (lf 846767999343362086) (lf 16980599003) (lf 16980599003))) (node (node (lf 936836693155233928) (lf 963883583041880142) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653869361651826838) (lf 1135043453861691420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020867820175514) (lf 105014366699556) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2105585) (lf 1098999265290518620) (lf 2105585) (lf 2105585))) (node (node (lf 516111) (lf 8855220860888101011472) (lf 516111) (lf 516111)) (node (lf 16980123837) (lf 954858784151732270) (lf 16980123837) (lf 16980123837)) (node (lf 16040911015) (lf 1564776) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 7674728331454972461094) (lf 3506487) (lf 3506487))) (node (node (lf 57727112241189) (lf 783718697226534936) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314800843) (lf 1117005965339246644) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 891794099475628044) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3506545) (lf 103366038880306) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 8117504239017405317170) (lf 286725)) (node (lf 57728185999399) (lf 927833887449874456) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053962173196812426) (lf 1135023662652096564) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528305913909) (lf 9933258764) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 756683911430455428) (lf 136352529055772) (lf 134154512400466) (lf 756683911430455428)) (node (lf 35737416622121) (lf 963862685005709340) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929206032956583854226) (lf 8043744299713359953998) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846250171) (lf 846770198366617642) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403094675) (lf 981901280086278228) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813337) (lf 7822203205952626606120) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241869853) (lf 936838888822538276) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 6789149506826970382372) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 864770297587728400) (lf 1564833) (lf 1564833)) (node (lf 516143) (lf 6863008546213539004462) (lf 516143) (lf 516143)) (node (lf 62129454243881) (lf 7305541231908302716936) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506491) (lf 111061815083046) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3408255) (lf 7748542339243313807416) (lf 1597587)) (node (lf 101716168319113) (lf 102258474123288) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929465358) (lf 8855392018564662329398) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135041812513980628) (lf 909804095509233676) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731940491) (lf 954858789453594670) (lf 9731940491) (lf 9731940491)) (node (lf 63225610018867) (lf 100059182432284) (lf 63225610018867) (lf 63225610018867)) (node (lf 134704470319301) (lf 9298239994716249522262) (lf 134704470319301) (lf 134704470319301)) (node (lf 141304224522429) (lf 891810592686915634) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3691192343) (lf 79168327057424) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 7822239234749645635624) (lf 66524816023577) (lf 66524816023577)) (node (lf 17248788641) (lf 778288) (lf 17248788641) (lf 17248788641)) (node (lf 3424537) (lf 9002812838871671652388) (lf 3424537) (lf 3424537))) (node (node (lf 1581217) (lf 7822257235954015617040) (lf 1581217) (lf 1581217)) (node (lf 9445602264933595545760) (lf 7822284274044454305838) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1957999) (lf 6789140484234552836104) (lf 1957999) (lf 1957999)) (node (lf 3260743) (lf 120957688315946) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 981891930814890000) (lf 8117513251714218213436) (lf 11074183301)) (node (lf 15772115115) (lf 1116994970222805016) (lf 15772115115) (lf 15772115115)) (node (lf 7583965263) (lf 8855392020763685584954) (lf 7583965263) (lf 7583965263)) (node (lf 9150697582724241866934) (lf 891789699013197836) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706439) (lf 117660831105076) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299827) (lf 864793387331960860) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164807) (lf 882782497342480396) (lf 135804116164807) (lf 135804116164807)) (node (lf 974943) (lf 103364025974844) (lf 974943) (lf 974943))) (node (node (lf 1946378259) (lf 864770297587531792) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550600218) (lf 8855301938875533361192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 936856481008582724) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 7453376408669798318116) (lf 3227941) (lf 3227941))) (node (node (lf 15369314469) (lf 9150512881256066826256) (lf 15369314469) (lf 15369314469)) (node (lf 1630279) (lf 9150566940944269787182) (lf 1630279) (lf 1630279)) (node (lf 62129454063665) (lf 74773770403848) (lf 62129454063665) (lf 62129454063665)) (node (lf 3293523) (lf 936852081955274800) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13356032135) (lf 117660831105048) (lf 134153707094086) (lf 13356032135)) (node (lf 26941189349415) (lf 981902372551442456) (lf 26941189349415) (lf 26941189349415)) (node (lf 102157552558725185994768402) (lf 8855392024062220468288) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140754200477880) (lf 846766899831734308) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 82209907429036952849072136) (lf 1080966172667043898) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101717107957927) (lf 963883575726948380) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 108861584040006) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067521) (lf 13557203018) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164998020038606860) (lf 8043537100045640073232) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 68723839311931) (lf 9298122875837170237480) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564517) (lf 945870277333106768) (lf 7852564517) (lf 7852564517)) (node (lf 3211569) (lf 846767993437683750) (lf 3211569) (lf 3211569))) (node (node (lf 100617059360903) (lf 9298275985030361579536) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027382921) (lf 1135009369000722484) (lf 14027382921) (lf 14027382921)) (node (lf 8255332403) (lf 9002956938666584981512) (lf 8255332403) (lf 8255332403)) (node (lf 3178857) (lf 990907372917112880) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 7231970454783723536440) (lf 1106053)) (node (lf 57727649128485) (lf 1080956277062172696) (lf 57727649128485) (lf 57727649128485)) (node (lf 6241738821) (lf 1080983764853276724) (lf 6241738821) (lf 6241738821)) (node (lf 112434676543674628493180980) (lf 7305649320498383061004) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9597722763) (lf 963877533915988008) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446959) (lf 1134999473395925020) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933445) (lf 9150666037728258162766) (lf 5704933445) (lf 5704933445)) (node (lf 68727329235005) (lf 101165002326064) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161207443) (lf 1135023667417153620) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 9150368779262130241576) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 11006631972) (lf 68725718556701) (lf 68725718556701)) (node (lf 3350935) (lf 747687705076613156) (lf 3350935) (lf 3350935))) (node (node (lf 1564823) (lf 981863889644191760) (lf 1564823) (lf 1564823)) (node (lf 1564847) (lf 8043600166933097791534) (lf 1564847) (lf 1564847)) (node (lf 13282160193960349040680) (lf 747678911131074568) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440961) (lf 9002947947960004640806) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 9002947957855609290808) (lf 2483101701)) (node (lf 828755251310133384) (lf 117653515960344) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405666967755) (lf 9298140897932261146678) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121147447) (lf 9395634188) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 981880387217866798) (lf 3154255887) (lf 3154255887)) (node (lf 133603213631667) (lf 116553870114844) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330671253) (lf 9298276025712291807322) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445872513900345000124) (lf 11946590258) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14429642899) (lf 927820693310210064) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297257) (lf 7084387486198430908456) (lf 136901614297257) (lf 136901614297257)) (node (lf 140752254009504) (lf 882803389875388466) (lf 140752254009504) (lf 140752254009504)) (node (lf 3440925) (lf 828752498369429540) (lf 3440925) (lf 3440925))) (node (node (lf 417827) (lf 9150422809263519252496) (lf 417827) (lf 417827)) (node (lf 565315) (lf 9150449847353957941294) (lf 565315) (lf 565315)) (node (lf 16175194347) (lf 90169080578056) (lf 16175194347) (lf 16175194347)) (node (lf 3391821) (lf 846774590507466800) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 1134986279256612880) (lf 134153036005436) (lf 1105927)) (node (lf 8633913991695749628042) (lf 981890277923356696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271052884099088) (lf 9150566947541339553850) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121131113) (lf 114358605185036) (lf 8121131113) (lf 8121131113))) (node (node (lf 26939175854093) (lf 878304194132918326) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864357) (lf 981886979388424220) (lf 64325255864357) (lf 64325255864357)) (node (lf 135254360244374) (lf 105014367518756) (lf 135254360244374) (lf 135254360244374)) (node (lf 2105583) (lf 936856484565352516) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 981863889643995152) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393259) (lf 8043708250025619996712) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 107759119622212) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 111061680865316) (lf 3162407) (lf 3162407))) (node (node (lf 30239321546759) (lf 8855391997673941401616) (lf 30239321546759) (lf 30239321546759)) (node (lf 12027736546106338197510) (lf 837769590141796404) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13577380161132323012656) (lf 97865662087176) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3211609) (lf 1098981670956531760) (lf 3211609) (lf 3211609)))) (node (node (node (lf 22541666230281) (lf 136352529055768) (lf 120959835799626) (lf 22541666230281)) (node (lf 91277957943850287122169870) (lf 1080983764853276696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120410953392339) (lf 8855401031261475225664) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389615723) (lf 936838892379308068) (lf 8389615723) (lf 8389615723))) (node (node (lf 88520417976457) (lf 963877535526600768) (lf 88520417976457) (lf 88520417976457)) (node (lf 135802102669479) (lf 1117009263874179100) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 120956211945564) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050873) (lf 13959856208) (lf 17249050873) (lf 17249050873))) (node (node (lf 270351) (lf 783705503489703952) (lf 270351) (lf 270351)) (node (lf 35738221977629) (lf 9150666016837537234984) (lf 35738221977629) (lf 35738221977629)) (node (lf 15369543845) (lf 13959422032) (lf 15369543845) (lf 15369543845)) (node (lf 3391797) (lf 7674647266661679644710) (lf 3391797) (lf 3391797))) (node (node (lf 8486285992611741450374) (lf 100059182235672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13289160840) (lf 981890277923356724) (lf 13289160840) (lf 13289160840)) (node (lf 16443662547) (lf 134149546344456) (lf 16443662547) (lf 16443662547)) (node (lf 3342697) (lf 134148204068912) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 9002857885863061717048) (lf 1597573)) (node (lf 31339370061833) (lf 819750793317302296) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436383245) (lf 1135039055815114804) (lf 5436383245) (lf 5436383245)) (node (lf 139104933028069) (lf 738667311682322444) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476787339) (lf 95668450787374) (lf 11476787339) (lf 11476787339)) (node (lf 62125695639569) (lf 864786790262095900) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327135158341) (lf 9298122900026426048596) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020102025499227422780) (lf 114359142055984) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 7748434236364146507923) (lf 1135024766928781398) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 864783491727261736) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103053766869) (lf 105015306240048) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293449) (lf 828752495148138532) (lf 3293449) (lf 3293449))) (node (node (lf 2214830105) (lf 7084369458605781860368) (lf 2214830105) (lf 2214830105)) (node (lf 96718788228421268288241712) (lf 7084387489496965791790) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925227) (lf 846758102933405704) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 1098969576328986662) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 878297594512916496) (lf 134152767569976) (lf 4630814725)) (node (lf 10994520702000933650442) (lf 138546787024920) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131405532717255) (lf 7600923351756606799930) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130791) (lf 7305739392490930634764) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 1116988376039227438) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376620322978) (lf 136347495333916) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 990909030104334484) (lf 81372988039176) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1056891) (lf 936849887495585848) (lf 1056891) (lf 1056891))) (node (node (lf 963870385950048390) (lf 1080943082922508304) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136352328261814) (lf 8043618178033072422952) (lf 136352328261814) (lf 136352328261814)) (node (lf 942181) (lf 11946156082) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 846766896878944292) (lf 3359007) (lf 3359007))) (node (node (lf 1466531) (lf 7896071233846752313360) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 7896161322331974303790) (lf 1630403) (lf 1630403)) (node (lf 16040943823) (lf 91268592222216) (lf 16040943823) (lf 16040943823)) (node (lf 3408207) (lf 882806686598234160) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9597689991) (lf 13086654488) (lf 114362363281476) (lf 9597689991)) (node (lf 12684927117) (lf 954876376337989656) (lf 12684927117) (lf 12684927117)) (node (lf 16174948559) (lf 9298276008120105762874) (lf 16174948559) (lf 16174948559)) (node (lf 8121032761) (lf 9396092940) (lf 8121032761) (lf 8121032761))) (node (node (lf 44533509398541) (lf 963877534855512118) (lf 44533509398541) (lf 44533509398541)) (node (lf 11363716799950966136882) (lf 927847081589604380) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120885273) (lf 12819005488) (lf 8120885273) (lf 8120885273)) (node (lf 2056383) (lf 1098986071150985284) (lf 2056383) (lf 2056383))) (node (node (lf 14698373275) (lf 6420223621556246741008) (lf 14698373275) (lf 14698373275)) (node (lf 7010609527555859234970) (lf 7896161319033439420456) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 945864786217418822) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 9002947946860493013028) (lf 3326247) (lf 3326247))) (node (node (lf 88859811084653856798556166) (lf 8855401004873196158992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503843527) (lf 1116992771199516724) (lf 15503843527) (lf 15503843527)) (node (lf 17181843694) (lf 101164197019656) (lf 17181843694) (lf 17181843694)) (node (lf 3473755) (lf 990899676335603760) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740061028098951421956) (lf 13086654492) (lf 115462680232016) (lf 9740061028098951421956)) (node (lf 131403384971431) (lf 1135039055815114776) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410819158163) (lf 9150566950839874437184) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255135803) (lf 11007066148) (lf 8255135803) (lf 8255135803))) (node (node (lf 7674566190327676371080) (lf 1116999922857476160) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7010591510958326464662) (lf 1117012562409111580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020867820241098) (lf 1212511) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17249018097) (lf 14094073938) (lf 17249018097) (lf 17249018097))) (node (node (lf 778267) (lf 7822203192758487072784) (lf 778267) (lf 778267)) (node (lf 12953559227) (lf 837765192095268910) (lf 12953559227) (lf 12953559227)) (node (lf 7047274535) (lf 1098993770618060882) (lf 7047274535) (lf 7047274535)) (node (lf 3408183) (lf 8117414160427787976742) (lf 3408183) (lf 3408183))) (node (node (lf 26940786663461) (lf 117653515763736) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107553867) (lf 954876376337989684) (lf 6107553867) (lf 6107553867)) (node (lf 16846315731) (lf 801722106928054284) (lf 16846315731) (lf 16846315731)) (node (lf 3441009) (lf 101167015591986) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 107764488110136) (lf 1204363)) (node (lf 89464347826477860678582280) (lf 1080959575597105176) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1495245659191148556) (lf 9150449851752004452406) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 9298276040563618513108) (lf 91268860657676) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13624500363) (lf 864786796906020910) (lf 13624500363) (lf 13624500363)) (node (lf 11216124835161333628944) (lf 981880382318559260) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 64327672045637) (lf 9298276022413756923988) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067245757) (lf 134150351650864) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 116558232961156) (lf 1135043458626453624) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279119913) (lf 1116985074618105896) (lf 66524279119913) (lf 66524279119913)) (node (lf 778327) (lf 114355585286192) (lf 778327) (lf 778327)) (node (lf 3457297) (lf 1098968476816900132) (lf 3457297) (lf 3457297))) (node (node (lf 4362346521) (lf 8855256889685120040976) (lf 4362346521) (lf 4362346521)) (node (lf 106115557171361) (lf 8855274920576303972398) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846250187) (lf 9933225992) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 7305793452179133595690) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221568645) (lf 878307490117713936) (lf 111063291478076) (lf 13221568645)) (node (lf 12550791339) (lf 1116992771199516696) (lf 12550791339) (lf 12550791339)) (node (lf 1071971074416656526) (lf 8855301948771138011194) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16577880247) (lf 9002839847275296391180) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 105564055535668) (lf 13892722831) (lf 13892722831)) (node (lf 33538930286643) (lf 981884780365135900) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098999269653250196) (lf 9127583752) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1007735) (lf 1098979474081218616) (lf 1007735) (lf 1007735))) (node (node (lf 2214797321) (lf 783705503086903312) (lf 2214797321) (lf 2214797321)) (node (lf 1531963) (lf 7600923341861002149928) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 945860937456959544) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 7674728330355460833316) (lf 3490079) (lf 3490079))) (node (node (lf 10773348921001831055364) (lf 9298023783451228373008) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 11953940565910645915652) (lf 9298113871936450363438) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040714415) (lf 828737101985349640) (lf 16040714415) (lf 16040714415)) (node (lf 3244369) (lf 101162049536048) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208351879) (lf 113262784528408) (lf 13154189380) (lf 11208351879)) (node (lf 12617859212) (lf 963886874261880856) (lf 12617859212) (lf 12617859212)) (node (lf 16174948497) (lf 9150512907644345892928) (lf 16174948497) (lf 16174948497)) (node (lf 140754200477940) (lf 765702106538917924) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 82208726765350394861289480) (lf 1135014320695902262) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 93694038668630720082395158) (lf 1080969471201902620) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1794139) (lf 105015709696056) (lf 1794139) (lf 1794139)) (node (lf 1153058960071049406) (lf 1098987170662613062) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 10478020867438799962124) (lf 7084306408210998558736) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 9224227823600260169882) (lf 9298113868637915480104) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 13288333382) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 11006705700) (lf 3244331) (lf 3244331))) (node (node (lf 127005338443943) (lf 9150566924451595370512) (lf 127005338443943) (lf 127005338443943)) (node (lf 15503777927) (lf 954865381221548084) (lf 15503777927) (lf 15503777927)) (node (lf 17181843664) (lf 108860778528776) (lf 17181843664) (lf 17181843664)) (node (lf 3514795) (lf 936859778536783920) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92918464454789) (lf 116561319460892) (lf 13959495760) (lf 92918464454789)) (node (lf 1071961176664260774) (lf 837761893560287260) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092909203) (lf 9298276011418640646208) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980598971) (lf 891803995617148966) (lf 16980598971) (lf 16980598971))) (node (node (lf 936836693155217544) (lf 1080977173353726030) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653868811560468630) (lf 783718697629237288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020317460381850) (lf 860288694903832612) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17248952513) (lf 1212520) (lf 17248952513) (lf 17248952513))) (node (node (lf 86441664369572614215221262) (lf 9150368766067990708240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 138551351550138) (lf 963865983540690990) (lf 138551351550138) (lf 138551351550138)) (node (lf 16577781959) (lf 852063) (lf 16577781959) (lf 16577781959)) (node (lf 3522871) (lf 882796793409601574) (lf 3522871) (lf 3522871))) (node (node (lf 31339370061863) (lf 92362466721816) (lf 31339370061863) (lf 31339370061863)) (node (lf 129207314768011) (lf 1135020364117164084) (lf 129207314768011) (lf 129207314768011)) (node (lf 2007157) (lf 909808497985142796) (lf 2007157) (lf 2007157)) (node (lf 3539313) (lf 9002857882564526833714) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 114361155321906) (lf 548869)) (node (lf 57727112241161) (lf 954855485616750616) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 981902372551442484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727329169461) (lf 1098959682335047692) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1138699) (lf 138551552344092) (lf 14764802140) (lf 1138699)) (node (lf 26941189333009) (lf 981877083783626780) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929206034056095482002) (lf 8855401038958056620110) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846119099) (lf 11409719338) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013707411) (lf 1080980469741125716) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 7895990182247599030312) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 945846088077295652) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 6936723459416915230756) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 927820693310439440) (lf 1269911) (lf 1269911)) (node (lf 1581247) (lf 7084369475098456277038) (lf 1581247) (lf 1581247)) (node (lf 66528037642341) (lf 7748263089678137262088) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 7748569350945473429542) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 111063023042616) (lf 7158066364012550996100)) (node (lf 828755251310133384) (lf 105557411659800) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929432590) (lf 9298113876334496874550) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135043461982748884) (lf 936825693676109836) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 9731940485) (lf 954870335063883822) (lf 9731940485) (lf 9731940485)) (node (lf 92487031301390908245950482) (lf 102258474123292) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 117112149942421) (lf 9298276023513268551766) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664395965) (lf 936846588960702514) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5838675991) (lf 819734300642705424) (lf 5838675991) (lf 5838675991)) (node (lf 66524279021593) (lf 7896026211044618059816) (lf 66524279021593) (lf 66524279021593)) (node (lf 17181671632) (lf 134153237332016) (lf 17181671632) (lf 17181671632)) (node (lf 3490073) (lf 6936804524210208047140) (lf 3490073) (lf 3490073))) (node (node (lf 303139) (lf 7896044212248988041232) (lf 303139) (lf 303139)) (node (lf 1153027620231151776) (lf 7896071250339426730030) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584211023) (lf 6936714436824497684488) (lf 7584211023) (lf 7584211023)) (node (lf 3293511) (lf 11409358890) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 1080971122617221136) (lf 120958896275516) (lf 13221666949)) (node (lf 15771984011) (lf 927847081589604376) (lf 15771984011) (lf 15771984011)) (node (lf 5436465169) (lf 9150539925943575281722) (lf 5436465169) (lf 5436465169)) (node (lf 2039929) (lf 9002902897670079692812) (lf 2039929) (lf 2039929))) (node (node (lf 13892968591) (lf 136347495333923) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412517) (lf 927843783054671900) (lf 64324987412517) (lf 64324987412517)) (node (lf 135254360342726) (lf 909804095509356556) (lf 135254360342726) (lf 135254360342726)) (node (lf 115457138689183988937637950) (lf 12617678908) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 927820693310242832) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 9150449844055423057960) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 945863680263340100) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 108862657576996) (lf 3260709) (lf 3260709))) (node (node (lf 1026913085091496068) (lf 9298086833846011674640) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 56630687948871) (lf 9150666020136072118318) (lf 56630687948871) (lf 56630687948871)) (node (lf 13577380161132323209296) (lf 9127198728) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3342675) (lf 990895278289027120) (lf 3342675) (lf 3342675)))) (node (node (node (lf 7305658333200028598407) (lf 119859854393368) (lf 114362765934666) (lf 7305658333200028598407)) (node (lf 26941189349391) (lf 1080981565829988376) (lf 26941189349391) (lf 26941189349391)) (node (lf 102158438002440724053245970) (lf 9150539929242110165056) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140754200461496) (lf 882795696850763812) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 82209907429036952849055752) (lf 1116999922454822970) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 101717107957911) (lf 1080977167783411740) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 114359142178896) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034801) (lf 1098989369685868618) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164998020239958028) (lf 8855193839290336739344) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 33539064504349) (lf 8855419032465845207080) (lf 33539064504349) (lf 33539064504349)) (node (lf 6778560549) (lf 990906273606893648) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 882796790993518630) (lf 3244337) (lf 3244337))) (node (node (lf 127005875364007) (lf 92361661317144) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027366537) (lf 927847081589604404) (lf 14027366537) (lf 14027366537)) (node (lf 7718199347) (lf 120955406614536) (lf 7718199347) (lf 7718199347)) (node (lf 3211625) (lf 14093533232) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 7674692312553558081592) (lf 1138821)) (node (lf 31338833158153) (lf 1116985074618007576) (lf 31338833158153) (lf 31338833158153)) (node (lf 5033730061) (lf 1117012562409111604) (lf 5033730061) (lf 5033730061)) (node (lf 139104933028083) (lf 7453223273088327909388) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403029131) (lf 1080956280485314600) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688721) (lf 95661001654300) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852433491) (lf 9298239990318203011150) (lf 7852433491) (lf 7852433491)) (node (lf 14020102025499227619420) (lf 103364025614384) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12013756563) (lf 981902379597906006) (lf 12013756563) (lf 12013756563)) (node (lf 31339772715033) (lf 9297942731852075089960) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369885) (lf 12819152934) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 91270471270436) (lf 3178761) (lf 3178761))) (node (node (lf 1564815) (lf 1080943082922737680) (lf 1564815) (lf 1564815)) (node (lf 1581121) (lf 8855256906177794457646) (lf 1581121) (lf 1581121)) (node (lf 13282196222757368004648) (lf 81372987654152) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473729) (lf 115459861659686) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 95668450910254) (lf 115461069619256) (lf 4630585349)) (node (lf 101166412513416) (lf 119852807651352) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858300559) (lf 9150666024534118629430) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986896951) (lf 97865930522636) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301739535) (lf 981891932828155950) (lf 5301739535) (lf 5301739535)) (node (lf 133602945163411) (lf 117653515960348) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206549) (lf 9298276037806919712880) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153060609606779068) (lf 1098976175546335282) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12282159239) (lf 954842291477086224) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184553) (lf 7600896320263237877800) (lf 136902151184553) (lf 136902151184553)) (node (lf 17181573280) (lf 891817741525762098) (lf 17181573280) (lf 17181573280)) (node (lf 3473693) (lf 101166076067876) (lf 3473693) (lf 3473693))) (node (node (lf 1351843) (lf 9297996761853464100880) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 9298023799943902789678) (lf 581699) (lf 581699)) (node (lf 16175194343) (lf 6789149491433807593480) (lf 16175194343) (lf 16175194343)) (node (lf 3457357) (lf 97863514603568) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617319431) (lf 1135014318145765392) (lf 9002902928456405270596) (lf 2617319431)) (node (lf 12684976293) (lf 1080969471201902616) (lf 12684976293) (lf 12684976293)) (node (lf 1712335) (lf 9298140900131284402234) (lf 1712335) (lf 1712335)) (node (lf 66528306077753) (lf 115458116829196) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 26939175854089) (lf 878307492667850806) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325524299813) (lf 1080966172666970140) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108003719927611542) (lf 90169886367780) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105535) (lf 945863683820109892) (lf 2105535) (lf 2105535))) (node (node (lf 14698111123) (lf 1080943082922541072) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393243) (lf 8855364989270316662824) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990891) (lf 13154902084) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 8117504231320823922724) (lf 3211559) (lf 3211559))) (node (node (lf 56628540153895) (lf 9150539902853831098384) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736550504384708614) (lf 864791188308672564) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 111225898279995991730552880) (lf 6936804508817045258248) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3277145) (lf 909834881834975280) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740061023700435124228) (lf 138551552344088) (lf 13556842570) (lf 9740061023700435124228)) (node (lf 91277957943850287122137102) (lf 1117012562409111576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605092925651) (lf 9150548936441364922432) (lf 133605092925651) (lf 133605092925651)) (node (lf 8389615707) (lf 945846091634065444) (lf 8389615707) (lf 8389615707))) (node (node (lf 114908697043081) (lf 981891934036115520) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669463) (lf 1135023662652096540) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003542139035) (lf 12819005544) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249050865) (lf 1098992668220751952) (lf 17249050865) (lf 17249050865))) (node (node (lf 778273) (lf 6715398548333900709904) (lf 778273) (lf 778273)) (node (lf 68723839311925) (lf 9298239969427482083368) (lf 68723839311925) (lf 68723839311925)) (node (lf 134155788124324) (lf 115461539561554) (lf 134155788124324) (lf 134155788124324)) (node (lf 3424565) (lf 7231952430489609371686) (lf 3424565) (lf 3424565))) (node (node (lf 8486322021408760414342) (lf 102258473926680) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13960265864) (lf 1080969471201902644) (lf 13960265864) (lf 13960265864)) (node (lf 16443662515) (lf 738671712144752652) (lf 16443662515) (lf 16443662515)) (node (lf 3285391) (lf 16375513136) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 7305793459875714990136) (lf 1138823)) (node (lf 57728186064937) (lf 837765192095219736) (lf 57728186064937) (lf 57728186064937)) (node (lf 6241787917) (lf 1135043453861691444) (lf 6241787917) (lf 6241787917)) (node (lf 139104933028053) (lf 90169349013516) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13624270987) (lf 819750800632234030) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446929) (lf 927837185984806940) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241820741) (lf 8855419056655101018196) (lf 6241820741) (lf 6241820741)) (node (lf 14020088513050675216444) (lf 120956211920944) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10000416900) (lf 1080983770423492698) (lf 10000416900) (lf 10000416900)) (node (lf 35737953542169) (lf 954855485616848936) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353237) (lf 105015708942384) (lf 16980353237) (lf 16980353237)) (node (lf 3326217) (lf 936838887815643172) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 7822239221555506102288) (lf 2214830097) (lf 2214830097)) (node (lf 96718788228421268288241696) (lf 7822257252446690033710) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181262891) (lf 882786899952435208) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 134151559610406) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 107212047810576) (lf 107764756545596) (lf 9463472261)) (node (lf 10994736881380318601250) (lf 864791188308672536) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 113813078204559) (lf 7822284280641524072506) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130775) (lf 7748461250260765179916) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956875) (lf 1135002774548742190) (lf 9731956875) (lf 9731956875)) (node (lf 1089971177395601554) (lf 138546787024924) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098999269653364884) (lf 945830694914506760) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1056887) (lf 945857086750343224) (lf 1056887) (lf 1056887))) (node (node (lf 31337759301641) (lf 1116971880478343184) (lf 31337759301641) (lf 31337759301641)) (node (lf 136351858475176) (lf 8855274917277769089064) (lf 136351858475176) (lf 136351858475176)) (node (lf 876647) (lf 846777891391242296) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 9002857874867945439268) (lf 3408159) (lf 3408159))) (node (node (lf 1351717) (lf 8043645186436697161744) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 8043735274921919152174) (lf 1663171) (lf 1663171)) (node (lf 16040943791) (lf 9002758780282980319240) (lf 16040943791) (lf 16040943791)) (node (lf 3457359) (lf 909828284765110320) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134560903) (lf 107214597963800) (lf 115461874925636) (lf 10134560903)) (node (lf 103365502861452) (lf 1080977167783411736) (lf 103365502861452) (lf 103365502861452)) (node (lf 14027448465) (lf 7822347334334842257472) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445950943288) (lf 1098955282677825548) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 26940249612297) (lf 981891933365026870) (lf 26940249612297) (lf 26940249612297)) (node (lf 11363716799950966136868) (lf 954868679756480540) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8120868889) (lf 9932890160) (lf 8120868889) (lf 8120868889)) (node (lf 2023663) (lf 909835986312708166) (lf 2023663) (lf 2023663))) (node (node (lf 981886983751221386) (lf 756683905725431824) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029098) (lf 8043735271623384268840) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 945864779774967878) (lf 1990819) (lf 1990819)) (node (lf 3457321) (lf 115459727441956) (lf 3457321) (lf 3457321))) (node (node (lf 88859811120682653817520134) (lf 9150548910053085855760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893165191) (lf 1135007169977434164) (lf 13893165191) (lf 13893165191)) (node (lf 16175186128) (lf 846751503716155400) (lf 16175186128) (lf 16175186128)) (node (lf 3490139) (lf 107759119401008) (lf 3490139) (lf 3490139)))) (node (node (node (lf 92918464454791) (lf 107214597963804) (lf 9002956978249003581520) (lf 92918464454791)) (node (lf 131403384971407) (lf 1135043453861691416) (lf 131403384971407) (lf 131403384971407)) (node (lf 133604958691475) (lf 9298140903429819285568) (lf 133604958691475) (lf 133604958691475)) (node (lf 16980599027) (lf 1098968478964940836) (lf 16980599027) (lf 16980599027))) (node (node (lf 936828446616682632) (lf 1135014321366990912) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925158) (lf 1117024657037197340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990912328639266970) (lf 134153237594228) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105593) (lf 1098993767732379730) (lf 2105593) (lf 2105593))) (node (node (lf 188431) (lf 7895990169053459496976) (lf 188431) (lf 188431)) (node (lf 139101174472891) (lf 864786790262145070) (lf 139101174472891) (lf 139101174472891)) (node (lf 6912794663) (lf 14764703807) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 846767996390572070) (lf 3424567) (lf 3424567))) (node (node (lf 31338833174565) (lf 131948911755288) (lf 31338833174565) (lf 31338833174565)) (node (lf 7181393995) (lf 963883575726948404) (lf 7181393995) (lf 7181393995)) (node (lf 16846315699) (lf 828743704692326412) (lf 16846315699) (lf 16846315699)) (node (lf 3457393) (lf 9002839868166017318962) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335435) (lf 3539325) (lf 9002893914660080746552) (lf 1335435)) (node (lf 101716168335525) (lf 1116988373152940056) (lf 101716168335525) (lf 101716168335525)) (node (lf 1695823) (lf 9298023804341949300790) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863588) (lf 93467883945996) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7453250302387237781643) (lf 878307492130979886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1080959575597105180) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 8855419057754612645974) (lf 121510330785989) (lf 121510330785989)) (node (lf 139105067049149) (lf 828760197903614002) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 116558232961156) (lf 79166716444688) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279119897) (lf 1134999473396023336) (lf 66524279119897) (lf 66524279119897)) (node (lf 778319) (lf 115461539381296) (lf 778319) (lf 778319)) (node (lf 3490065) (lf 6789203550022498926628) (lf 3490065) (lf 3490065))) (node (node (lf 4362346513) (lf 9150404794865009737744) (lf 4362346513) (lf 4362346513)) (node (lf 141300197728441) (lf 9150422825756193669166) (lf 141300197728441) (lf 141300197728441)) (node (lf 16846250155) (lf 1098959682066612232) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 107763548586026) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 927848735286345744) (lf 936852083566051388) (lf 10000375941)) (node (lf 11745452171) (lf 864793387331960856) (lf 11745452171) (lf 11745452171)) (node (lf 1071971074416623758) (lf 9150449853951027707962) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577781975) (lf 103363488743436) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 107215269134388) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579237) (lf 1080963973643681820) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 105013293711372) (lf 1761367) (lf 1761367)) (node (lf 1007727) (lf 882808890990297148) (lf 1007727) (lf 1007727))) (node (node (lf 3825410057) (lf 79168327090192) (lf 3825410057) (lf 3825410057)) (node (lf 94902964506261946789871642) (lf 7822284270745919422504) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925349) (lf 12819300408) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 7748515306650433257508) (lf 3522847) (lf 3522847))) (node (node (lf 88255274414891845003001860) (lf 7822347307946563190800) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369674949) (lf 8855401021365870575662) (lf 15369674949) (lf 15369674949)) (node (lf 8855513644349823500462) (lf 846751500763267080) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162451) (lf 12348489776) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355835527) (lf 116559171977240) (lf 134153572876356) (lf 13355835527)) (node (lf 103365502861452) (lf 1080980466318344216) (lf 103365502861452) (lf 103365502861452)) (node (lf 1728595) (lf 9298086860234290741312) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 90169885982756) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 82209907356971112272592904) (lf 878307492936286266) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407855654) (lf 1116998268757737500) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 101165002645560) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105473) (lf 945866982354993226) (lf 2105473) (lf 2105473))) (node (node (lf 10478164982626875817996) (lf 7600815242275805528080) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1548349) (lf 8043744278822639026216) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 1098987173548294214) (lf 7047258181) (lf 7047258181)) (node (lf 3326251) (lf 134151425392676) (lf 3326251) (lf 3326251))) (node (node (lf 100616656707719) (lf 9298140877041540218896) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466157489704943750) (lf 981886979388424244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990771) (lf 111059801817096) (lf 1990771) (lf 1990771)) (node (lf 3162467) (lf 13556596784) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9731907717) (lf 117660831105052) (lf 1098992666073170000) (lf 9731907717)) (node (lf 1071961176664260750) (lf 864783491727163420) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056162730178) (lf 7896161339924160348238) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315739) (lf 936839991890935846) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 1117005970372755534) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 6715398561528040243240) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 882810541331480612) (lf 1810525) (lf 1810525)) (node (lf 2105537) (lf 134150351650920) (lf 2105537) (lf 2105537))) (node (node (lf 1319067) (lf 9297942718657935556624) (lf 1319067) (lf 1319067)) (node (lf 532543) (lf 1080959575597154350) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 16376127604) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 107763280150566) (lf 3359035) (lf 3359035))) (node (node (lf 26940786663433) (lf 819747494782369816) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173398212802) (lf 981901273039798324) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727597867093) (lf 936830095749414924) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178869) (lf 107764085456946) (lf 3178869) (lf 3178869)))))))
set_option maxRecDepth 524288 in
private def p33713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43be1c090eea2070edc88150e1875e438285ec389217909f61c6827c85070e3414143c387660f0a203c3b7080d10061db840087ff0edc1ff50a3836a428a17bc38b05ed0bee1c582fa85fb0e2c17e447f877211fa1aec38906b90d5e1c4835686ab0e241aa41ef836207ba0f5c1b103d507c60d881f0856706d415942b7836a0ada243c3b9090d12061dc848083d306c40f442f587160bd217cc38b05f1189e05f8626857706d415d42b5836a0ad215cc1b5057109360d9824c87bf0ed41ef4403876e100a202c3b7080912161dc848487470e1c1d143a5870e0e921d0c387074146861da91a0a36715ac88f513f835e44fa874c1b521d143261c590c88f87011c3e151b1806e0212392c8090e4909fe0f481ef0af609fa8d7d0a707d946b6084811e8e6f1cdc0be50eb870e43aa8d5c5490c3d1dde4048776a35316cc2ea41c783d207ac006853d038d469e898833aa34b054c09051a380b201941f651a180ca16041ef40c3818602fc01343bd875a0ef28cfc5170a554676247849b1d9d120e1dc8482a33706641b19199828e05828cbc153016e0642399c7950e6546560a5867508c213928c9c67d06ad46462d785ad0ab1201e4048806a31f463c8c88a03061a27fa8c8c32506262c828c7c32706220c8c51b518d80b200e4042517d8d961b4435444838bf2120a60ecc1d22f9462e1dc83b30971462631f83d90999461e31f84cc8907044c2414891912221b40368848a30b0fb41f8842b07bd460e0518936a3030edc2d0855886b30e241ac475f8f0e1d7a60ecc1d06420c2c5954c1d968e0c3c60e517f80920f0a8beca3d141e0c24528517b821212128bcc015003602128bbc019010945d636686aea2e701640f751718afe15ec36e516f847a0d5a153c1ad054d45b61478baca2d70ee40848482a2d319f41ac51678772120a8b2c57300a2163c03891638fd61c563ed8714a2c302b4137435b87120d6a8afc3890cfa0d6a8aec6e10c021a4a140c38d0501456e2af858ea2b306ac0448234a2af09f48aac5bb0b6e15628a9c4590df614ba8a8c3f107da10c41ef43a98dfe0ea28a7ce531c961034721514d8abe0ef28a5d099229645345e7832517a94536185831317e1452e84c8a3314460c345135149808a045a8a3c6d10d9219928a2cdb51b8e08046f45143871217ac2f7835ca2831044207905a84770e242f585ef06ad022e0d5808b04751e763ed879ca27f15b402481c6a27b15ac30f513b8a8e152434451398a7e150434450a78b02429a89bc0bd087944d61c386ff034a0e92899c6f30d5d44c637f81a5074d44be2d48385051e02b4136512d817603e2895c6f3074d44a63728396a24f06841d35125a2161bb436e51238346441a88dc6ff223544861418097018e100a3b4c08b047103f6407876881ef03f40c180f6a23f06bc02281c6a23b0a241498972a23706942975119817a03d288bcf430aca417a88ac113090d0b861c182e0a2271c443cc5111876a017c06383dea21f0b94853510d812610023b0c8230ec11cae40b872a8f431e843d9510b8cf219dc2ac51098342441e05d80faa20b16642df41ed836207b2881c0930805429e0d890a6a2030e1c37c832b075143fe82a9067081e393287ec59d08060ffc00f867f0ab143ee1c383a8a1f305cc07150f78292139a85cc0c7217143d60498404a1e70ed4140843d00ca0f7a239c67f08e613e2878d05508323932877c67502960d0a876c3890d0e1b72875c1a5075143a62fc8113056d439e05d90e5834203ca871c561037d43862bb8053079d437e0fc90dd837a436e03787430e23204438850d98b66176286bc0ef015143560838666a1a7068c37f90d188b614ba333c03f022d198e33386cb0cc5433e10981bca19b1c0c3cb50cb841a06f2864c64302660be2863c6430266132a862c17d0fa6205c39b50c38b621762860c18303020a0436b82fa824319ec27c411b8242004408d50bf876e42fa2eed0bb022d175e2eb86cd0bb942fe2d0809d080542f63428356a17704140818190a17316f421e50b7871a16f41404ff7871a09fa359c5bd08811ac635886c90d651d560da8ff68e1b1c343aa50b58ea61e9e3ed87a68f43208c3f847038e061e82859c1af038d001600280010aea0752858c7a1101e1f923d7c7f90f5d1f0e1d990b08eb3203c3ac47078e0e1f0a003c00700021f9e2b983cc8e0b1c143f347a38e0a1e8a3a7c8110e9d42c62b484b1078509ee1c6827aa15f1d3c408875a8e9b203c3a6475d90061d72856c5750b1d1c763fc871ca15704b40988026a15304bc0958026874f0e1c1d350a780ca07ba852c77f1046204a1ccc37f0731428e08382b6a13b01dc03e80268c4f1b3c366823f04fd188631385410c41426684c909d063e0c1c51b509da13230741828a50a1330c64180831714793ff62e290329fef041c2f782b69e6f409c207901c9e4b0b9419a41bd834e06f2790c1b10a920ab40f84f1f9e3e3fdc7908f37057e3ff278fcf1f05960af41648f249e430b041668f20916722cc479883d051e227a459d09911660a2c4234ff7a13a3c7e7fb82c5059e3c7a7fbcf3105863fda850c28d213f0a5c4b8509d9e4e3fc41639014a1373f2c2e29048a1330a3414b8834a12f01740308190a12b0a3414b897ca127087c130509180860f0a847c03f023d423624684971de1) (ReplayFast.packedGroup 6 0x1bec55a8c1721f20d7c8f98bf10dca06644648991014611648fd90d9170147ee14580ad23cd47e601f80a8a3cf0e648f380e2a3ef46442ed42b18d020ac28fac0b901f50ac60a682b106b947ce22c911a898743e460b8ab506be304c37184c30d9a1bfc5f8837d23e22e0411e91ed1fee2644063829717f6169c8eb51f18b520a348eb51ed817646ee11e8ff68987304c87c84c322362fc48e88991052e3f8a261cc170dc62ad428790f906be130c5f8845b13220a5c87b91d70f161afc8dd51d7a1ee2f568ed85cc8b0b1b8c28781490cde0fd434a858509cd130e371850f09860d7c0d290fb06ea0ca45f18a3317aa0e040a38671032a049434a881d10261cc43bf8163068a028405182331322115c5fd851f02fa02ac05a80f31702088c13d51d582aa13ea8e5c72b0e6d471634a91618e66207a87cc4c31806302c60950d1810603da605c4430bad300e221844b088a26445fd8083034602f407d47ff82c646fc07147c98296139a336d0f902c5130e26186fb0cda1ffc58e87c917e1232622c86fb23a1231e5f891ed163919b658e87ff17e20df48e584c306be19b23ffd11b08b2130a3e4cab503320d7c8e9899123ae028c51991d5238a01b43c8871f0e621f22336cbf1182e1b9455a819907321e44398871f0a1e2c74519866d1322028c03687c9a2c20372336c6fb156a305c0d190d08cd7110c88d45c98b4e10922c4c66f09cd130e60186cf0d9a1b7c6098b1d0de21bfc26145858f0e2072261cbf10526305c1af88c9118e2ad41be850f21ee1e343c5878f0f9220043fb86990d2a1af435f866d0cde19ac2e685c9181e110c22584450b0a16240aa899117f614ec0d180bd087e1ffc0c883c507a6182c0918c0b091e130a8f6ca3306760c847dc51eb82aa1a1c27d51dd87a610fc35cc6d7099917461a282331fed172e2e886b90b9543de0cc91ee9807304c58e91eb23da2ad41af91d31322065c051844b21ee1c6c38e872b0f1e47bc5f88377034a2f8c60191dca3df1bac1cc50f7a1ee039a8f6cc13182e1b8c8f58b1d06be2ad42878a33032a474c4c880a3089601b4073871b0e3e20043fd86950d7e17328f5cb1d052a47a68e98990a3cf1c7c3c851e581763fda8f1c03b2165478605d91c8a3bf02bc21251dd828e058a8edc7930ff9471603684ff032a300c0d28bf123aa1e4438f91c50a4d300e8cf850b1805475e14891d6a3b3068c29551d786f62fc28eac32105220e4a8e9c45b23a3068c29747278e4e1e428e2c4432389473e2d385cea39b1ecc38c51cb85260a441428c1313222e0405d823d239316cc7fb51c78b7a3fda8e2c0a301cd09be2d5826ea3871ecc21351c181ca45bc2e751bf8e3a1cba8dec7070f3546ee4008694a37313fc295475f8ebe1cfa868d0d122a60a4c60951b780aa015c0c851958e121cf28c7c17d0fc54346297844f22a643442218bfb1826264405785a701461b8c0cb918581c617348b7c7210ff945860b98162a2af005c042514d870e0ea2894c3d3099944863378802a23b02fc13d50fd822617e415c50f780da28ca879d1a9170143c60068019023d438e4008698a1bf0e3487950cb876e461213fc1b104fd43061c69156983b0edc890482d805a437a415d19d1da920a68789078904f146c8ca4823805e453240bc38522c120561c6916e9023463c60e480f852a4472404c37f22511da62cb87689007146c87b47f9830a43023f3c3af0fcd1f760d390e28fb70edc87e47d78c6a19723cac561219506e60d381b887370dfc1cd426d870a09b211bc1ab046d08e60d5823887930ebc1e443cf875e0f3a171c38305c5075e0d481d683a706a40e941d583520752137c38504dd0b7e1c182de85bb0e0c16e434187020d02138c38504e106fe0d381be8377069c0dd4235835608d20e0c1a703810aa60d682a8872f0dfc1cb439586fe0e521c9c37f0725119e1d8846687970ebc1e543cd875e0f321e8c3af07a1118e1d8846288d70ec4235446587621192271c51b09c5139e28d84e6884b147c21247398f2a1ce23c9c7950f251df63ca877c8e431e54390417d8fba05f2398c7dd0e611ec63ee87b08f731f743dc47878fba1f5a38fc7dd0e3d1c9e3ee872680171e1c005474b8f0e1d2a38bc7870e2d1c263ed87088f8b1f6c3e247f78ff21fda3dbc7f90f6d1d5e3fc87568edf20243b747c990121f22400c81710291f4e40b87d28f5b205c3d64781902e1e023b6c8170ed91f7e41187de8e17208c38547d190461f423d9c8230f651dfe411877e8ee7208c3b947ef8fde20023e7c7ef0f9d1ef640187bc8ecf200c3b347cd90221f323b2c8110ec914ee407853a8e03203c38047bf901e1efa363c8290d8d209641686c69043209436347e390561b1a3f0c8270d8d1f7e41086c68a771f7c29d473f8fc614ea39ec7e10a7505f639e817c8e771cec0be47398e7e05f239ac73902f91c2e39a817c80171c2c00547098e12002a380c701001546d602384ad07850cfe1c0833e86870e041a1434587020d12272c51b09c9130e28e84c28853147c21444238a3e108a213c51f084d11a61d88468a3270e248c943a9834a0ea28bac6d322e945ce0d89172a1230ecc848517f876645fa8c0c1b3230145a61c49168a2f70ee48bd510f8b02443a045c597011544b60d0912ca21b0edc88651158bf2445287ac3b721e9)) (q (ReplayFast.packedGroup 6 0x65c63c86e30146112c9128bad047a28cc92f8c5ca4f3028c371850f032e305c61f8295051e2d1c5d6823d03b22f8c519827d04f60bfc62e86d30b6e062405f858506ba100c63a829f09f6059c288872d18ce1dbc30382d487534a4c1d4895124f24a544d652798a1e1b8c33881470d2a20743988937237306540b043a9a52a0ea2623c66f0d29174614785cc87534a4c37f85d123721bfc295838709860ea417f86e30d16311c5688ac10ce20a8434a881910261dbc3bf90ef15ea14443108aed0c0e49e2623c6e3032e028c60b81670e62207434a8699239a181c2888c46a4fb3f1c0b045d1a5261bfc8dc85d09b930b1c6e445d1870e0ea419492970ba20a545688a450896028c0cb806d01ce46fc0b345d1852a1b8c338927d13f2112c0cd806d0d2a2074409881b0e3e1dfc3fb80e50b9a02b42d285d1154149f614a838707520bfc3718197028e19ac93e9183182d49f60cb806d02c21cb439787250e3a49f40a052978dc62a2c59c81970146305a949c4c313c22bdc9498c51252b0dd489852938a1e028c0cb8387028e19c40b1872d0e521cbc392877f0e3a0d0c1508c2f07520bfc1948a7316da01b40a081772236110c06f52918bee13e2947c12b05e94a3615090eea5170a841a1528582524a12944c10705654a1e09984cca50b14741c0863105420b843be8824a507030c140528187720edc27b527f818e0a0293ec17701c949ee31882e0a4f3130c08d8e9d05aa0a541478a8b1542471c55a8ac105422b4293ac019022d497639c87baa4b7053c0c8522d8dfe14b28e6c6710cde31328e3c32921f61b2c3668bf0a38b45840b14fc78e621e1260bc1470ce247140b14c13a2c21a4a607c23f1fed300e3c3878497c7076413e827b0dae2f8a5f8c1d905022f8e0c582fa963b11b48634ab586ea496a519c0c7238d231e382879889872f8c26188c724ba2fc41498c03163926468db80848987231c22184c3156a49745f889911466068c29686f1182e0dc47e34bfb831203ea519ca33241a2642519ca3317c7304c464899094672ad492e8bf10332305c901878d0e4a1b941b884ff1322231c221844517f6485c0d180bd0ce219bc5f18c0f071205540c8812301f606640348083163a28cc19081409323264446384430896111c6098bfb0df6430a7e3c50f1f8d3f1639581629703041c08e48c7a39a49e47e284c3245a231c9238bf1239a0a4c1468b1d170247ee0419122918f48b47e291cd0986491c93a81a30de214b428991fb017a03ec04188c6a3f7303c8e691faa4f3175c609527783461bc429752759f8a473407b922d0986491c46380831f8949ce29f854f0c4548b655a8c17098648b4939524f8486493a939d1cd09864102938c6e523e148b61b8922ca4df42a419b526d87a60fa2935c39924d3058c933c7310f21499605780e2a4c708ec2b58622a4c343cc1de525f8b4e02bc8c251fb97f644348fd4fc5a4ba2fc44c891cd1f8a0a5c1458c1317021bec86c5253830614ba8eac6ef21b13f1655a925d17e247342618fc506e20d8c60b8be323aa2e0411e915f031205540a88ff7181e16dc2de840717f647ee1fa8fdca3ab264455a925d17e2130c8e68fc506e2305c92980a10de247ec60985d90b6247545fd525d898644c292dd21f047a0e9c0bf81832439496636991baa4af060c1d3525583060e82929d1cd156a028c713525183ca493e1558026a49b09ec1108256a39b116c8e6524b8466486e0a3921aa493088c140521b86d6486a923c1a122551cee38e873aa48b1f4c3da52438d961b4435752418de219f4357523f87ea3eda91ec40f1fb148ee31d86dca4730fd491bc5ab084948d62f986dc84db16ac13641b98ac206e4919c58f24631c143a1522f8d9a0a02916d13117e148ae3f88761225e08cc12e52298d0a0d6a913c67b0a261aba912c0ad0b5246128e6c991156a473422c8c12a3ab2644261913117e22ad48ea8be306c63f2a8eac197098644c45f880af0146038c38e878f2406305c38c87b323aa16942d58b81047a46ec0c4915ea4070dc43728398a39b480c05191fb1702130c8988bf1052e065c1b1837117c6305c11e915f031246ec2d285bd17f602bc8ea91cd01c5480e261913124062fc28fdc4c322622fc414b86eb032e16a48fd922106c60dc438c871d0e3e2f8c60b87610f1e1fec33e86f1225e205c1cd85cf0d5e1aac11982050a2e08ec12c8b1d038a188a911c6ef23514886056828b01c5487e11e86c90d9a0d6c0c491baa43b46ec369835aa43719c41a252198dca485e1cc92118d2a47a6400878a8ba302ac0b985d0a3ab19f48ea51d78dd6475a8eac42507e60fd4607851323a9477e0b991e6a1e71d2c3cf44c38986477c37791e923be302c26191df0dde0dec5f89211051643ca90ac5130a55484e33a83f509cd48468ef84c30dde484455a837917c6051c1bd8bf103320d7c05180e30e361cac0ae5211815e02b45fd8b8108aa4362907c2410b45477e8ef84c3241b1bc48e9520b80fa029c07b5209a1520bea902c0b5084d477e6098ab509860de45f1814706f62fc40cc835f13220a5c87b87910e621bc48ef9205240f110c2935205956a480c29351df89fe477a901c2970dd6066405191e7015e113c5fd52018d0e13f28ffc0a7014a009a8fed0a905e9477e0518162a1f3169c8ef44c38986) (q (ReplayFast.packedGroup 6 0x11a60808468a6bb1a9c1be44698bce11a29acccd90fc54d5614781d495930db4564534b8d9e0e2c36c83870cba0cd2992d11f19e54c3e3a681d4a5130044930c01d0151459600e82b2a23f0e241c59288837f06fc889c1f503ee345a6bfc54f056935be2b98d5a9abf01bc8b1858c9ab717142c64d59851e0a5c50c4d558bda459a6a5c5ed0ab1343e01a9261037933fe01783bd222601ba674c563059a1f7601a8ce8875f0ebc6878cff0fb9340e323915a99ff340c11093048fbb0ebc3ee8d4b0ac2157c67f4d4b9a96159c68447dd875e1f7468747358eee1cd269ec297051e2e9269dc4e908fd34be9878b109a5701440384d03a69e0fb2680c54903d533e62a7861e99ef17b408484a922cd33a693081be8fbb1f746998ce387120e2c1c68cbb856a0acc2a48cb3803207c23eec7dd1af51f9e048824c8fbb1f9c6858d4f269e00d465d8d5b260a088c0f98d3f057e1f743a187050caa4ca23f3c7e70426342a3f3d34f1ab614ec68547c58a8e07c229dc57300a200b429d45718b420274126453b837a1d043a487430e061c5438283cf00e213542c743af9a1e4d3c1c5838d0ae214f42ad853f0a8215b42b481eb03e207cc02680170032016465d83bf1afe0e241c582bb1a660e241c582bb031a1b3c36c81ad0bc6133432e91670a760ebc671848f1aa90ebe3268389071a09342b98cb30b1e33e41d787e48a77178c6ac8d091ade00b416384c1091e04040df87c508cd0ebe2b983af0e0614ec3f38597083e100c6b04cb38ae6163c3f6874b07160e1c01691650fba04fc1638cb299c735646808d2f1abe00b42f182c70c9a182c98d87dc99bb087c88f4cbf80220f0a659c3351a5515c6687934f07121b3c1c586d9071a0e1c65f8cb303d207ac986804d003215242b88665057620446958d3919ba34f49aa85e719c533762538cdc99c712241e787a50e0e337425393251a7932ce6878d0326b2338c6748cb299df0e241c5933499d332fc9ac81f30d9e06140288d3b19de33dc2b9855d0c9a163c3f28703079e1304674849f0a5534ee36781851a7535a62338d538e0e1e9269dc4ab0a55338e687934f19c5340e9a5934f0d9e0e2c36c8387260a0f9c111822103e6354c6b48d3b0cca340c2b990990caa15842c7935b8fda1d2c0dd5359a36a4d5e36781850a554d5669c84c11a794d4e2ae864d22c94d46332914a99b3147c05a817c99a7249c186892a8e2301c43888ccd8e8606f265fd34f07120e2c1c6917f0786003400780110052011c01e804303d207c40f985470a92093465f86d9031a13348b3838907160aec67183af19de32cc6668cd319b233a42b08051034e0224080935103791f163e28748a6a31c243a4534f87160e349a6c58100ca07c29a5c44326931b3c0c2852ea68f0ffc2008547002e07c29a2c01701514d0e21590bea68349840e0533f8ae60f2299ec4e921e94cee2b4933a8c131d1c3f78608a67712ac848533998f20c4c60d533797de0a2c5bf53358bde0ad2999c36317c94cc6257811aa65f007408e4aa795522a9c1b28ab6a65b15cc995c051079d4ca62b9915aa64f179c992c10108cd4c8e01c9321895246b298fc6cf0db2198298ec1c10c164c6e3f78746a6334c2c19953178ad24c5601e83c2a627178c30553118bda45ea987d30f06120c3c513530f93fa0c2c58a530d87160e1c198530b8d9e1b6432e530980764c1e2b590b2a60b0e2c1c6930380b207a22e8c5a90ba14c061b78808a5ff0e0433887dea5fb0d94094863105420c04170880925f71dcc3c451e78dd6067c14b91e6a1e743cc0de52f9836606c413e52f788fa133a91ac5f724694bd63388694981f009c0618c0ea5e7028c0cb8162a5e31bec0d1845d0a594bbe309861b22a94bb67fb8281048207742ac52eb8d96133291bc0b5246d4ba636586d70ba94b9e22885d6a5cb055434384f8a5c71bb430b8660a5c31bdc33040b9816e02e401352df828e19c41a152dd86f2457a916c1a524594b6e32082fca5b318c409482e2a5af0684964c32f25914b562878c16a5a71e0441052d194ee305c52252cf9fd637a41058f5ca59b083c78c52cb8ace0ef2964c6f921f54b1e963821704123d72963cf1b04223faa962d2c5258e3cb41058fbca58f08641098f14a58b36f46e9820d1b49305e1b58c16a58742ac26652c18c5a0c4c32b52bf8626049495ec62d05c54aee95d90330ca2422a95dc64d0caa40d2952c14706d619c495251cf8b16473a95cc133099d4ade8a7914120d90436088810d03214ad623684c6a56719c43378c4aa56306741b786e5062e0e5a957c1d905054ab62de80c7087d4aae1f1822aa4f704a493d52a987c608c278fd2891e3d4a9e3c0878aa54b1dfc1a252a38cea1f22950c5ef0c4544be0cf912f0dd61d843c4839aa53f05242808160a53b065c37180a3244919b60cb871f0e6219b294dc23d06b54a66094863102fa1dec170473b8e76038a949c46d099503360a38381032e4a4c0ae80cd01a24a5e39a872502814a4e39687290e4a1c2c0678140a4f349e40a782b2a523013c0eb527f8b7a49fa93cd0e925220ad292fc6ff0a551eae2b691b48753130c1d489bb18f22b7c22580a30a1e1b8c0cb8c17187e497c1479279175a08f45198c5d015e169c2c28c750d0e05541ae90e909fa0fcc20d84250f661eaa92fc9bb15be) (ReplayFast.packedGroup 6 0x438aa59d0fd097152c626b89b2a95f186ca1254ad88b2175aa55c51b25a50d063b98340a953007400c80c886831dfc16e82650681529e09982fc9ce7082c73954a588b648b2a51c12701994b4e1c192d2964f04940938b26a9430764114465f8656197aa4fcea71cd94eee9dd806ea93b26744d581252881526ea1a937a9b9736ac1638dcaa93305fc27c5497864a0c2c61754958a2e12f26f0c12d090936a66f08219041a36a2a49c12527e13d4627d84f5029e459a6f0cf5104163782402c80110094f969f28e729dbb3b7473454678246519aa48c51309f5523e11581d9066a08c2a46c45723a1522e943948987a616faa43c10f0321438e871878aa90b42fca41cf371c755206132937b215e1da2a3fc155029a1212a3ec44f223551ee09982faa61f4c3c3a05479a82a1d02826c60120994dee2bb937aa8ef06042975475a0de333672a840f20b90d2608783488ecb1d946665473833220261b88808a8e31f4c3c54d9f829247146234d919b22367aa37c45b208105a6a36816582ca05a40b3546d8c021b8c398881d0d3151ae27f925ea8d30b1c7175467878a1332a32c6a724bd518e8d0911104f5518610b81fd1e19517ea2f9461124a0c1c493546186260c7c4c0545f933e130c1828936a8bb2db418f8b1aa8b7516c2618bd3062628c2a2dd45b063e0c1c51d545b985e0c145394ffd9ffa40aaa2cc327149d018603081eea8af28345a2830b16515156288925ea8a743f417e54519e86385c2078f4ca89f28345b684d516c151367a184151c2d512e0aa835ca89301940f6543380c250caa15c0bf28554bee374819d25f5509636986cd28494ebe30093ae87530ea4657434986920ae2a23c76f0e59470e05791c2a88b0fd472554439272135c4e8543fa87e3bb2a20c2a127e150fe2e28efca87b1b3436b8664a31f18b4092918e9e473d541608f22a87718842b754399046046aa1bd0af03a950d63a987a721c150ce17581eea8633d742e28f52a5f74afc97d8396a85f1c0c1e7542d88b6448aa15c09104f550a62ba858ca80f10b485f9406a82b1d643b4480ba82a202aa13c18b01e5509628b86a8a847068487d542188a603eaa0fc0d11c09507636686d70cb9451610c9144a837076417d5419885a42faa0bc0bb04f550563fb85c6a827504ca0a8319062e29caa0ac4c3064a28c2a09cc7917de0c7c5275411968a2db41928a0ca81f09d42df540d881e38faa05c17f031203caa04d05f20e2103c72c54078b7e4474201540584ca4ef485793a28e1f00bc02793a30e1e01ba935c42d22051e7e02787970f3e1e643a687170e0a49aa86fd11121bd303e97c8c0ea5db455497652998a3a4a62928c1b524a1500e1479224a803166420253f58c764fd20e9c20103a54a76225929ca3e31bac8f84c1d871a307297bc49b27f533661c28cd8a25f0a5c8975239816a48e2909c14b242548860cf9220838f06bc0e350cf805a433a948c2072521360e01a8d82a5bf18ec97b520386d64b7a8cfc1992405208e378919e875b0eb4411476983561da2988c4a926214ffe0bf818901f14ff69628209042e36aa9fdc56307794fe62748404a7ef011408c53f58aae1554855802707b613329f9d0bb023d4a1e3219286a7e318b417053ef847a4e0a9f6c599080d4fae02f8190a7d34b14966c21504364b32214c0b50b5610a29f3c57503a93a9e77782c71d4d3b7675282c71db94f9675582c71dfd444e88983aea7c748d415c53e1817a0642432c1b1076a1604885486390c621942ac53df8332067c0ce891ea7bb0a8416a53db86f6491a9ecc5b50ab14f5e369843c884f02bc22485a7084d497e0d2925ea7ab1b3436986a8a7a71bb432e53d1997e12029e7c5ed090d039614a80e4a79b17bc9b153cb8bde187a9e4c56b043e42ca9e3c00107794f1611e92dca78715a484847958f3e1d2c3ca50d7806e024486b53c184424c229dfc21f227d45ce11191728e1f1d3438753bd835609943b453bb8e2e1ea29dcc2e50569356e2b0820d1ab54ede12a86aa83a715d413282db03a54ed615b835ca76707cc89f53b1918e456a9d7c60519354eb600e8116a7570b940f4482d809e20b29d4c76f0f054e9e0838116a74b00c43ca5233a46606f28bfc56d22fd0aa608082a8a74715d4027820703a9433e2b090cea74315840de539f8d4e189292ed25d08494e762af82130b1d4e6e8d083eca73317bc9cbc10705714e5611291e2879b014c2bb83cc9907320c26a8c7e997f150465f53938a9e121a9c8c33d06f94e3e04e85a1080d4e362f782b884db02d413652d38cea4b4c946538b8dd60e529c4d1e90d254e1e16c8336a70b09940ea5355820e452288ac3b9222949ae2c6935500dd477e287844b0146065c3718371052e477c93553838d0e05541ad52178dca19bc90b53818dea19929bfc655040a163a9bec2e51e420ada9bdc05303a94de63c083429b2336441638d8a8ba71b5c2e953778c9a13629bac67b09e94dce2a481eea6e31684202536fa46206f29b6d0c7056d4dae2b9805107994da617281eea6cf19f435552918aea4a429b2c5730b1d4d8e17282b6a573190c95c4d83806200b46c152cb848605441aa51958ace00d40de41cf83ea06f20e6c035259506fe2b38035037e0eba0d4c1a9039a073c8ca5361833249aa9a0c567006a4d029afc2db1a7d)))) (q (q (ReplayFast.packedGroup 6 0x193481655f7a96257d64e695f3851a25d2adad0952b6a57c61bd9130ab6b42541c795a9014257c40cd9131034a0d7c1ba83a9051e497c27f95b4abe3130c4a889e5032a4534898832906ea267c4d695ef8542497c27f94ea995732ac4de53b78da61b349db55c7846208a402c9542971f571c14b8b8eabdb565401351bfa37e037aaf5c11b275e188475e55e994260a3c51855e7851e2e42af2c31f1ab1578e14b828b153e57861b68eb0abbf4a24333552d852e0a2c3748a9f2aa6135c0a1814917722f0c288952d09f15776a8695db851a24f2aecc3d3250d575e26a95aeabab044c24255d38a261aa2ae8d5d12ba626ec18f892aaba70c5c18c8936aba3130c4c283251249571eae38c1aab9f2b74ae6c28f1529572e63d828f175d572628792f2ab6f2654adb899c99a75724669832506262652ae4c9bb126e0c2c4cf55c7851e2e1aae2c6010c0a2742959d2b31249570e1bd9132ab831dcc93d55bfab7e0dbc1b8893eab7f254c1b68992ab7b05fc29655bb89ae2e92adcc6e90dce26e25c7c28b171d56de146896eaa3354644b65337a66e0a5c1478b76aa33263c1468984a567135c4c44cab92fe0a344f14c8f89fe0594a8c87290e6214443d9881d191e4acc8ae4c8f9792323c91c8caaa6b34d640928bd2ab6b2a845cf95b5179526665478b75182e2e0a1a0c6010681202e2d286d72b6e13544cc84cd024651044a08953101624faa20c6e7032a56e40b2872d28da1ddc4d09441135d56e64c98c17130526664ec898b10162662adbc951135a27940ca95b58dc6305aad9c28b16fe1ba417f84d709aa0cd45dc95a72aa62c740a48bc2ab630a3449e896d12ea25dc58e9553029225e2ad7d5a722db45b44bb55a7ab4e0a3c1458c6cab4f2e9c14b8bbea2db26d414689d4a12b569c84a8c7905162f1a84ad09522d9569ead389e0ab5b28ec1478a14ab5329cc50f828f126d3566ad48d5912560a3449155ab9372263ca86894eab53293c49a828b1439569e84a89baa9d31b5ca7493d8ab4b4a249a280a9026a54f2ad1c1090965568687e93990969567e009801f015156760c082faa68b00349a2559ba5120ae2154c5e30551532e28f94ca84e302d41385599854253aaacbc367187d0d063388340ab2b1b6cac9c10b290d564657c8bc9191e5644629535996fe2acc5fc8bd3182a4d645f055918702051c0ca851f2b214d661c28195028e1b849ac5591816a4a5aac7c1a3017a115c07c52a5a54a1e22ac6c6eb072d52ce9c694b2ab170be411182fca6b319c4316851f26b156268638334ab0f1ba41cb5585824a0b72ac1c6230d51560636691d2aaff15e41ef557d881e3b4a413cbeb17b22fb44138be8aae317bc15b556faae25524ab7557b817a10eaaa5d54b17de30f41b38adcaaf30b1c75655778da6094c1ac956ca92f014486ec02d21b90c3651d830d149d4ce6a4b9338aaeb552cab555738226132aab8cab317de0dc460a556f98f60dcc56e556d8b360932a13c181284d556629e9558aad731ec56e836b187955a630294c514c54b0ea7092c2aacf0d841b6836f15a5540e0c09502aacb0cd410f82fca9bf17bca6f5563838a15baab0c1b3035e096aaafc5bf0b36096a8a8d1510af20fb2aaec36d2a1a499c0b3555b84ba0d6412655598a7e16faaabcc1506e22acaaaac149028e3132aa9c19906da5434933815caaa31edc397526983320db4934950caa9f0db41b08ad0aa9b2a3c1b88b82aa97552c559836317c1552e1b68361159d5526aa2828d2a8f0db41b78aa2aa8b0db41b78af8aa871b6c36986cd2a6d55061ae837caa6b166420154f9aa6a53e2a9fc5ef227954f636d953b811e02340c85539854249eaa9bd17103e154d62bd822eaa6718b4a774bfb82fe2feaa98c109022d537ea6f84b8aa5f0c7c58a552d88da13545df552b89ae2ee2a80c1812a0154a685292f4aa4f2e4ca838b8caa4b02f40419420aa0f19bc28381492a0d548e1898b72aa43135c4e6551f89ae3192a8ed1fb141d546e02b8134aa3327346228c810a3e53faa8bc51724bd202e316880aaa2b135c4cb5513902651ac97a551190720c4c418550f8f721e42a86c19906da0e5a23cc4790bf50d0609293dd05420d043b5550b8a92153c2df55098302454aa76c51f242619d4a76550782c245868b0915caa0b06042655503831603eaa80c18b01f153fe1b380cca9fb11bc26554fb82fe0e9aa60c50d298153e60f8822e90171b9c300880b0cad53de0a3836702c153d6150900aa9e706c40da82f6a91704cca4554f1a1fa431aa45d189291553be97f867106d6204c34954ed8fa62082a75d20306d6051c93e50db805a436c86754e987a653529ecc5b927b1539e3c6876f05a9503681e940d206d539677a848d1da5538e0d292c8a84b4bbca1251fb88b647ea703c0a31c0d53861dc83b5098d537e0da83b90bf2156235cc1810d71471e19491c70ff307643fc54dd87be0fb2a6dc1b30362505aa6cc5ed0c45535e3538620a9ab11bc26353fd8ab211bc8634215a7fa085496254d3801a07c2a68c5ff0d25533e302860116b95336409915ca9970fd492e54c9862e130a6f0c4cd1bc2131aa63d213248a48e2a62c5ff0c0228aaa61c66f0292530634994bfa2c20582a5ec607098552ee30085ff162d52e628486070d3152de3bb82e0a96b1b84958836f0c02) (ReplayFast.packedGroup 6 0x51b40b047818b4a0e0c189862d1332267c4d68af9159e1b84150867129261dd43bb87810fc205d41a149ad83361b1462984d72a0e3114a2a8c4a8d8b049418986c4933f2acc5bf8be1182a051c86d87292b91266631685a50dce0a3c4cc8a8f1526135c54c945529562a724ccc28f0336267c26b89992a0e497c27f946d02c2051c5cb85111735266614786e70336497c27f80a31331267e092831317062e84362c2a1028e53fca4986c126f21dd21d4d5a90752579c61743a989860e3c362828f034a0ea2362c125060a2e7c5508bcb0542480ca7f87830d8a52da1a0c5a528be267c1a08935124e247c492892912721b9c1c1862d054219c40bcd2030f061e043bb882102f24fc21a0c99f068225044c089a1032a541c4cd94552a290d064cf945f135a263c4bd89ab0682278a4d6c5a5133e18b437384d724be26b4770893f1292250c28894ab12993b8627f81951dc251b4a838161028e269428889a89dc31b9c4b6898321b6204c97a49ad8c5a264ca2189af0a2252ac4ef499fab52130c4cf8951135a279469ec1952bdd0746ac086d3212a35645c7831303a24cdc96084d709aa569c77085171a7a53a463252c183a24cdc19a95811ab2066c84a8b8f062609ac1af86d309aa569c77084ff25825804af586e10c021444a7495cf298631caa74c28b2a5a028c54f52c183360a5c14795332b9e572c28895071751436e3b9877f257e099490d41d1ab02356484a826b06be07cc19a84d703a213548b68ee10a2e57d2770c6cd0dae149c2958181099a0f6c1f28ee083a3202c5c783132b720494a8c84d7195657dc30094e92b5626e44bd878d25f61c943b7880703a2050416b90db258153a630090351b9e53d48188e31895e3aea6e7c28d296a143c49e4d37aa52486a135c1672b0244c484a8d59171e0c4c19a826b266e34dc6e784d72936046caf18c649b9f059cac09131212a35645c7833504d64cdc69b83130dae5804ab795eb0c0238c480a80d101aa373c80784d52b4e0f94ae394d5227934de89886d30d9a0a5cae784d71a7a34dc9ac95caa93b06042954d3786260dcc0518e3084d756048988b8f024a425418983830da65464adc880b29d256ac4dc894f12f61e343c4836d0eee4bec69b9493293a09ac385829f02860d62a74d5812262425426b94e929365692a74d581226242545c7951909aa45b418984d71166059c65595f70c02558413081c529d2542c30f9034ab4b57cc4d94b8f971e56daac8c36706d22b82aa8c4d517d554f601b80a8a9f30dcca8354f58a1e2512a57c4590a4d059e0b385d708b2059a770c33529f1192e1b283711285059e0b3866b0c95059eac095b50c963564a57816708861b3436b928909aa14bc29395a70302145c28991290996542c2424167ab021b34ada8d590c96110c05095b92ba23b84a8c880b129e26e4ad5836d0f221cc429384ff02cd3b86ac095b5295e3564aeb84bf09ae3b82a57d5811ab21b34ada95fd0c964cdc18f844301421b5c94495ff0cce5804add86012c0657ac26a852f0a4e569c0c084cb094240d28e1c5c52115192e32595f12b0256d432594f51ab2066c45980a10b4a1b5cacf84d709aa569ca9e835f04aa0de48e194af250e04cc86383c507a643f417c95b32b9e2eac61e8c5b028e4814aa8815ca95f0cd4ae351c38336169436b8297051e34f4ae78b95104652bc0a3818129d205742668ba30e520f148e1553daa7a56046ac86cd2b6a4cdc18f80a10da654b49ac8c64aa7b526c69e54f5ab0256d432595d12b7254646ac80a10dae135c26a916d1dc2253c4dc89cd1046554c0c081492526276a770d58122da56d494486672ba256e405094f52b624a1c8638945136615e41e9846d0a2e26c488289b707ea141477054f5ab025744969549b8da61b349acc5170d5d4b4e19a8eba991f34f4a9e8c64901706740ca89448c97202cb02864b2b0244c41ba8255229a0ca40d295e92b6a07cc2d293452512550c33382b3045600dcad284bf24be446c27f844f07ca542caac861f1dba323c52189f714ae29d451d851f0dc253d2647d3e5051e526a325d5812b6a202cb029607033602840f985a50dae4d14944866709ae13548a69131034a497c88d832906be09541ba84ff2a8608ac1598069006e0f94ad2844f099a542caac81230c3e58249ac959127ca1b843258c8f15ce2b3c5758abf0a3e4b4c2888af2ac131b9c147899927ca3b74a4dc64d29363e5ab03c2ff22995816ac08d592b6a202c99b831f2512199cadd8ebb2c0702846ac93372bfe5804ab7819b09ae1354ad395b32b9e319458e950718e556ce14595b3153d57fe14b95cb2bfe573ab00d5cb05162f22addd5811ab256d499b831f01421b4c19a952d2b8e572cae7825506e63ac2a9ec28b177154ce14b828f2b75202eafe95812b6a44c41ba825506be453419482ff034a02842d293452512550c159822b006e02a4a9e925f2236048c27f844f07ca202c49a892d123e2494493893912521b9c28f94f58c0254ca405d5592a16187c2d296011016253c4d59359133a51060ca959890175104405893f1286250432694f4ac03278ca208952abff143c0b455f5abea26caafed5fd2b025744aef8ebaabfb5604ada8d592bbe13548b68cab2a32180419a928707a6542caac861f1e0157ee047835a82d30dcc0b455f9a052)) (q (ReplayFast.packedGroup 6 0x17ac2f486dcabff15ac31255fd8cfa0d72afbd0f50d0a16841ad426f816a09ba86cc6fb08ba4362afac6350c661562af9c5a708921732af6c35f226157ae3219452abd3068c37f90faabcf145c29355e38c6e1972894c3d32252062c21f55dd852e5152aeac67b0cee1b449e986170c2a37841ec910aab9f185c9e955cb8dda1aa2ae4c44f07a64ab2adcc01f080954ce30793d280eb18dc266407380ea00040394f038dee323e227852692ab2554585896705162d12108cc8f2be907dea9981f70422081478155838afa1b72a8cc53f0a9e560aa67d4cf2b714cde112913e96074cdca8c495596060a5c146895496072c0c147895cab8f1bdc29555838cf2560aaddd2f9004e030c02c8280ab73130c5ad860716e156de5a38969052e2db27b8c1f504123dc29e7c4bd279e12d2adac19f073156ce2f6847ea9eb53d474b55b18892479aa99cfbd2a663c529c4c36f0dca4e2495855ad8b3a0ffaa29c133250e431c96f94528fcf1f9c12c55ab836e0982ad4c6c90da21972ad3c6d30d921752ad2c26d246e1ee43b155818dee14ba5eac6eb17aa0e52ab7c6f50bb555961fa85a70dc6140c33785c70ff61e1c3dc84e72abf05cc212552d876a54b2aa4ca7f16920dac596551584ea545294ec28f25393d662cd8f589eef159c7bb452d8de214b2405c19b101553f631d94fca92319eca4854938626524aa6ac63b29a948162d59204a5ef00bc97b547b8dee474aa24c64328f54b7e2c09448a4d71664935525d825a4b7a912c51f24b9454622592249ed34de48a841f79ed207dc78c553383f63d8aa96c5790ab143fe1a890feaa5740ac80e84151c7554a607783e8aa4f194432a8fecaa433a4424d8e9ca33b16641ff435186a2102c20a905086a3390c2048e4a813302641a8810f02ad20ae415919d2a3f123477b47278e4e0e4aa8ac0591bad541e0c384f8a9eb3a7424e8e90a9d30a141498bb8a233068c22b9118a887116c07b540f8292051c59a51ef817603ca3afc5970ebe1da28edc49f22fd374e6e994549eb315eca074f0d9b8e084c78d4da19b423e4c7ae81f91bd136866d08dad03f636d26d0c2131b4110c62bc84310b7d3bc68f78dd3a3b6510a6d9c499091e3bc2387c2650e1d36be5828b3f051a2d626d5c82b233a12347ac4da19e1e081c7ae420f8ac2422a101c203041e36ac6d082051b49083e107821103ee36ca107cdaf1ba5080ea74821b0406083c78654e9a9d23c141038f2ca9d3084c0fc8f709eef157c7ae4f358ac2159c82e4f0788123e126ebc57b03d936be0fd8dae837315d40fd81b88e1f081c387460d8bc618326e2c03f094646b26d8cdc50422368a6d3cf071bae369c0fd8db09e0f3ddc79a82071e0d3dde0fc82131eed52ae1b194aa8a5b145c2965105886a4412a66d4cd20be123c82b54cd891a126c84254bf836a57b270cc051009e3862a58c5f92ba952ae0a39360a94738ec2059026a937111491c54899de2125476854558dd60e6aa21c6eb0b994fc60ca815e81eb06040c580f4a6f30ed41d983eca58308fc052825aa56f044c25c516d8ce2051c8b6529f847a0de412c44e58cde052428384e4a2db52fc34a514f833a06644fc5141877200541d9802521df045c25a50e3821217ea4d6c36f135a543286dc57929113b861b390ef1f8e4a7a724c76f27b9381e2cc842d07fd373e629954906e6573a0b8d3f102e20d0a629d601052e572a28ac5150d512e168a792b7228210648284a9da296520a4f4c1470146554a4d6c50f21c5267e09294fe93330fd472447e18c3e12e23c0c1b3035e095a325c9bd06e626120b3d4ad02cd0ea687e92b88683014c0eb41798ae2096a0b3c17902ce09ae194914c82cf560484a8d5907521e04a8f826b02f2059c3c095cf07524cdcac08d59212a0c7ca4d864b06be0de4ad7834118791e061d495811ab24254135817902ce0a2c26a95a72a56192ea4d851706f21e021d4d5811ab24254135817902ce0a5c14795cf2a664cdcac08d59212a0c7ca4d851706be0de43c08b952b5e0d0628e94a282cf56046ac826b033642540bc8167266e0ea4b00956f0c02192cae7950709aa31cc1a095a68c97066c1458a9f09aa135ca8395a717722c745e143a99ab2425499b819b052e0a3cae595cf0c020dcc26a95072b4e2ea41a0cb1d133109aeac08d59212a05e4adc83a92ba209acad5894f0f221cc4a909581212a35644dc84d522da0d044d5919b09fe1e021a0c379293509aeac08d59212a09aca58958102f235641d4864b212a145c3f0426bab0205e41d4864b04d60d046ac95192ba24254adc95dd0f221cc48cd84ff0fc3575c3c0c13302ce1b3436b9287218e149c2bc90fd08624324ab2955e8c97356484a83790c960de484a828d2936135c4ba464ba93652c21d4d5811ab2202c84a8179195654641d4894f2ade135c4e6950709aa276c58e916c8753202c36b834106e6541c26a916d0266373c4db84d7252626ca1a0d5db128909ae85089a283a3192c4a2836b134505e60b395810b4a09ac1af81d106ea0dec1a083a90f0257a4ad683830c5a0c1c3f089f7148629d415086710dc205e23f0c28f13d2285c51082a10ce2480c92f877f09fe53323c0c19b0f021f845e98abf18621804a838c2b28aa266608d86211c0d1f860cd828f15222dcc5c28b93028e549ca2a8b890a1a) (q (ReplayFast.packedGroup 6 0x58d628789f2ac67013c67fc55f19fd58be29e85490c494e1e3239386ac4f0da40b85625865618e433256138c0e29daa5dd4bb163d581620b8e42ab7b417420a907c85b70a1416d555dac263b5280dc5670ac2406aa48c4151ea551661919458a0df29cc1908c78992b41f4205906e94d7325426884d714d5325664a84d514c550de86390a6a7af4a1c96f9448a62b0c641b7860105a94c3e37a832d0cc9481e31c82f8a38b46442ea4f63877620a4724c4150826394a650c03902390b6e18481cb1ec50a9e2ba82db040a163c3f2874d01fa075c00482a699130c145c74c7f89824cb237eceaf092a3aa229bc043015114ce0448532829f053c08a45338a6e14cc2988239a86e08e229bc1bd0dfa1d0429b875904712b962b08213219e48c49b246fda61e06f2278c4f109de12d20b8c307054219c430081710ed64f72360c6fd0ba905c63b9877f02e11aee72487828b73060487d45b58c6e131a292c6190c221562226c38d0b761b720b7c16f089a1f0c67a416f82de1494b17910d194105d605189f482df05bc29f8525238a58ca0b7c44323ba446c292844d0d82147c0ba816f0d7614742dc85eb0bda481c62c8ae518fe14442da4c7f991231fc2fe9314a40f11342f485ed0bd6153c29284cb030e13f48e2d103194116e622191dd238a14442dc51dd8de2144c29351c58886147435d816f02ea147c360844d0a4a471430e86f70a4e13a4b1751c5a38a05fc88d85fd23ba481c288861d2b7a31fc62c8c89262a2b92903c4f90d92149a8eec5130241471629785292b021a84288861c86a3110c1f8803706a132866508d5082a7054ca484ca5806e5892532c54f0c4927d68e286928a4b299429286c9089a110c4fa85110a5205fc27c84a50b7127d629286f10dee27d264fc1a10741299628e85250df6146c6528a65193d3296b02852495e3068c29445b589f205fc29443fb8cfe15641fd84fa8a4b110c9038af10b6a14449bb85248b6b2bc42da851d194a324c22591d31391329622190c295e3110c297818103064772532d6271af927d6310844c93a7055434383588b6b16d428d816f0d761474221911b0a4e474427f89f514ca31ac57889d3180e028c609c3172ab927d627f85b5089a17f436081750d7614742898ca527ae27d4525893106e2304c97953d78b6a11342fe86c102ea05bc35d851d27ae2b649c48aae994b147422189d90896430c65253d78bfa53041b9837117d54c561b894c08b6b110c92985b4a4db0fa498a83ee9943105466545b99af2104c6a845b5889a110c2da85b924da17b41e98ca0a4db1b5c24483d31bc116e622185b88b6b110c2da85b987a610fa2dac44d088616d42b49633086a0fa22dac44d08864f5c2f686d729c216d42dc926d0ab158ce22685692c5f358c2048d50a7af1b5c65084cb086a4f5a936c48900260f0c221926cac57112c4df5605888644a636686cb225111362268d7cabcf011c1e15491829e009a9d6c00f27594ad623694d5256a1324368863f030e42ac2ac83fd09f94f5e0c3818b27ae13f2650c4c9098e062c36b843e8a4b147428d8ca129221bec64f8443223631ac22589d3034658142928528a923110ca4855bdab0218dca825211a4220e5aadcd5b90ab1149628e851b15e20dc437d8c9f0a3e3214360816f0a4a112c4e99219052654945af5491a236147428d8c6b0a4e474427f89d315e20dc4a48872b0f16467c14b94ad193d52460ba92f2a6ef1bc4af3520182aa480299ec6f10a2656f4a48467f8cfe1a0c2ac532f9aa60f2a8bdc00f265d156e021855a9a4b010485947cd8dee149a226cd810a3a34946bc84990c9a13643e687cb0f7e58ac6b9844d22f6129c67a517b8786011c67a4d258f9a11348da8cf48f9b354420a8d511b02332c69284952c561f043e693769a4b34942048d629a4b104c1f98d731af24cf4274854f22f633d2658c6f10a4d11366be8d81089a32c23f4c6f72bc5156e04980a8889b11342b6855b1a1a34942e2820d0c9a4ddc2c987cf0fd14dde9bb8499091e35e46b9962d9b8a33d29bbc51d26ed589e2e28d24889b15b46868ccb1a4a147c2e293a501aa1132658cd511962104c6bc4cb1882a35f46c085450a8614fc2ad8ccb2c661254b16962b005200bc3e087a3267e102467a8d5d196232f46b1962f0126440c01381032c4d58ce27f853f08124cf2b18c05b07d145ee251917aac5f147c28e804d00b60f2c6ae562d892a0ef48de962aa67b35e46658d63267a35cab15c51b0a3a1784231562981da4f82b13c03721ea10dc04984ed032203b405456258126009ab11c091004d58863df87caac3f0234049843ca67f147c28e933eac3b042401347bd80a20f2a226c44d0f7a1d12b0dc6f30745073e2b381ce80df00ac037475f83561d7ab0cc1a12a49585e1c586390db94dc604e9370ac2b425c0f856139cce0b1c75140df8336028c0b2872d0e5e1c9438e814102ee037ab08d4bd299e2c7a601d23505690d1633a814b2426300c1a24fc7828e486c7e392f2a63b159498e527d828e49f490d560fac1e243448e86051195583ea5e890b0c02230ab06cef92c173b4c2068ee4a97b17fca5e560980da3642b03c50f0a062ac2b02c50f0a062bc22f8c5f50be21b723b2c0bf1fed0a6e3b2829a9dc30a847704805900a4572b01c6e10ce2486c8528692ac03) (ReplayFast.packedGroup 6 0x430413d82b10185176e8a986fb030247dc2ed94fd0b6255fa3abc7571629529e1128a2709ae134c2618beb28cf1bdca1bc6370cc9500e37686ab27471b449e947578bae2fbc14a8289130a1d5c5bb50b781760a02814c63709951d5e86c8bef01062c54814858b0ead40a610e80bb205242dc5f35029a1b22fbc222947b144e020c58a84c306760c9c22d9028843b289c0418b1521b22fbc10e947b0986162c26b84d517d22fac22d9377163a57245f98bed17ce1de62229564843b072404190d9179e0cc410e8757a8f6130a10eca2701062c54187806917de162c95f87790eae116c7fe821c8ba3112c2e842a78bc60b0415353918c86529a9bfc4e929614cbe122868506b94c4612090c0a60315d49bf52f58f9e1362968d43723414a9e2768156a50b12848c244eb8b3a13ac202524da6e228cc200442f812e10bc200524b89d656b2923c64d15c9488e256811aa3db0144260932f08c9465e2b48624a30b17b48c1c4e9090945ee16382cf1d41453e76482c31d5d1cd6092873529253fee0cb80a328053fc61b190f69b3f051c1b5816297ab141c6cf43a987524322532c53f14c92a9e14b8988948b29144b58297169129161498295137921ae255917e8d2b2a9cab3959115890d9613293a2867f13a498841e586f60e9a03ec4ad22f501de0f28a7300fa1a5403b8937052e0a545288a0f156a471c1bd89f9148a28f426182b506ce0a847fd40778d2a0794539807d00ee02ec140833f248e29441498a0f03b247b451e8a4509860cd48a582b52a9e0a847f8433f80fa4f6c03b80bb050201f40f28a7306ca283c0ec8a3d06be3fdc1198a510dd647b452284c3229627e4150950d028e4a9c19f469580fa1bc403e867703ca29cc03b838d0d2a24dc14b8a5106f658043554695871a01dc03e867701763fdc22d96010d56094c1cac1a301f10d96149837b14a10796911807d80fa24dc53b81e514e647cc52886e5033e0a44507836513f253141b891831b3e4b449f78a6e86cb47cc37d835f126e29440cf8a770dca01dc4fc9183298a4b446cf823d237629bc13e84c303121a1c87681c903b242641ae8629147a4c0414f961c83cb1b8c14b829514a2283c8988375238e0d7c52284c313f228f415092030efe544a03eca7700ee02ec7fb823321b229cc0f2913114a247b4522836500f907961af807701763fdc11991ed148a01f653b89f9298a486c852963c80ef0e34436886b0d9a16f42d98a5914e6492c1af807714a2069403e80bb2846130c1ba837b148a29dc4fc86710dc653142c2869514de204c3bf921b240608cc1509417147a0bac0f2925b232e06448ff802700fe502a03ec5bd14b224dc05785b314e6112403b8a51034a492c2d289f9032e0e548c180e30e361cac5348a7706ee130c522807d10462982534c6e323090e560cb85bd14b202bc03b8a51034a492c28f85b314e61b342d286d7052a43ec1ba837b141e0bfc2618a4514ee471c1c08671028e1b8c51e82a1250a480c53487850f7205f4a33842680ef492c1af85b314e616f452c85a500ee24dc0cf963880ef54742d98a7300ee29dc26186eb24960d7c436886b05260c541ca87910e625094530837913f2453c522807d8a1653da03bd24b06be16cc53985bd14b216942228077141e0a4c5ea8315098501de4fc914f0b6629cc2de8a590d1602ec375924b06be16dc369850f0b0a29bc03b80a104a6440c968827b240205541ae81d921d101de925835f0b6629cc2de8a590b0a29bc0d180bb0da621b443591ef00ee01f40a9924d148a08f41ae827b297e0884960524d8d160e3c9c8924b8b6629cc2de8a590b4a44c452886eb2c6e29dc4fc914f06e258e449b80bb0346143c222858523ae29bc14993ef141e291496892f50142204c8f7877f24964932b1cc29708923bc2b1bd1310b7a29642db89f922ea144c28b8a6f07fe0fd4b1b811b1d8158de528963586da130ab0ec78d0eee0b7a980c38f0986452c98055b1897a4fe425c54ef8266190c86482fd03b20ceaa62ca770a1e27e2a29c4ab23c315a41e1416da67229ca073c0392c390386070816d01cd34a61c181250e71298e37281490a0e4d8252ec0af2b61290619d82fa90bf0cac0e34343868647cc52f434382d6298437c89f3034a4a545209131229a44041af837b05fe28ac51c8a6305421b8c33892030f061dfc3bb881324f6297431b852b09fe1a4c2fe865c82eb1af41a1416ba26227cc1bd837514c62904a6281470ce20d7c37089f302d624bc0cb963502e9072e33e913282e30decb0d416babd2072c9ed8a6302d629844f98329145628e41b981712c6d072e0e588c914bd072e8a68a2b140e072c50d828902d629842d493db14c61b84b1a89f32ad20dcc31083371f9a34a41ba8a4129de18a4315945314b9072e0b58a6127b6298c37096352c7208cc0d089f3070e217c43080bb1466505c7fb8ab51456531452a85a514820dcc28f817129de28e431581e514ba431c943810d23fe439c1f2912c82d758ec51592d7140e1be4b1c8233034227ccb1a8373224e0dd488090fb148228e417f81470ce20a841a187830efe1ddc409963d14be478450d81cb05ba05aca75563d8dc64bd2b1cd6392c774f6c531563993e658e41b59636ac7347cc52f96392c6a1b8c94a92f5148158e64f988130efe486cb1bd2951481))))) (q (q (q (ReplayFast.packedGroup 6 0x2d1a89cc4c3010600ec0d783e5076a327c0d0942304aa1b2c07c912d016e4b7c9048f4b16560c145074e3194a20a4c5074e2f8bb6020c98445db9c8606bc1f285d7076a38bc1108005224e38c47fe925b2296198c2b585db22722e3c98895f52a39176e01d8e4307ca38c47fe91271c5e016c0d78221000a496c8a586630ad6175c1da8d5929d24c44127823d2bea3e3c33283910dda176c5298369147d496e1da8bd3020e50fa718d1271c5e0884002801d1c8600ec0d783e50bae016c1da8e3124b65124904857d07be49fc937d0952bae356292dc3e50bae38c4a2d8e2f0442001400e8e4300760f941f180a92a55314664c8c5126ee4bf465751fda12a356426b82109c63449c7178221000a390c1f286631c6204b481486370bda11c433286ed2bfd46165188301149d44e6182830b0bb538c633185d72b021bdc29381830cca1b5c31c8281171e356458195af060a134c7188210a24f0f9488d4b91860a2e42717c03b1c5d43ce1488b1aa13756dc84d8295052626ea84dc9e1052231e2836d0a70501390e02d803b044a390c0424fa1939a3e845ac50679d7e126c7644fa3a4fe42fa7d0c29118c93e1614a8297167d390e7218f85044a0f942c09433022202ec1ca4c4186e63102088c05b01760e3401d81af076a03b4a9d8191004e0444968825114653e3e84d90409f0b390c05d95ad044a505c140824f0dae1b3432e91270675390e1128e4323c53d8e23884b89c87089401d805b1c8602127abcb0d051e25a2721c2251c8651ec19d4e4383420e1c02d822525be001400e95ad007606bc1f283e3076a390c7ab86cb0df20e7c937833704ba0bf407494869eaf4f6c0d0853d074e09541ba8f631eae0f7c31b8643066d3d8e7b180f903420df412e4f57870e008c00e80110bae0ed432e926f1eae3d8c92d91390dba10d487f4f63886e43fa7abc53d0a8214fc1ef955909961b7423d86889c8708948f1853f0a7a001400e83e500b609441278e432a024ffc893912d034203e405e86cb0d920f7cab9955a9e9b00440424e43800a0044717c05b0109306e379936697a7008c00e801123f91fae5e98a3b062e306a3caced509323b42209c49b1e01074e0418a0c800b541471785c503a6390c2af8f4b00b60ed43ca8f0f0aea16343f287eb0e9a1e7420a8e172b923c4413280050812104c1de8f4d1eb6123465280931eae154c9fc4795aa0a38bc721855f1e9600d43ca83bd0812104c244848d09363d8c2ba936f1ab53d8e7c28f911f1e46147cb4e2f83a65414721855f1e960f947a9803521e6157c7b183bd006e122408c8eec961715f431b83de83a70ed402d81af0076009ca828e430abe3d2c1f281d31f1615d47178fa10b1e1f943f587590f3a2c2c7b14fa18caa19347fe95ad210138bea8283e503a63e2c2ba8e430abe3d2c2c687eb0f3a38bc7b1c55f1c9a00cc20783bd20ce3d8c244848d093641d48c290809c5f54147a583e503a63e2c2ba8e430abe16343f28759076a016c0d7803b004e2c2e652809120ce4ef47d141d3876a016c0d78e4303a6105470e8ca51e0d074ea8285c5076a016c0d7803b004e390c1f285d71e960f8c20a81d3194a02442e2855f0aea16343f5879d0fca1d3420484131f4241b41328005077a12348348dc51dc9074e2af85750b1a1fac3ce87e50e9a43fc7b1809d012e387c13d82651616001411283bd1c76122424681d31c9e4dfc7174e43aa0a0f941f1805b076a3dfc82a8575282a3e7c0d995c91c864e947a1803b2b7a009a9d2cd5b24624e92a0ad50507c63dfc2ba83e520aa3d2c13294151e863cd46ad87e50fda1d343a58005037950561f18f7f04ca54141f290550b8a175c7a5805b076a06bc01d8027282a390c06a954f1616020c4bd5415876a016c0d7803b004e0f8c7bf857507ca175c652942b20a22c2c112901d0caa1644a0a87e4ab9306cc02d83b5006e588aadec09d21fd56b61129308aacb446c6ac554f818608fc13d550587ca0f8ca824c8999123562a8ec6f70cc95416a5f86671df952feade8e549e9707f47a54ca1821232827a5cf4b040208347874f4b9eba07d47c941fd83fa080410b81f31ee63d2c74041fd9f2607f477e81f323c614f401d805b297e35ec042914902120414081810729ef53dc19b833b272206849f083de9e9700ec1f2805b010a452408181071e9553de81483df27c20684198863905f953a61da827d146609ec98886d72afe11f40614f83a9d22e941448c649efb3df4143828513653df65d2829112e93d2e88d947b23a60ce436582fc9e8313a425c4f099e963c241008f409e9708340fa8f7c9e173c2c10681f51f053c2e7a582011e154c462a793109c2b080470a53fd876a0f649fe480f901e5414a7b551383060a02a82c287050a26e2a7bc97b05222eaa23ec3b507b204b4265847d0ab153167b88f0504023cb27b8c20d1ee152fe81982011ee53cc6796864d1e61529e36595048b6716cc0b34a4984c2024412c48bd868629222e9c6cb0ba51f7610485670fb91d5e96f90a7146643248d045db87ca176c2eb8bee8bb7176c8f1856b07ca1d5c01d805b117a47dea3d8084917b2c54261858b1fda194419d8fbc8bb70f94a538be926ee2fcc5548083130a289c0cd82210076016c45f88bd038a176c5f786e3117e22f428780a3253a305c5bb8bd9047a) (ReplayFast.packedGroup 6 0x30848fb833681b7074c00280bb01060e340bc93670222016c06d8109020e040c08280e7050215e4a7b40e781060e341f283e3076a16048b992d105da42e451996290b4244b419d811b0a4a19742b786c90bf6460206dc00500fe045a002c17907ca0f8c07380db0b8a0d440408223000a4984a5f435180b6021407380db0b8a0f8c1f28037297d036e1f2817901b604440e9805b00720214111800522360074054826104b608f408d937706f9036e07383e50bae0d4469d80db12690d4602d858d03e6039c1f185db06a202122edcf4b03e64d9c088805b076a176c8d092d1217e096c652847b2219176e0bc81d305fe0f942eb85bd018e28cc8dd823326e2446c8ee85db1372253c4d589e3254a20222edc291187a31ec56e956b0a1e3f1a2c6c0e703a605e41f285d70b1a088c4b380db01aa259c2238b4f223616f406390b914662d148dd9371166e47745b78a890dca4b522c6c0e703a60f8c002801d086e3b4c2048ee4886f49fca9a93bc81cf074c131817926ce0f8c0888e4307ca10dc0f98081044600142ed80e71cda3bac7668035037a1d0c382858d0aea39fa073c01d07ca0f8c02d83b501ce390c7a98e2f0fca1fb43a6874b037a000401a8f7b27ce414a717ce2f1ef650a48294e2f9a1e123484194291f0d176e72194310bb650fc6878489091a38ba21bc05b1e9a10dc0e9817926ce0f8c08883e500b60ed40028581010a46340078029230a46c4a5f86471cda390c106943f037a48c42c951b184c20e7419d4cf98a7e33e28c2d18d22e60bb4a19838d04c2096c120823d04e654540c8918506560dec1cf81570dba19fc278943aa30b098419d8f779eee4f4c1be4f779c620df221bc05b2361074e08883e5086e50c41f185db02f2074c002801d00223d2c9b38e4300b60ed46878489091a50fc0738e2f0b8a420a21bc17903a6001400883e500b610dc7bb8085223651ec19c4f7787ca446c7bb50df929e0a2c54f4f7782f2020c1f285d721be56bc21b833502f2074c00283d307ca020c00e83e324b611ec9448f76a1bf020c0bc81d3000a04441f285d707c6437c1978d5909a61bdc10885270a224a24893c25b26e243fa86fc08307ca175cab284d52236425269dc19d0336446c4dc443782f2074c00283e50bae308421b808306520cb4937443782f2074c0028f4b07ca175c02d843698434e443abc113218d10de0958011086e044c86391f7289d10de17e93910c72513a0e9c22325bd05e61f181111c860f942eb91271a7605e40e981f30102020c11484371ab242549a690c916060c7c26b93a71cc6343c75944378222074c11483e503b21d5c21b4bd383061b347fb443797a600740e98111045207640418081086e0d7c054826097a70ed402d81d301024d9c0138111045207641f28a4906be10dc3abd1851ff910de08881d304520724041817907a634ec89383e50bae1d5ca2d8bd3086e267449a92fb13712f4e52b8c2125f6316a3abcc8d02da278421bc4472055074e088817907a6074c96890a72192044c96f805b21fa10dc11e91b104b510de9b3811100b60ed403f81fda582009a0e9c1791a76449c1f2805b1e960014a248011010a04b42eb88111ffa2db40e984d70ead05e669d912726ce0f9402d83b502f21b5cabf85bd02ce4b7c7a58005002200749a741799a76449c9b3811107ca016c1da81fd1e9600141148011003a10dca2e90df071648245e9812b0afa0aac08783df24fe58a40bc545d886e07f408882291e96449c1f285d712aa49fc9ded0bf04f910de0fe8005003a004408882291e9634ec893936707ca175c02d83b5086e0f7c2be934fa412437e2eb8c51902230a67fe944e886f49fc21e80bd12a907f61f291a103fa42e486f92de83fb468421b92df1466027408881fd185230be797820d206530a608892c683fb429c02d8d3b26ce0f942eb83b5289e07f401390a9287e041c17c80850d96474a21bd1a1086e072469d912707ca175c04190df03b246147fe8c2f18a213546148c0898a324d45278a3b14ce067c96c877323761e24aa595869853135426b8c2918da324c97d93772a8930be03b84c313c231e46178ca32376066c2698c50a30b34ec893914aa1bf020c69d912707ca175c9374d3ba8ba02049de943d228e016c1da8d3b0dee585c607934c8fd71fac8c2830b060a2fba69dd4e907ca198c9de8581269e50f48a39367076a560437b817f0302060c33296012c2e149c31b934d21be3fdc2d085251a76045411e82b4a9d3198c1f2811b0dee12bc29354878912046aa2ed3bd287a451c85386f72c2d508e49a8291149d50564908a03052e28329dec05b022208a4002801123ed4dfe238925aa6cf06c40118004a4b704b481451398cca1bb431250758bda12127bbc40121fd3cd604e825a9c873cd47bb8f429c63183c30a85589c5f46b483a45dba0ba171482a421d8df258920fec03907ca50fa088c3e5223638bc2ed8e4307ca175c08881d303fa4f0433192bb14e5044671785db0106390c1f285d7043a478c2b5866302223d2c0028b6d289e135c096875796b2474c23882f18d96132a088c08307ca4b7c05d81110eae09441ca411181060f9496f90a707c60bc4088952a843b020c8f1856b0cc651740fe83210636087496f4e2f8bb6020c72183e51ffa38bc33192bb098644e4718831b062e)) (q (ReplayFast.packedGroup 6 0xed41db83b902520dac46f9201097623ac1e388f3253a05ac41e44bb91de143c00d889f07ea44843ea87b72472111c222883d119223ca094c021076600541db812911e6116487f88c901510f1e1da83b70b62115421c41298036227c1da83b7253a20f409488eb02d7115cabd41298036227c94e883d0b521b8c28783b70772147c2c288ef2402237cb1e881325fe233ca3d88f4803704a427a801b117e04a486c812909ea006c1dc83b702d64804477887911ee0dcc87988eb0b0a23ca0b5c12909ea006c43c88f706e60df427a8129003643cc47590d911e61114a37401ba262068400d854b02d64b2488081ef282e094c22d912c82d7005401281170aaa2ad415c854307660ee430f816b0986221448e88e710da065437e88db0542566475184ff09760f1a37ec4c30aaa150c30f83b3002a471c859955d23160f1e2aa85430c3e0ee4b07951f121505ae1af8015004a045c3c2883702d621f426b885082d7583c2aa85430c3e2ad40b588e109ae21620b5c555004a2ad415c816b078e46c443743c7828e065475782a111a6237433886e110b505ae2aa8025156a0ae487982630a8600541da83b92572471c859816b14d606540a386710dc2216c26a890282d70eccaae83b51dba15542a185510756152c1db83b910de21740b588630a1a1bf473b83c72c063bdc77385e70ace1d7a41bc5550a86187c00a8025022e462a3c2c5550a86187c00a8025022e2ad443a88cb1176215433886e1028e462c0ca88cb2c1e530446144f5a41a04a215dc513231904a627a8fc702521e1415d47e1a2f6453a3c2c2d90036152c3f081ef0f0a21c23f0c555004a150c1d9801507724534197888510a2045c26b887d0a2e1f823c2c543002a42cc8bc8da081cb066c03680e4899f1b9c26742bb82520aec27a44cf815e11242d382950b16470215dc8510aaa009455a82b910ee3dec4428877076a0ee495c84d510fd04a627a8fc7106e13fc8798555004a00541da83b9032e20ec55a812905760ae408b8785111a234445c88cd0a3e02bc1b48381028e19c40b087290e621c2c40e8123024e457446a88db0c6e133a446c555004a0ae42a183b507724ae48e38f7b22f2187c460806d1122135444648c18a8600548598025022e155415c8d91118a224e26a84c28f0b15542a18015119623748e38f7b22f2224c859861f2c110aee0948ab5106e43cc012855505b20aec3c2890111d2147c8c24785824a065c27f878511760dcc18288c123cb028c0b248c18e5a1c940a0806926f1213e0928383239646e23c2c1250706065c27f814706d65664460851f015e1c2c39492f2825320dc8798129015e2172094cab5106e13fc0948857238e45e442c814710de0dac33881970aaa00942a180150572045c42a90b31ef621b430f86e10c0236444fa80d11d3904a6879817d156a04a40a3885882fb147c42e4129956a0e0c0cb886f10b204a40be878524060a8442a41298aaa150c2a8854b076a0ee409181290992218a423c6d704f920eeaf884f4906f44c41af91f3108e43cc41f8ab506f620cc41d8837109e051c8f286e323ee210442d8195106147de2888585108947961db83b90cd219c433a884f108a1bcc1bd94fb09f946c6b1388569f8f008400a80a91f8d46a636483a6a31b0edc1dc9374a30b232c1508887004a00544378117024a0c14a7f8e8aa2e71724922880289eb305c27a4999907a111c22c8998982f1bec8d448ed8146367a467c3b5077218b431588cf257223b242dc607298113d6879883d11d623cc0108015076e0ee48c28c1710f202a442d88ef0cf6144c27a485b907a028c2d38449015e0ed41db83b907ea0524663922510b6048c09384c911d9305e47588f311ee1b8c41e8021002a0edc1dc88790152143c0518c171c96237c1fa9172933320f40108015076e4cf443c80a911de028c4cc51858336216a879c5bd21e545ce90088eea1e70ed41db80c7088142e631b94e0a1071beca575053876a0edc2d285a7088223e27e3c3b3076e2e12359c3b5076e02b405786b2914f0ed41dc8125024e234c95c89028d6723e435988a69f0f4e3487e810f02413dee195863905f206048804f778a7a15248e24f718bea11fa7aac3710d293d3634a956726653d2e8168f550592410a79dc67b2b9e1212785c011001e055a784cf09059e453a784ce77058a398269bc36b1a6d39062f884849ac3103c6b04e0f9c82383c0198f3a9c8300c401a8e409c37167c1a6824c9c2b3dc4a3094c49c133c24785840f1c1207d470a4e099c3608347044e2f9c5e2c52775c1a32b01222e4478889051a222a766c317060a2c82717cb1b051a2bf26a5c3b507b2352c8144d3b962a255c1458afc9a1f27ec14789209843544c1d341fd8ace343a0bcc17903f92026a0a8295052624aa2edc5ed0c49163637b865c83fb2fbc879898e83a72c5c14a898882f305e44c28295162905e6149829712ad04464f1829118f5039e14989b281b7508c506407f8c724b8a02dc6ed0cc9001602d83b502224d9c0e9800500fe07f400e80db000a020c0e9817907ca039c2c0910f286616340a792d10b8b493485c458d81ce05e42c0917305da074c00280bb01060e349b38111076a04340d080ed06760d448f291bb04c209047bb435184ea096a073c1d3000a02ec041807f02f2016c93f82812afe) (q (ReplayFast.packedGroup 6 0x22641fa88fe801702c41e3800b00fe538436583b5077213240c0852f08861b5c1db818b0882061c36884fd10720e0c31491d3110221ec44188871066146c1fa86e30b4e19bc05787e30f7217221d5c3b529c21b5c1db83b90992062c22081870da213f485c85550a86241447c8909121a18741fa87790c9a41c203fc51710a20eac43e400b878e538436583b5077213240c0852f088602c436b83b7031611040c386d109fa20e41c1812300fe0a7c0d681950756002c28b890511f224240a483f520a648948e980af1081002e1e3807f053e02c40d683ab29c21b2c1da83b9099206042978187076e1b4427e818b02461b5c41c90b9257213fc39c800b1236245c8e9884500374a748ef801b115d1ce61da94e10dae0edc1dc84c90316110436588fd1202474c271c83f253a477c00d88a280170654221838308b6002a1d5c489106d06b61da94e10dae0edc1dc84c9031611040c386d109fa20e41c18629217213fc01283b3002a21b4433885d10d21b9c2d394ed10b20d641af858510de145c353889f10c102c61da888d078d002e1d983b707ea383c0a4851b0756002c3ea87d90f6e1e4c39c9237015e20d4424951110ed002e0a481ad1006138c35f8101264e48943e380b10166002a446c3b92a1213221e3c87f078e240c2aa85430aa2152c43184d7122651ec421816b08b2113c488845791f6112444681970146115a446c297051e224222bc5a7015e29a407189150e320aec3d9890f07ea17221e3c88d11760f1c48989150dc20d7c27f851110fe243c337814908ae210c0cb80a313ea18044624457922a0ecc1db88c91222161487f845711f50f1e44688bb122a0d7c27f86f70a2221fc48783c7029223ec1fa8585224224443ec88c90e664bcc42148bb87660ee4353883b0971223643f84ff226204a44468517122922362aa85430aa2152c1b888c510c64ac4933888c91670dc48dc9267256122661da83b707722262455c4d310f9226683484c120c1224600d88aa878f43cca4683c71156210c94e891080ff01fc130488588963fea0afc0a302bd21de00d94732b0e0d8c8dd88e890af0fd48904839876a0ee4264818129c21b2c85c92b910ae236c26b88d322a6474c28b88d9107221dc46e91df253a006c44c4693876a0ee4264818b076e538436b8441030e1b4427e818102461b2c95c8693106e219c42b885d0706454c29791d310d2214422188310b4e05241fa8197015e489241bc3b5077213240c583b729c21b5c22081870da213f436590b9004a005426b891911fe474c08c88851092028c1fa8dfc8d270ed41dc84c9030e0edca7086d109fa062c36590b92572234c4858861120a0e0c28d91d310fa21040ca81490d661cd203fc4ff07660ed41db83b906be224403f92b929c2132485c86d1030e20ec27e86930d4e12e4469890b10c22414a49877b0e6221f40a491b88d2715542a183b30772187c25c88d312162184482890d2c1e524c33786e10d2620043ba407f912201fc459890b120620dc1da83b928f621f442080a31c0213046fd48b3912201fc48184d510c101fe0128015022e01fa446c3b70772466c40f88e32402243a40fc1990292058203fc07f05fe22342aa8543231617f4353861f103e22cc46081291176243c48d88d724f61dcc3c49473110122ce446807f231617f435385550a86187c17f835f116604a4460c32f26f251ec8bc481f85fe0d7c27f832b0252207c45dc3b7077248041be48b389fe137440fc81f110e21bc48d814905aa511c8dc481f903e19bc44094e728e5207e37293890d26214440f879328e521e6337938880ff22342aa85430aa2152c03f8863076a22cc43c88c11176230c2078dfa91870ed41db8ed6918313041d983b707723804767840f1dbd22ce1d983b7077222cc46084c120d63944207905891830ecc1da83b720c6391c207904e91670ecc1da83b71166230416690211c6a103c80b48c187660ed41db8f391e8a103c70648b387660edc1dc84c111820b344598f3e91830ecc1db83b9204a38dc207901880ff15542a1883b231617f4353861f00fe20ec46083b507723aa42608ea4918320ec8c585550a861a9c30f8025056e22e631c951c80ff223427f8555004a0edc1dc88b9056e0ae403f9201122a243c3379389229a04a245cc88d004a005408b8e9f062e0c14094821d11a9223641d88b91122223245fc4d5121522e644885550a861a9c43c861f217223141da88b9098222ec9a08e6891770ecc1da8eca91730ee41d98ecf076e0ee49a088b39c26103c7a44891891200941d980150772224444fc1191055224624485550a864e7a446d18b118521e6257883690eb18e417b48718cc6130a235c51d0a3611aa42ac165032e46fa41ecf551e9920ee0128015022d20de0128015023114ce01885328f0b1be41d1475f89721a9c25a46fd8c724c3a330d0cd077913d636886c90cc10d062bb834089bf1b4435541f79c2a07da094c4df0252483447b44df89be008400a80a889bf20f437e812911ee0aec477801b09ea22cc1db83b90ebe389426f8e288ebf1d7c00d84f5116638aa3afc12911ee0aec477801b09ea22cc479889f107a02b427f88790896065c0a480e30e361cac0af46fd814621e227ac12911ee0f1c4cc88ea89770fd43da87ad083505ae1d983b507d104a643c801b113e) (ReplayFast.packedGroup 6 0x32921fdc00b07f519fe005867e914f002c95a48a5801647120a9c00b02a5228e00595ba9143002caea489f801657d244ec00b2411226e005924e9133002c9ec48978016509244ac00b25dd22460058c0e8173002c05c488d80164bb2445c00b22a922260059250910f002c8ff488380164642440c00b218121fe005912490fb002c885487b801642a243cc00b215521de005909c804f002c013455980161562439c37128e647a434b468f8a06169c371866f02fa207434741758f1a1e243bb877f02e91d9685f924d233a1d9230ec5e30c3921be89b83de840b0ebc684820519f920de2a0883690671b8c41948578a06215a41ec38f10791f263e4888a90db0d7c784486986e2298a28ac67b0a29073e01a81ce90cf01a49f44863812255da430c19f2bb92176319953282df05bc673485b82de347242cc16f1a89214e0b78d6a90a305bc6b3484982de34c2422c16f1a09210e0b78d6c908305bc6b240c38016098c00f80c2907f0e0c8c7483b86d645b241cc6e513591b161b386c4906f1524a6f48358a0e530a419c28f22a120c60ce8c12905f0e0c94c480f86c25642404c30b25f51f8e51994628f93007c142828911e11f1e37892268f031e441c946ad865e1e122aac14710b5154e36692568a9b09ec366818321f5151624384b6892b19c428183f50f9100860cf802088bb112c534401f803e0e96a6d83f6823f0fd48b9401f8546007c00583f7074a117497886fb0aae06d401181af0a8a154c2a680130a2e1a9c28990c3114a047c1e18895115a56e424288a12aba0fd477384951dbd007e45b8873003e22541be87810aaa22b21fbd59f2ac10e961d283f687f319ec35643f7803e22dc439889507ee1e443988781115a155444d837d07f11e0600f889d0292141c45988528b73141c40f43f9803e22741b88199028e0574050878087ef007c44e92b110a50e96458887307f20de444d8147003e22741d286eb10a60fdc050956087f321cc0da81b32326226c0a388b1074a007c44e86eb035e095c050885307ef007c44e819902ba1cac3c58397062e22521d2c01f113a06d40d9835f2326226c1b08894803f069400f8025116d007e439889510a606541d28897003e57bc44d43a590a606d40d8939111520e9419584d511690e960da81b1054b0bdc17a86cb0b710a8e0d781b304b105d60ba82e083530d540bf91a906ad007e0da81b306ea464c1aa817f03120d5c36483a5035222dc3e381b1030e1b4417e889710e622541b98555115a141c00f41a9870e004c2ee401f912a20bc2ab81b5035e151400f81b100263b0c7648ea11cca39ec275861f28a60a941518ec1065e3afc1fb83f9111200d42b381a88f8f21cc44a8373036a008c0d78013022e45ec732455582aa155234cceb7091a3aca34bc6990d6a1a5a3dbc5bd2a691e0e30b93a28e73024c8fc46c78aea15840fd858e8d6718d42c146938f862e1230ec2c7263916261b58bf28aab06d40d9868706b9154640789548a97152c1b7836d15dd152e60283711559039e7d08f8501ce258206dc80901b5150e22584451259138e00586110c324bb2233c32f02e1115e37a865c888342bc04543c78c720bea1dcc70b0e5205721dbc6f906ea0e8a1d9c3810dce0eca1dac325033a57721d9c5a729d90eae8589364857716cc2ea41e59cba3a0c1638e88835b0c6c19384c282fb1ee43c3844507ea557c2c4416b864a51ca00ac36b2331002e1da83b9002a13240c0800b29c204a6365852a823352dc3c140258de60792010c5a72c7100560058025076600541dc90ef0042002c01283b3002a0ee4481811900ff4234768848b1d9d00860058025002a00848a0811924be1bdca3d83c71e0604a4295852727be0dfc0bf818308864a0403f84d3024e21f44848905108223e482986b30292532a03fc86710c201fc42e402180160ecc1dc802110da13440b588608043002c1d983b9004205ae41d84b48043134c45f400b8016008400a80a907660ed422d83e880ff0edc1dc846107ea3b7a00dd62108cd002e03f801b0a22145c00584ff0aaa00942a185510a9600548598117231617f489e90b929c6218c48a890f118a21e4094407f803601fc85c947b078e210c0b58911089e115c43f407f876a0edc1dc817d1206218448594e1099220e445386cb0da21b5c0c3818103160e0c29791d309fa454c22084431082241448488f903361acc82983f5075648940a4807e82fb05f4489883710d905f62aa85430aa2152c1da83b70772135c43194e1099220e41e386290d961b4436b81870302062c1c188690a5e474c27e84410dce110c418886710ba05f41fa80af0b4e17243db86c70cde21bc349807f053e06b2058c26104b60dd4126400b8016006e1e3861d016251ec0b58443089e1ce415d85170a22006c43d88fd09c6240200dc01b0f8e211200dc01b0f8f0fd444c401b9102246c00d89168577049c269851d09fe0edc1dc89091156210447c8197014602bc2d387c7120a480415d88e1121a0e040a391cb11d91f1e0a483f5198e489239cc61d016251ec0b5844f1062217439c8861002a00941d983b90232539239cc3b70a22214443380a3288918761d983b709a21354430851110ce43fc227889907ea21721e3c3b3076a0f1a058c86d09a6242c28880b112310f1e22c83e881630ecc1db90ff089e)))) (q (q (ReplayFast.packedGroup 6 0x213e0ca884e9a97352c03a512d832a530279dc6d11e751cd61c187349fbb1b9c8e74e2786d6580a712c36b24f9226e0da889a9c4338847dc491d9c4a24747ee840f1c4d44961678ebc8813409c204902a9df7125c24d8efa9efb3df48928b3e9ddf3bbc75a512592c20a2c5825121832a53e2889d2df07dd442e17c94f310f543ce7a2837c9e9b3d340d882f4a1df096c7db824ca1b338b47f184151fb109c63b087b304e248dc11983f30b453ede12d834704c138867db840b1c4131a6634837315ad2276a79889c8ebf0de487e875ea19b0c7c63350c586320c5c53050c3849e5502860c24306b942e61bc824ca16b279c53d831714fd42c62f795fea15b00740a893b4a15715cc9d250a9829a221a84ec32f06f942360cc90718dca4842835c6e10c02195a620d597098516262c48bd8901f203c62048afa69a08aa2d6c879099508ee128823b2bfd002e37788af0baa16b40054ddf9b12103c6ef5063950a0dc45b25061907a552282cce1b04b5016e31b805aa0a70c94a644e899d121b72827d5950565412e44f95ce86970d2c15a409b81361002812c34b27c50fee1ea83faa04319ec36e5019a5ca120c7a25017875e45c246dc8db272134c62ae8d30855707a41558026948338ac520501582a613da04fc187013e21ea808c35b029a29ac1ab4d65a36e359210ac21525890c8e0d68323062a0c7452843238646130a7d0c12d1f410c8e1938323144d21a64f38a11140621a45054f078a8e0f7a698c2071a610bbe7838f8a826b0bbc09a4f079e0e3dfa7fdc40321fd3f464fe8a030632283a7e7c6370269002e005941c9c4b247420a84091c4921de07688769f8f04fc6c74eef9cda0b347774f4d9c560be2673ce2b05f92e466738f4d063e2e427a6cf4d143d3e8623884c888fb4fd423e925c9f0b01e48fa487781d242ec43b4a3b947629d453996271485158e2b185671ebd39a61ae86811cd13ddeb0085f109711d5e3ab90c89eab540c2654f498d020d72785c6d11e911bf644f865c89df08a402c86fc869f0d3c2778f0a8dfb08a49c086d90df93d361838a149e93168c7154f458d0e512a79fc56b0cc53ce631a81f09c4716b47114f0992b20c144904e0d802e383277bd1a303e13b9e2f891669dbf06140c780f28cbf1be432f4ed7865208c276ad09703d13b468b896149c6b242c5c24cb399660ada078c69f1c6903ae07880eb03213b2e22d8af09d8738ac36e4ec18da20d2c17c41ef871a09f47fb805d03dd3ade37696169d5f09cc17e4ea9800a0fa20f7d17103dd3a9617686dc918b43a44624e89a47618fc2ac4981930a249418589809d0727444c489cf132e589c4d24e698d0a15626eed37b1bb939761c688b52221391e09f8d9c88f319fc23c4e39821a459a71ac6a50db938c6abe8ee49c57190431e85589c53098c00f85bb0b6e388e292941c8b3b167436e4e13a8a6198a707c6590cb61b72706c01d026937f671c864d1c79372608a80c29b770254064464f8c9e1954328904a9b630e841d18183245d193e80a864d20210a9e327855d054d368e2c1887c9adb08941f84d6ba69a0fb26b3c6ed0d55359609a81909abf227c43f4d538de630826a2d6010ab134c602785751abd1bf637a91470dfa54da695c0830461347608380269a13052433789f48bb715a425285da9a0b21f43544ce78986548c50944f982a613e207cc185031e03e2186c157032105b699c830d02d9331e3469080994b0a1c1488b7698274b942b84c0f90f21322583c29305122eba577c28b160d29ae91a82b694d30a1c1488ba694c70b3c74e49ad822a02e24ccc151029a009a4aac5290a4e0604975491d9c463f442058fce92373f8c7ef84091fb104ae095811492330cb45f147e18fc23992124c24902a2487248bc273032124561a390fc92271bc490a49098a1a2422488c5ff0a1a1a5a487c42b234117e608985f926c51e7e2ae90ac893b08642ba879e892712bc8474491921e124477b849d1d9d124624884931da9243ea448efa8cbf18e432f490d83320c5c0a0490b880610042ce84f8842b0bfc96682151b61242637094d0920b051c33889f492070a1414389b49203152431148ff891a07f247ec00d24e923ee02284af170123e64938301125523de01c93a691eb13044778d53264d23ce130825b048a0df2478c039022d23be26090e08c1b1594163860c91db0e24378867d11690816889820491d7052428d80af218a215a474c88b1159239eabc8e7491c7003c8ab48e1806e264246fc3190c0220e246ec6e50a1e028c41848dba5be4a1a462c8c5025a132246cc72911a5174637185d08b633f0478a82c71f5511462d884512add235e25583f091ab368c6e48dba91a7065c28788ec91a34e441ef48cf89aa34aa031c06327d52336051866c8d231b8c30083190d2247a49c546bb8d764a32062c0c5004d1556338855491971a9c2f6947f22d1231626392870c760ada461c34f06f92306082811684e316ac138417d8a06169c0be48bf8dc6311a45dc5110a560604949411d808e0424253811c8e2f50d41a045938bde15ac9c682b5002207648594071805e4cb402887a90e061c5c3f2807109ae4ca22c8c5930a62164245bc0d7027a01ca45ac5792b0522c685a937a8017002c71848af80163dda456c00b250522ae00593108a4b002c29248a98016) (ReplayFast.packedGroup 6 0x3cfc59194ad18a21542226c1d3229a113498481d300aa238c59194ad0aa20aac12d8241089e100ca41444d83a6453425c848903a6455c59194ad02f20aac84d84f11632098412d8915089913c659194ad02f212240e9915711c60fdc00294d5250e0adc226803b11461b5c961444daaba4f948aa8f3086370c6c76641d380aa238c41b89172262497c0d281d3132238220e9c683295a015459188e3106e113448b844f22ae1bdc10e8a6b070e13c432e863322ce20ac8c781d2922f38447044683906e1bdc02a844f11c62c8c002863700ea19740c684f18d063822226c83722ae238c1fb8b23000a52b49868e2126123c2410e925f094216d4a8d86170c22196c32c825b04c2473c1ce83750a4a02c42268e290d121acc27889169e130fdc2a883311c5246fc7848f350a493c260f386b29dc715849194e21a61a20dc8ab941d097a12e437b85112bc63ddc2434c5184b638841304837867620dc6288f08999b0dec1304c51891220dc984805516460cec471844f24be1444200945118a245547694c51999a3b8a41bc83700aa2c8c002915711c652b462891e30a7e113c2018e099c623812628c337250e0cec1c3844f034a497c37f916d105612048b38c51122617c4a85835128123824b08516d86760e1c19b81d30686463c17482e5232238248b68b5aa31f55749f28e7522ab08340fe483780aa2c8c0028337250e455c47194ad106e2c668f1854122a920de19b9287231e12f4244833b070e113c2909155106e3ddca85835128a238240fe955d09862c6426a89fc96472c8c47191c788b601528d8c59d07fd46662f78fb70569460e9fc854f2305463e25c84bd2b6213a49c94205a61a081279ec2ab1a2d1b1e3638e8c9647015422d8b229e6b167c12d4a3d8b3a1012181c30314792cae0d6830516550c361c3839d06ea0c32784c62128ca44c2591c05507ce2c8c2279131034a497c51b90bf1322096a754cfd91fd210647164b2389d62c8c79f805507ce113c12d90bf146d2c8e275805516463846198838b089e1a0c8e34b2380aa0f9c51bd1991fbd13ae19d82ab1f7d0c5618d8315060628da0fbc6f7250e0cc4a1b40f9892e3a5a02ac0f91d5244fc79a80f91d5244fc02a92152b1e100a02ac0f91d5244fca56805511c600f412d85a1010a01640fb84372361015602a8fe288173cf4a488e1083ef238c90c840280af102c149828916ed0156a5680f909d63aa489f803d00aa015cac791fe80af238c0428059086e45342a8405589d601549138fbe80ab13ac8a68fbf1d5244fc27583e3007a021402c81f700aa015ca5682ab231e50f41e3843f164634bc2248f08a44f4534a3d82aa9d533aa486c4d0f9a1e283290ec5ef0c4948562d0825a880f4a1427484a1003a29942034f3f9e7e478a8d8c25b0b4202c2810c6f3204113ae88d92151dd613aa7a0cf41097913ae90a83310c720e2c07c88e32b021bdc2938183232213acb0b843507d200f48d85219800a4ab42a85215a2360cea908d1f50c4948261ba8570a3eb542cb00459d8b321672535c38714d60acc8fa82b69323455c4718387007626441ba92a6a3ff42fc12d51b788f640a2157c2af05f91f6ea9a87da9fa300f4a294c5189d212025bfc8f10bf5074e0e98c00923b24742258445130d24764c7844717f11b1e72f82cd1d39102e5f7828516fd0e5636383238ac24dba155c3231fa2414ca978b4681f3247407c93ff2a02068c1ca91d11dd6446c8db80b701761b2c378840b000a1334a56833b07d244fc01e826106fa0aac70a82fb18a10aae0d8930305560be28f4ceb70661471634e95a89c4308f41be48f1821223c2614c107256d2476a568e21123a00148e2803d010a015c02c911b11461b5c26691e902f2036c84d833b063e385461451f7a3ee2c6c4ab828f15f947de8fb8287052a2dfa8fbc98f051225b28facab52a154716754891ca16f3edc15c4e21807644fc85b491da95a247401e911b2396471488d833b1c425744837844b1d2947a688d91c58dee149ca2995a9283a471433151cf8b3e166c70751cba2ae23c28e3d41d0dee198cad491c5ac2e0cc28e0c315063622f2188c311144546fe9868e0ea3631bdc2939453283a10fc20184010a7e1444936440b9fc638b42058fdea31700d48c551a98d7e4862761c38b1d85466691e8e2c8fb71f6c36e4683aa6a100c20086831c1d4646a9a84eb0db9463e02b8059078e07dca2b506fa8225164837518da55a42fa85bd63101093e0e36e90b71c3536be7c18dae9bdf00cc6f7518b806237e28c2d37113a615c28bdc6d70da617ec44c4b23940a2c8c1858b3ca2f32d241468b0e8f930e943e448a391c6455c4518550a2e7090c0134f57a2e63d5a7ded5271f7a19347e04aff851e2bfa8bbd17705120a544bf517793c60a1c5e45173a2e60a2414a897ca2e72f1c14389e09eaf3d5c5b6427fa60a016498180bb04fd45c6715889ca2db13545aa5157802245da8aac4bd097214442435151a5be16043f14f3b85220a1c5d68ba709aa28622aac3690aa9138e1d284e29c4719dc79d45af8b5e388a465c4a1119522fe28188be915b4be445648ab8a7e22aa41bc54f106d22361d2888c91030e94440434b8bee0d2a124c0bf049143e622490f8a29f13a424f853f080a00742a08484a283020403d808307ee009a80bc1c9202d)) (q (ReplayFast.packedGroup 6 0x2c4658889cd088e3202574cae913e51f2626b87c8908f1344498455384f6154c13e42ad855a46aa04ac477108d017e04a805f0191413ead184bc9f473e8c2b848d191fa4e5c4684cbb8c021a3a13cccbb180609e4827524f870e0ca4b0a822a88ef220423b80c2a48b220492e80c3818609ea634c27511210da66348afb06d22b4291dc295247522be19488ae95ff2bfc594523d926e24a4b138938a4772a7c1438a88a46f2a2c0518968a46b4254ad784d1042144468888280893b12741d65233897a12cc08491489b9f2c0c6e7864aa4631bdc37e522f834647ba913c45b23f13b3e22d83f08d2b1a541f846b98d7214ba751cea3264e3b3a88ed0bf223948660178d8a9abf06cc0ee82751abd4856115832d26992a9e6008aa717d147fe1728cba9d8b00fc33393a7020a0d5275fc6671d0b577c081810501d539ee8fa86229b2b0d8453e470f9d0a3afc7628d950e1e39ea8f1cbe9186e0d9c56b51cb85da0cd21f5d34d07d517d68a885f483a355d48308a45052a07428e3c04519ba370a8dfc045170117d644085490fc5152e2a585890bea12428d5d2cb217546460ec822aa31f4d548a4810305f9461e0f8832d03d9372667c8ce70669211e13d818903163722157c847055d3f4e2458fd288670fc421983eca2db08ac19d50e39c5209f27f0d2df07d93c5ead4835c9b8709f4440827b0dae1b4c061810721c536a66d48f171fc2084c6e14f959c5220f60618ff6855f220413d818b055e030a407c80f107936de1e28426907b0b3c6f581f91f29203e167821303f636da34ac44f273516262c48695107a203a2c4c83d0b121a522dfd0a727fa4682062c5bf0db9030606080c48c1b23f41ef41c19b0615940e0931b0c1944563668582a217403c26545bfa02e16fa0dcc64d037135d624d848d1ae928b626884d7145935063268d4080432bac56b894900422b8a85dc87b05f94236556850517fd3dc633d8f70a05b00649b44e898a1614245464aed8d962bb22fad38329620d5c1aa85f528fd172e2c585ca95db1b4436b8e8881c3028c070445d8b4e1172574cae915d9403e36886d70db23a22806c4c314520c945f34ff396ee2eb418f8a189f8f2c4c53d836316293ed6a6794bb0985395e32886551cad3dde944908e9d433b241608ea09e7f21f43554ee787123b9c9004f3d820e4f8a530ca61117a0c6451548f991f226024e5c9491396141c4e84f3580320324ac94f318b3a43d274acdb504ca36e2458cdf301a63a521e6c8b10799192eadf864b1289027e0c5809e9d3f407471d8419206110361628e9e862b1b442c14311a03a40c4206902686070c54181831080cf061c0c480669e2b1f1c9e74f138c26186c2ac4f0b9e824452784d53b015127ee4fd892095df2bbc5a041d383a63ed277fcb55140e13545ad4efbaa5644342044ef38be211fa187c30f015127ee501828b13f50c5618a8310861f024c12385a283d707ac187440988124072766c46d098a46c2697c45907e12c2e2278b0a861f0c3c6974eb39f8e3a322cfc40d1fbd0d361a6859f0d112ba626a8ae8861307f4806428386123fca125c24b0505385670a8eb29c9338ac17b4e218abe40ca70ac49b1d79133e036819b099d2cae3cd864d25e9288e85d908e8aff0fcc20d44f1859e403a18dc29f21910c5618a8a0f060e27fa18ac31f16550c3e18d84f0861340b41638f2a83d70c540f58a270612288a0f5c321061e2f3a030d0c7214e131c264857f00c107a637a961682634f5c0f492df03d604c48c34e1185823c4a6d1c2b721d2496a181c1ad063a0c0a634c36706e631522a5c54b18d22fa2651d2e506f91e5677d879498c30dc4846471789821c5a58cd0fd04fd20a64148e4916312c8e4e4892f09aa273a58cd60520b52c46222962a9413123c73749919dfe123c779489da7aa368a436c2c71ffd1f8672c94691c2d1f262698ca289fb13f43e484d109aa22f23e4ca5109a6319a27ecc6f1496135c63044eb89ae2822205cc6d18f21354527427f90da1f820a9d44d081503b626a8c9881d316f4abf408582a613f202ac05528f6021202ac4eb07ce446c02a40798d8e3ef4261405580aa021403c88c909d60f9c44e87c904fe221c19d80e90d9e4742074c05501da03a44c88811119202943e483e3006e04347fe8c0f289e44fc70a49918716564c947427f810a232444e805500f213ac1f3833b13222044981827f047a094c7fe954b2025264602a80ed01d24c1446487c9110e564c0528b10913b015404284eb07ce00dc19d8b19113a20447df489d814a264444e4b1986763cf402a808501d203b403c81b1110e42ec58c88111d192c6602a808501da03a40d88079110e564c05284eb07ce2c4601b910b13231b2c8e849178dae3c2a189c53d23550c46261831109862c4418989fc89d7015427580052a520212451c2b92a164f8a275c08521a613aa042c055006e4d1404241d383fa3c5202ad1c7239601541f3805508b6074a41bc33b06621bdc31c865c8d072ac455b8aab0ef22aca278c9ff0602280a02bc0571c5d0c9e8e7852486230c9c188444d84b607de85f8b8483a72c8c00294ad22ae074c22684f1229a50f48a386630aa2036c0bc80e7071a1bdc0fb96172c02459c18d869889e311340e98b23295a453406d909b09ae039a226c1d3229a11340e986630c2e) (q (ReplayFast.packedGroup 6 0x480485f8f448e2300b43884cb3929a140c4a94bfb9d32084c6c74809934226f44f288091271057e0cb815e94db0bb46df486fa4fe16f47524863a28a3e4a296d47b017302e4a2144f7834614b21f5d18f066904ae36e82ed2a6d02e627b83eb017200fc33388fd274e04241f7812b043e29b2095cbfb045609642c0812b066a46448638863230a21ba536d13123a20cd4365918e89ef3afc05c43eb8172046c33393ad1d7e0424082810304aa29b41ba93db073e06849f09109065208ac0958ed1227613dc25683ea94db435408d8667020a094c0d191d10a5a1b24aa049f785461bc479f470f88f6146236fc1a3017a50822bcce4f20ae103c83440b988b602e407b412b97f60684884924e8173483422d80b90af202e4115812b28f63c922a5c53d0a8232ca095c0b90a960a8c22d920b04562fec89886df2322077c443812b17f62bc48e886c906b20fc4169853f0fcd1b7e77583348a97116c5fd82530a960ca41be835d0d9247422a5c45b0172152c2bcd109115e0fba2a5cf1706f9102e2bc910485a7127c1e1414b8c6e4f4a05cd2db2262116c5fd854b25b6510c12892cd02961624747944325b6116c1288bfb0172052e1ad86c923a502e622d92db1f1e510c02081af043e152c12892cd282e540c5fd80a1036e0bfc46481a31dd6474c07d93e11f0a0cd436f86cb15e20fbc05c8fc309fe1444238829f0816052c0ce83970f221cc416992b71566367c5f042d3833a0e5c3c6876f10620b4c57c860115ed052e46489f7146229b4521814b24d1102e464840a8a974b6c89892db2886087c0f992e30d62032c128917f0a961c3c67f52e3a5b6510c10f920d04a214648bf93830b123a3c387c0cb0e1d33fea7a8cfea5b70954a21468d8d1a3fba966c5170d6108e6132805304712276354917d11394b1e22994dc83af15d40eb4f179e2e0cd2962c31520ef1b3436986aa8933122c24c9076a5831af432b52b98ade1bf28d5c3872b5a46aa8e7c67d22731bc43555117a272198a82cc5690cb6473c6a24fc9a8a2082c6ef4fc3a7224b6c1ef40b7816e41626efcddf1bb53d9633e8d669a030b94680936291cf239c78045638ac6445a7acc1b100ca009a480c53d120136fe7ac86dc99ff36fc7b2804f1f8636fc67f8fc89f273fac6f481ff1f2530be9638c2f1f7d13b6276809a83830b1c0e04f07802e3c1a95bcb83182a0a345f950ef9b9a36b41638deca013422c6f5c2c72011372e6e58dea9dab0e1ca0590e71da935fe7db8d7f21dd2c0659b8b01051e256a852c24504b1329665290a4a56b57ac19b40bf871646c420083ff05da02fa18ac6ab062a3cfa238c01d08e216b2462d28711894ac61618e8aa54f076493f44f7921613da952ce5d050149b604680c8a2ef4f7c4f84eff9ff208aa5bfc8f716fd3bde8bb8ef689d713ac77f483b8a1e20ea933c183104546de0c39168a2ef534c1e15125a02e07c2737c48d1cdd44560408226a08b0f9c11850398d9644527fcc58107d912762af849c9207240c4bb4e9d9f7a3a742614f759ff2411481c88f51ee934eeafd80a8994b329469d50a592ae2614142896ca0ff499c2614dff81a237fa810c20d0432362a6ddc2731b7530e656c836718713c7e52a8a5f089224ba2a5c11b0a951276017849c9cc73c7c731500fa68a45da63bc6c9201d18fe31f8c7684970e1c81040bf817e092a60dc3771835409609691b691570e944554d1d836a3472483c3f71192241a447c3f71192223a23ec54108f91ffe0cb87fe8477095411d4d098a0e3422475c19711d51a461b78690a01f1b4c81243eb87d608aa5e9c3a317a60e827a5d0a524053666a0d818b255d2e465c8945b051e517a15bc13f1b31043e15b82b5021e457a1fcc6f10a260fe2764c1d928913ac60ec827a9cef0a3c4d14e65a4da130a731ce631d9239941658e769cc73ac48928e629e671b2c80744f189e23d2c16582cd1e653cae79395f889e33d2c2788f2a9e4f194432a907e86130c2479348c38b5a21e44614e9d9d3a3a32764c2c9059a3b2294cc0a315293a867508eb0a51b0bdc17a92858d965272941c3ed25030fc422783de8b8f1b9c2e3527d81462ab27e0c04527e53eae7d98fc1058a3eaa93dc1e105f53a7674e82cb1d1d49d6af29094a4db3fcc1928a12a4cf2aa419289ea96c7564c15944eb89d62d8c2698a0e89d713442754c7787b2131a522cc77148a2b82504ca091ced410e14b95cca07f40fc32690429383270426a8c87990e112c2238c8c990f278422289c4938327042258447190d27064ea8445138131de282850f18ed2556930849f12a9498626384c90d9651da522c50315b50446522811116dd49761f0928698d3076c634489183b622427d7c2c71f5d347e1f387cc9a330ebc68c88ef1a3d495ea0e86b2a3570e2c98c510b80224d8c2a4936890ab028c42a4fd7820646aa7ced27f22153d863ac874d0ed23e749bd8f609e333f5c0fe8f18945b28b426152518102450488ec23f0185442e88e87b691871b2c885460986fa0e2446145e38bc60b1c30451ab866a4e9cac546098c1206ea8bbc3f7251222a2041c08300a9413e111805499573b142c44c818de24762629ca31124a0a3c5094b0fa2ee2c3c5b7828f12d5230e0c888c30db912ce259904f090d1a066298caa8563220415880c2835306a41ad8681056d) (ReplayFast.packedGroup 6 0xb6446093a702360cd41ae84b12b510d962588620846f04747f383b1277e3dac027870901fe4522045c11d25ca06dc0458f911c3a03442dc8a4521060a34340850f129d022e08e92e5067a140472a8e1f06ca09943a8875d011608d411b8e4b010e16542024501823a4b9401580d10b7209947d38fa51966099427f92e50a1e140434084b10b8234c47d445b9927a25cc4b6897f28e61e343c8876f0e620b4414f8f450b7225e2220c1a9277e15b419e93951dfa36747438e9b1d0238141328365215e45620d4c25504a23b1477e93bf0ada4e541288255227e012469d8441065202a4944808f035134ee9df856d272a09541289383227e3a6c69d8d9d1d0e3a04a028ee49a774434afb817f2a4911061588d3b1d36156c19e8f79088134eead38d3a9ef3373c9a28710888337647cd8f79207a11041b252e39a4a09728b1d057217d01be027864d00de458c3cf52db81a2036472652d780c24542966c8c914191e7e103879e8f430a543d052c78082443404986df01514b0610f90a6a5472ebc5a48287137949e62b985751db6429c74049cb81aa2782280c9cb12a614044ef520787b20fb2081d14926aa040c90352698d6a4b02000c57326ca3b8c3f28001285d163e9d9858ea4b301546c752538442015291dc87d0d5d460e2f7939ea29f453c24f83c3001e00448c14e859d0a124a882ce85211d430652480a89e73496c9b64877897e13622a7c07d10ed11f62a7847c8e230a8c882455783661c421cdc19d073511c6008847088f3155c23c4dbb8de23ce21bbc32d00a9072e1bb81ca8e8f0eec3a3415182a2430202ec05d1b7531de36a8c769b934f2c6e44cab86be32aa2ccc599280d0ab615182ac915f22bc11845bf836216fa6afc38d1abd485690a8230a0230e24808447d8aae11f22f1c5650bc5338e0f9923a84f3338c13c4ebf80fa3afa23cc54908f1493e0d18912a44f185cae551438a22571a79cc67b2ba5199631a866490071bdc33288b91e711096057814907ea057c39487b30fa2109435f88028ddf569c46483f70dde1aa430988a4a173143cacc5069832a065c0cc892aa02b0cd48c8833a9fe7046c0254fd3a0d22d2458f836d15193f360d992e50ae240527d9d3ad1a391c9e0ce836d0e4e24327d6c6190cc53eae13090b904b5398e8a3943d0b45001e3f28703000d14ee109853a9aeb07cc02a41f9805a081c9d087430e0a15842ba81fd273a135c0fc4d43857e402a15dc6fb057511e631d847887430e84a5383a28d1b3f2c3468fe89a833eb47e682c11f652bfe23886d10dae168c7994959892e3f4a3cec2cb10e11b662db8ff28c132bfc4ac41bf9f560af4165900a831b2b74821894480fb0e1c1c683890daa450c927807d1a1609540c691391a464c2c84a85891a81063636791d280fb01f48a1934a80fb01f46a7914307120e2c0db818d1cc606fc3a4879d0d9e06142958dc51aea07320c6c1850d9e063436d818f0db20e1ca1c8608840b07cc102407d8d9e0614295852f00fa489a6a0cd411a85493e36d86cf0ba9465e367838b0db20e1c9a851438d9e0614998852aa13f0ebc1c683871606427c1328d12a13f0e2c1c3838d171e427c1508d32a13f0e241c68387173a427c5ca47c58106089a126c7c50499356e2b0935b1ab5407e250901ea03742ec17e80a7284d38be65288c91c5d3f061c4817f03123f027b7c8c509053cb605d80b89e5309dc12d4f058956465a6e8d143215936966e88da51e5a3ca4b198f049ba3406c0fe8dd1105a3dba907c52d0675457e296823083730b1c0dc5145806244a60fd8394a213528c81551059332457a873c4ff24591426284963c8f430fd487c87a11fb932ee4b5895712ce25a44af8cbb12c9205692c881495db2bb4263409f813e245c17d40f388b603ca502c4451409233e9b288cf26590c8e1918d5aa1a313a49b850cd844a0152862c2250a5941a6834837306e22c52834ca7b06de29fa531ce8f14c6397a75ec21f067510362068ebc8753512496f83a8a0af0fb421583f0a05b2f649518bec979b2f341858a249fe719e49074e659cca3fcc18c8317143d2986530902d218a4332816c4c3064a2fa2388c88b2ad9137e36584de81bb067c06e41f9809e07e438850038c1e22926a2c9010ad635127e7c6b10d5e24042b5887c9f27151c29f92731a093e0e11480549e7f13d435440798cc601e278bc5410a7a40b49b14e6f9cde399a1e9d0e925ca49e207dc0fb07a53b56a7893909d4b585c7e74e4f87ea1c643d990f89bdf12bc92f4d6187ea43e2536c63917e10e6e14983210735234627f8f028d731b8caf943d3889e0f4c8949253087d091e2d384451ba503ee22783d30d9a1ae2079d0d100aa03da05cc05501f502de0d080b70df20e9c01c80b9007e0cac76a838701ee439c0228047001e003412d80b1048e151c31b92c6816f02e41c38039007e502c0d0942727c203cc8738045001e2324130825b016202dc19b839f06ea151c2a78a6d11a2332601c804707d902e61c38039007e439c022800f25ae02e46668cf901611fbe1c392d70c4202e23a3d18b1bdd182e6b08cc8848f166c1238f82837715940dd87470fde182c98985e1200508e62bb82389aa70dec6a94dbf85424f749d492029913322458148bb8a2211b445d852b0da252626cfc6dd05d2300a67fc37d0a32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67c14b85a71ba5176658391788bab017412c45c1858a3c022dcc00522091406007801d0a0114ce007853288f70c94ac3414f88f6053a2cac21f038a070c158457189c6198a299c01d2239140644888ac893f0a7c7bd449388e21c3c2654457800a484221dd017045d0f767398d9a875f55345bb4333866616221c8c23d26b906e60dc84c2871707cc02a838a871b589c57b438b90c63fac6e382071ed50e260d9917286cb087c78b90b285b74d3486391a08593226c0ef8364857b041c24941db8c9a3c020e3c047274d040e16482bd1cc102ee1c781c701760c847e9832509860c2c1c3839105fe020c11881031d6502ee1c780ba838f28d41b889ea81772324aab858906be071c1b889eb03b6553405d93ef047a20541248ff704f62ac4519829f0da60724555835b02fa0b6c3bd9585070d0b6e05d823d04f622240ec80a700aa502a0edc37113d606744649557051a091c16e8aaa838f2324aab858906be2adc0e3819903b651543c887890f721d8416d954d07164e0c119826d07110e2e608949b07132ff416ec0830dbd0b6e05d93ef047a2054124827b1822493451982e5247e2ff20edc8c92aae162414992b71fa602ec11e8eb0838f2324aab858906be0a8c0e38293256e3f4c05d823d1fee09ec0ed86d3029a42a41ad41c7870e28d40928ab703322324aab858906be51543c68777038e02ec11e881504f60a7c0e482dc838f2adc0cc88c92aae51543c487610f221ee42c4835f2a9a071c16d8bfd04da526c119938318210b6e0d19524838f0e1c7e9833100aa0b6c6de81c710cd0e1e1c38389179e0dc45eb438986e60db460f438795722a941b78ac2856308f41584365848a090c8b8435586f2473a08fc505023d0d4e46289d2866708f41aa81891029095e00280431e110536151823d04920d6c12b814d0386009c102c1db018506fe524953d04c106e60df8d40831f15847f54185a3c20fc205cc7571eb1022e79c8f6880fb13040454005800a0ebc0e481b900fa4d241f3822b261901f60dc83af03920814114807d0db6063c3678185071a0e1c05c85d90aa108160dc807d075e0724367838d070e08a48e984590aa1073e834880b22ed06e69ab80050092514c002913f075e07249a5822f000a1b3c0c283e70a5d01f603e81cf2696345a03ec00500fa12c466a407d80fa45fc002407d99aa01f40dc8d2680fb33ec102807d06a633040188d2127421d0438181cf1a2e00141d781c907160e1c2b4823706664aac68c41b999f601f46908cc10062447c68a81b9075d0d4e1d78d2100fa33043239144839f0bfc8cb40059a460d941c68389000a15c43058d4e800b0d4c685800507160e1c19a83af1af615d46a781cf0e861c141008d02800b0f741a98d7b075e080421d8d11198633f4002826508ad0f761a982ff07b9115e29980531a710f761d781c91f0610ea1a9c3dd07160e1c22b914b263e33bc1d7838b071a0e1c689835304ca2e1c5b983171429115e1ee8d3e88770ebc0e4838d070e08bc6978edf0aa10f761ee822523550f7676f86db0d9e1754992909e87630d9c4d1436580fa33ca1a9c3af26be34ca045cd692655022604580890c2645fa156d25f0669022604580890c2245fa044c2ad01120d940d4433d8b661b02156c86b24bd022e2b6808b0c3e44fc1978625096202240d4c58906fa3b1a045c08b26ee45fa045d17f0352022c435856d277e06bc25284b10c2e0ab419e88811156222c127855924860f842c1433d8ada1bbcae1926f1d350ab6ae19588835321ac640408ba2fe1b4c9df86d1035e15b4045887d0b060f849bb408b811244fc2b6861f065e189425886d50da61b449df81af01160f842c183270352427412e41a984aa04562c48ec681171b24435852681130124045945301110306060843a811345fc0448243035e01242b68245022a08f41278389227e43140d4808b277e127c25688c31d360cf49748457055a0cd219ed23124dd0b4e71680d31fc504560448243035e01242b682450ab24e549df824f047a022c0d48389227e431419e83ef07ba009c4cc91b505a60454364835911361bdc19a4115871222d41a9947702290cf60d7856d0ab246d41f09039114a1bf496285951d3506ae2f78f04835302240adc24f2261022e044824f226206a4044824f03560474972833d011608f4122856d272a44fc0d7917f09620ec4918815b05764dc428043b19bce411c7f48e5301a2192a0adc24f0ada06bc8bf84b124620ec42ca8feb1c5a3f2c7f7868d02b6193457d45959b9e2c0c340904d21291406716844188223f7a1d8d0471b9e3fa219ec0490d6212c45c08fc122d106ae044824f248206aa11bc4a529b106ae0d48089049e022c0d58ec71d36381406891310c9506ae2b693951b39022e6408389227e43140d4856d272a45fc25284b1284e502c044824f009206bc04586ad21ca54fc4d6408ba77e15b49ca913f03520e248629427035e372432d91d8811306a41c4913f0ada4e549df81af04ba0dd41bc80890a5a509c6e4917f0cb612ac8ec4089835209741bc837506be4efc024856d05620cf489f81f3272a06dc17f80891b72371c6da8e951b1216e48ac80d50eb6378c3a783e11bb902260d4825d08821eac1bc837506be4efc024856d05620bfc0458feb1c5a3e647b5802b0356022411b87532522) (ReplayFast.packedGroup 6 0x122c1e4851f08d60af43e180051a910f2e00183cb0f821e8c1e883cb0f821e8c29883e70f7914c61e587c10f464cfc429451f8f821e8c001858f0f860f4699f8d4c8797000c28f851b0a3a11ac2328463001203fc29c85df07a21ea43d2870d0f9e163c28e84d9079614c4670816f19b633c41f38655196a337cab8936305b219869488cd08a63163c25888591a5a1d545c493988797103c84783c9881e163c9e18ce08007147c28d851d091a0f242328463000619821e4c51f0a3a1f0438387a30f360f241e58531278d0af6207858f10920af44284661801214d433083ca881f103c67a4843892e33b2207c84316f6332c2078d629087210c5cb446d91761b2c2364bb1898e4a1426448439086163c19f8ccb16f600cc6b98d351afa11ac24691bd1661210e421858f0eaa4e645c48b971702003c22784ed080642fc29f918324512e5e5bd8ccb083235e25c4c58f0a3e146c28e84af09524b948638b9685934e642f78755036a15ac8d980452bfe3f04950832d05924b72236c6c908d92dee5b98ce116e62dec1f0858f07ce2e242558bb097130f841f38b89176345fc65a8ce519e2333c5d2c5610a752e261f0858f0a3e146c28e8489094a32d46758ce5171247b466d80ff271a23149728b97889e32125c4c51f0a3604048f68b0496f72dcc0b748a7914e0f0a5b9cd510f86163a3ded33f0f7a32e2235c5e7020211aa598c55f07792cae92585210db92c161f08ce48b1f2c142c795df19e92c96aef8cf0960b116c4214ae5805e32d22c7cccb0b1e210a54cc10927ed163e2c78d510066360454c8d7c8b1f36041f083e71aba35f465e933f0ae61574326870315ca1f942c78d0c9533126c28e8b2b27f51ef628f851d0f79159e7df94831d3e159c7198e0b03fa23fc24d8e371c7a0cfc6fb45679baa3cbc068901d0ace525c8114a1b856632fc15a4a07a7a211fa4cfc9e5195e32b46b08c908ed31da4743497597e630545c1912f1325217e7fc92828cd7065c68443b1928a0ec44c240e79b5e039c1318a0689cb2cc44cf8b2488a325d45b98a1b08a213945828f7d00aa01b41c5811b16f6366c8e0820d1b26217c6c544e588a2061427294ad0421114650d84510cd62e9418b8b7a8cd711442728b0523822dea272d4e316e511462288ba5030a25d40d284e50cd62e245de8a9924be244c27f8425176d2e262288ba509ca19ac0c28975015e069450d8b7322a62ee437195f30ff64b2438f80e5160913965d8845128fa2e9222fc45f09c911465b9818512ea286c0cd8b9707261e442288bb509fe3c0c8418bb117122ee25daca99030a23344ba445196e606144ba844b088e2ee42288bb0972f2dec1b68a9897130614305897496e752b450d8b73174a2ee45dd818512ea0c94225860b09aa2ec407d8bb496e72ee450d818512ea2eec0d286ff229a51f45d884cf160a0e9c1948b7b171200941ba8bbd2c4e2e5a583c6011e0116e6098838a83430fcc8f54185940e0614a3d8bba830b16e40d08a0714360c840ce838f030a23246d78bb909aa2ed407d82471761281e0c28055285916e60c281a111922c145ac8a070dd60154541922f014216e45ae850f10622c5a2dcc055224648bc2dc80a1160e2a0c4648b590dd6281c58b8ec7062e554c1bc814716612c1e541836d162d28e65838a39060228aa5aac0830a592c1e18b830b17a106168fd947b14362eec4648bb903e606142228b06830b286c0d08bbb064a23240c28bb8960f13545aa418588b606147fe8fb8830b020c22d920b030a14b23f7c6dd0cf621fa0d0ccfb27b62c1c3f781a10c42020c60f4b078236342c582838b03421fbc617833705ca2eec4648bb90b162dec67d93e527b618823f7cd131a1606845dd88c9177233ec2c58b05010658648a688c90fde2dcc379856b160d344e6858b7b03422eec4648bb919f64f6c3108bbd0c023fb48e1845b210106866858cfb0df2068488083a71712342c54c8d0b16f622f40ca8cfb27b60dd45de90b9172d344637192d49a1733ec04181a108b6441a681d1032786583267ecc01275e326267dcba528f6046c8fd8c6714c223246328b3f0676162c75c4cf3810650b25aacb5501f62d2c8fd8bb096ab2d548fd8bb480a34dac02893ba868f0d1c5b14cefa486160c91d4cd59b663c02661d3e51b222b9476e4cc185ca0d2a659c98918022fa452e8bf487732d2c5ac8b3f14ba258209bc137077100160028e84990300149f94c1f800a457a601c005241d288e0028a22970f00146a24b73800a4312576c00515d914b6002852c96c700146cf486f800a21ba095c00502552c1e0028e7a95ef001482c4327800a0c9a51ec00516c5031600280c4935b001479e48e1800a3bca45ac0051e61228e0028ecc9123001451e4889800a38e23edc0050fb51676002859c90ff00148d8486b800a47d2433c0051ac903c600280f081d700140754863800a3b423d5c0051c1d1dee002909680c70014031475d800a23823adc00511691d5e0028c028ea30014720474f800a4f8a387c0052a751c2600296008dfb0014b0a410d800a0432377c00510fd177600285dc8dbb001436e4191800a0642236d29308da541a36dd1670be30014a8585f08dab181478046cf859a3c02360c0051146007479a418f9cbe3a4c74c8d8f031e14ea346c3671d8d043e08791928c17)) (q (ReplayFast.packedGroup 6 0x2bfc013808f0e1e39a40998335229613262c49012861304a407783090942431c19a84a1218e2a72184c129170a03be25580ee8253132426386d70da22ec425792610a4212ac2da81290316061c48a928729aa3e84349846d01f61224502913d19f20ffc18482ff0ebb45348a543098612295c431805503e64504043875d21ae38223aece9b1da607f47358f111e8e08e47874309866a520c86b875d2a7a42b40f9858906fa0c2252bd14d249201524e0c195032e249c91e8924899b1b844828d0917bd1326943846d01f61294250925f2b8e2702094c4c9099a1284094491588b6020c48a4a0589560fb2412c187265d1a4e34988249383452c19a88a39d3e44341884693a6ee145c23680fb1d7e4eb42008693104606048c4920d07ee145c3788d05077e48cc2b74825904606048c49517104a185c4518955a2964b4a451d3770a2e1bc407d9287218e4974451960c904b48341fb85170de22094a4a491592aa0fb2236c51108d9224e5188ec91812224c31c943d17e122ee08d8ec69163028c8f342cf859e3c02452d1e906750b361668d428037006c26c488b940a2832444c0432181220e4e0854289331264839848f20f5150e2a18a57088e24d242dc95524dd21662258445128d214e5668acf117e2b4a428c037007609821a2ca81150e0d1453e45978a6610da11cc5970471213e99d8af087570eac63f48498c42533c422c11b1e01210e3038f008b271964231860f0c2a222a1d8c3b103e601542c992cf0cbf08346d64593841608647ae43b183e644fc02a838b0762164c32f91ae8b2744fc02a8ab50b263dec8d743b1a27e01547f041f58762362c0fa8d8c87bb40841ee46a1863e3172239c69b0d421b721fdc47307e20fbc1df83fa90831444841451d9f8a147241fcf8501ee540c3658493110d20961df8d04859312c416448219516279c26a8a8480fb15cc03e47df86a2059a3e0c24f04f51ef63678e708f531224444882a8f4b16d42f68de08f47146492f40f981f23a423afc21f25bd1d4e6cd8d9722aa362a39dc2ab06211cde1f083e51a5d000e0018a828e6b22ac8b847179f6e0df2385c6dd0cfe224237ac02d1b2d0b4e96d82d281b322c406c8dfe8d47431c48a90c88b931854307888b1d6d0f3ea5888ca8167169c22283f50846172405983ce8cc3410caed43b1841607fc72d434186be11041a0954b052a0a4c1d844418aa208f412c4349847a2c0a1a0cfc7068229fc1b38b2c86830db46ca42f39e4a45b215cc59b0db9075e378935881d703ac35386a3068247640eb41b585d20bcc11340eb8bde0de415c801123c217bc1bc82b9003a1a9c7c382b50d461a740da83492c2e118c3118f9305e615ac0758fab24fe1d945c243498bde0de415c8019003a0ad487e90c70d4e3e1c7b480830cc250045c240eb8bde0ae408583490cc203ac04183f086830de49cc875e85b3080c6d241d78bde0de415a81d708c60bcc2b486a30d3a585c0da8ec316c61bd49cc86a711560bcc1bd852707ce08bc15585511d19075e2f78379057200448f086a70d46149c35386610ad217bc1bc82b90dea06d444c8f87003a4fb430b888b0d461b040c982b521fa431c00c957f05b2042c9cc844307ce497c22093b9067607cc0eb8ef908223b920ebcdf103ae361438b8d8683af38640eb87530f4e37ec4778e0083af075c1a08e448883169436b82fb0392375c0b384408e0f27e44f8831913d511067f48e8d1cca574405688170ec61c7c22080e28deb17bc2b486a3036a2292330c3790bde566a0f6d01703d9195646483f7110513968f080111aa9007e131801f1115000e00184e4826f000c09b45df8006213a2c7c0030e69153e0018d288a73000c41f453580064a5a298c00325fd147e001873a819b000c066451d80061cda28dc0030e15122e001882488d7000c410446580061f7a231c6a30d3a1b72207c23104561eac8e543d19d1e4ac472f43cb8eb60fb21e4d27321e90eb63768f3e857b28cc3b241cda3424a920b7c273049903fe197823080e31bd430a88c907ee400a001c00300e203fc0b78b0519c103fe0388b7281df0f84294407180e2073467a4071800601c40b78ce507ca01c46788071196a2b94675848d01de03fc09f8cde81ff163c28d851d075a1e5c3a687bf08ca11ac07f8cdb2ae20b64172866081df147424682bd09b501c603880ef10a50af628d851d0f961f3c3df879b08c614d41de407180e20af41e480ef10890f26207858f035e577c8d980a50a9d0af603882bd108212348aa885a857b000c1f28d57091a455468d40ef9d7e103a038c3bb081e3afc1f840038b1e147400182bd01de1ef43818797079232dc6b883ad00e233ac0f982132366341a1e4c1cd079203bc15e8ae50f7a1c0c3cb8cf10abe210c1de41cd8b1e0f2c20740ef881e073442980ef16490736001858f039a2104991816e839b000c20780ef039a577c67541cd857a4cfc38187970f4a1f3c2c7851d07a2122425481cd09b2333c32a95ad19bd0f4620780ef057a4cfc38187e50ae60f44245851f19be19548ad821719ad147eaef840e8917103c01b858f2b5a46b466743d1857a4cfc3818797039a125c207962d1af10af615e858f0006351c2078ce1079700fc99043c9ac5a103a15ec58f0ad2000c20787c32122129467540038006103c2c783cb0912) (q (ReplayFast.packedGroup 6 0xaea02fc0832a7a070402a844303d2017c22181f30446577c7698035064615d417741e98886246c0e0c3e3010607042b0805503e607a4811857307ce3efc8158007864635bc210800683d354f4048808700aa07cc11195df1d363b6c74082391d0d070604195df1dc9055e250907481fb157c26640d792b23f942468fd4819f27e418b8ade807f00fc022825b0072011c8b1803f0026011c51b40b7a2760f2a058c5b1059a384478e402992b62cb414b8b36802702dc01f804504b6098407e802901620cb431c832b0072011c009800f18a21c5c08d8e1b03d2236c2a880f708a64e6c80d40b7805202c431c95cf023502c60148045007202c48c880fd067652b405b86d7016203f401482ed0c82190c8888cc8816f03f4022803f04c20e74058825b047a00a40238011001e02dc3698c7701ae033c1a7815709e62e1206bc18b1d5d033e14082eb032102de07e803f008a0984014839f0162096c1208047001e21bc36e8ffb01fa02dc022803f01623ca4130811b0912333412d823d04660d7c01c80470022003c92f8511283213fc1868fc91bbe51441a281231976033c06b81fd01a2503c662851c816303f4022803f001e0704130825b1c360aa40fb80b70aa202c41cf82b883ef00fc022804704c2003c12d8e1b0552059c36e803907e2113c29081f68553011407e802900720bb41158047007e011407e81c100520aa405bc0b706750aa632182ed04b608cc130855123ee3d5c9048ccd06ea2e14587838b09fe18045808e271041070607e8045007e003c130825b1c361bec974825b0dba166c2d980b1067503f607e803f008a00a401c80470022152432090b71ff20bda07ec00d007e011c01c80450052096c13086a32505026e2d090fe8053011401c809b04621b4419a811b1bde1224008913106ea0acc88d95f1013607cc0228039008e00fc01494ad055a113c12d856309fe128c28890bf046651446ef9409037a07f43a087491ffe03f438a82c70c3a070445b864d0d06389415485788da3026c0228039008e00fc006825b04560fc41f6885f26861fa49988b848137026c8a68045007e098404d8337073e00e4023800d0da2578c3eb92828da34cc492f409b866207ac0228047007e096c01c809a8d771b4476089ad05f110b6216870a8d67104c7694357848a0d5a31ac2cd050517c629e85490c6a445a018ce75006238122d7d18b1ccd07a62d781e88173512405c92c2890b17c4242410da952043233ac3ff1e0e1002329cdad03fa376a327c6e3107500563389161002910fe4fe8a1113fe279c500850f05423d2cb1e4439828e4a2a060c0c1266e06fe04181be81830f9c45d80c10cc612ac3e640c191760f9c0418ec70962030432785d7190e4102060c8bb01060f9c1f180c1266e10e476385d7255a12c4331864f1f96059c84a9255087d10e6060803d11760efc85940c19d8e00f408b82a3007a0f9c1f188bb077e12c425380c1255a020c0839289230a097a060c4390182041c8bd45d5a87a1aca2e1c1f300aa36a22b3c765268d136e598864d27610ade15b8eb4899b4c044638b30897f046c75d43db9fd619347f743d9aaa2289a184c621297a3c02165c17d103a22fa09ec2cb1e0104a664f87851b622e4207ac88701e904568a6926e81df113c595409b9f7e520ca9593430ace37541058f2e80bf024c204405d897e122409480ef022a017432395c70c22560425084af07ca3ce472184d91d36017c3a9405d825203bc04d805d09521284b06405d8136017408a812901de03ec1ec8e4307ca0c241e285fd22a61a4c23684bf0912431c1ed84ff095e148476389551c1238c49448375229a0cdc74d8a6b05fe08ac3a981c900be136c26c813d1dfa194c2ea84cd0b862acc57c8abf2c4e2b3a02fc7cb00be1efc0178ea28bab04f426685d50cea2b0c55d8abf0d1e2af233ac383257e18b43ba877d09161db4400885327ba19c433a8c108bab130c5688ac10d762bd2266c1650e521ecc2669555133e47344fa44cd82ca1ca43d9872d0eee4afc2668c311846109c4d044cd82ca133441a946d18550f6e863925f066a04a4077809b218e497c8a5831081371a4c23680fb07b501761af913100b9026601a921880bf1f2c3e787bf0f360ef4751405d80ba0cd404d405d88da01740c490c70942497c254830907ee190c238809b05fe0d7c08a91530d26096452482330132055c40a8dcf07a225d4b038e9680bb431c250852b24be04cc1af812901f60f641f28309022a1a4c0c8825900be01741c5921f2322418204dc35f025203ec184811501de1f0409990c7289212a4250809b0baa064204dc46d01f6026cb0647c186be44d434987c1095e12a43aa852b0d961b24265818706b216223e0c35f226a25521ecc5290942431c88d83350a521284863911b025203bc23680fb22963bea184c45b23a6020c29486cb09423d5208ac693025203bc8a980fb022a1bfc92f914d2262128412a90c725820c2489e94fd10d6062c3e04309a4be12bc37f846d0c6e21fc70441158d2606bc09483d9022a0c24ae386110a4a12841be90291e722092184c6932a7e44f4a7e85eb030e430a08ac1af02520f6434983092b8e184429284a1095e3ce4a338327217a0452184c69308da03ec18483db99f20ffa184c6932a7e15ac0d7812907b20f6c18482510082) (ReplayFast.packedGroup 6 0xcec198849f111e0de42698b61114257ac45285932839127e1bf8b451512048458d836d11750dfe24f8a888243016454485b30af2497c5a2837f12ce28340cd84890b5e028c9bb81210d26113c5b38b61169e052409380af0b6214722d9c5170b5e2a222d8c36d163516be5b78b1b0af2259c24f8b4511ba283224fd131141a0dec2d78b1b06ea2cdc5b781a50af2259c0cb95c709fe5104a75849f165116be58d8b6f03d2212489084d516ce11b45b04579a59a15e45a285af16de2a240ca85b128f64a5489881e9166e0d7c00a8b1a8b6315e45a284ff294916be2bc93db168915e67658a890af22d641c7805528f61b7c28b851120de2d3c5b78b6728e651c442b4579a59a51ec26b81e889cf052405192f326c21ca435a87d109cd105631985fa831b063433090de85df42845ce828b1355026e04d8ffa844b112cae8421784aa44c2104c055044a45320fdcbe3047e1cd2029c08303f63d7c78095df1cb2014c82f933707ce4aec331908118163fbc8e189ca80a707ec7af8f01219a40d47f780832bbe396401983bb2116085c104908107ca4aec2cd9065265208842b987e51f2e1d3407e8053281210649c294cd211243447d442099e02020caef84151cb107ee10481fb206908262bc80391fde0824177905f03fa12248d694cc8af31b3c177905f0d661f747f742ef83f640d41f183e720ca422c84085731fde3c042bc82ee83f7020c1fb85b103f63e5c111802683f70f8c1f390652116083c84081fb1e023fbc6b787e50e0604742d745b1a116417c2d986b30b6116ce82f908b0b62122465094cc8b6345547f745af91de42122cdd2bb0cc607a22bcc8f705990a360418c0280473ccc461802308de0a322afc5fd0ca21e721b2c365001a442a296c50f1199121619688b885070a0c31a8f22881b1034750410d821a1212290c19701463442279ca0309aa2d02275c19f08961a4435f8dd287731b7c5a5405989fe3b2c275815909fe0164546850307722a1a02cc4eb02b2143c282805916d513ae0ac8e891506143c5ae405989fe01641dcd25f14fe279c27587cd07720c5c53d43b9927621045448479089e2a0202cc15909fe143c4b580a324be3f4c5088b4909ba01644b584d503d23c0c5a98a5d10822dba0acc4f30de2141428584ff0242282c5ab81950472545c349937723a62d9c5a18b5f0886113c4b2829706fe049c5a680a3015e29740ac851e8243493c33d86f124be244c293908302fe113c3e38dbb02420d7c1dc847b09520aac19d8eba8773258405183b889e713fc27989e714f63c0ca3d925f21062a0449d8a7f15120c5c23c44f38de213fc0f489e723b2497c2939083089e2a2453f893b150213be192847889d7137427584d503d113ae542846d150d01665b5846d16c9009e8ab88e3007a016401344e59e1a086432f44cd8a5a434c19d44c798264dc2251c917217511f6a778334858b3c0476382c51d5511ee28b922688730d9c21c43cf89420f3a23cc4450c1508160068204861b111c186440d827a1032238c63b08f911563a385ae86af1a141ab4453894a1392228c0eb2795109601a86f48813128c54c43cb833a11ea11bc569046d0e6e375839a8047008c23843a58a8211e21cac4a9153106160c28450869f21ac2ac431585460c52008c0111fad0d160d78fce864f06bc5c343239d4a1b7205fd19d017d0c36282842485df08346ad42eb862e1c9a0d9c1b315ed0b765348902851b0e94474426583660c9a0fbca67052e292a0f4c1e903ee2c3413290d312d107de5078a8b032a07dc5b881e923e62ad45b6864f1671099654581f716e207a40d29153253a2db20fbd5f103d32d1c0fb8b6d0dd6099484d828d03462c3454581e900aa47bc05082dd06f22ce426182ab028e554a16ec1f716da2d1c132828d161a426c0d1805523de3cb454584c305560cec75f95e084cb07dc0f48a8b168e58d45a38a8b033209940fb8b6d0dd60e643c8920d12d248dc4668a5d0a162d445ad82b9889e4dda154d1a91de109960fb8b6d089611144b482dd16a107de545826503ee283a132cb47119225a413282a916a2420c27f8513084a2da2154c8c912d2099491b86fb08aa475458692210e361cac29384ff0a262da40a493f1141d09964648969088e4b9c5a8423988b24dda0fbc1e916e22d1c54588c912d2237426141e996e22a2c0fb8b6d168e020c0f4828d285a2c320f4cb6d16e22d1c5458371033207a40e0c50f038107de5b681f7168d07a65a381e903ef477c4b441e9968e0dc48cf84430f16200457888bf088a2da45a8851101f613aa0e0d1a923ad024647e803f1f65017e2b2908080030004041900e8003000404195df1df9000604180012bbe3a6a000c05f010654f404881c100aa06dc0f4822328560964aef8eed044607cc1f281f70e82000411c91550912104cb0686a70c4211641978d588473099411c400185520004132cf7f04ca3e7a000c561006a455426984d7072a000473e42a98eb2158411c803522aa134c26b8769072a00047c042399ec241420fbd1951da507a6041953d011e023404893452512070402a81b708120c441f281e9047245340fb423988120f9418881b71fee528436b852310ce131c6e28eba83ef06dc11488031ab206dc114926f212a148c94384d70c9a1bf48aa8211203e18fa0f4d1c909de)))) (q (q (ReplayFast.packedGroup 6 0x2722afc405170914fe48783ec89e352b4a09400b91920fdc00543158ade0c52272c19906e2485a266c50d02c90a9e73c8e99054e3a2a24cc08308b60fba247ca39117a30641828be885c3049431784650bca0b82217c45b1ff9106615581eb228e585a1fdc41303f90ebe2b48450864f49cc1934365843e0d9215bc0a30279090e0cc83630731083e338890883f7028c06741039d8e040c75d41b18bde183c861413b8aca083a05dcd7f04b6090c8b240a782e20dec895825d030609647fb804127924eda052c1c3038a07640fd408586ce0332039ced900bf123c780403988b6020c6f1845b010600e41f8404d81063b3a01cc05f009a00e4042845b1fc60eec09d80831192032c5aa8663056e29cc03987130ece28c414e83191d6900e622d83bb01e61f0c0b6803916aa06c464f904104a232aa042c45b287e3f8a02fc0f308b6213a01cc45b07761f0c0b6803916aa021464f904109e202ec5f9404d99e603cc05280a7009a116c1dd813b1192048489f8e6d0f8600e486981b10bb23f8a026c45b077604ec04180cb00be20b486e804d222639fc68e87c300723db47c68f890c9a178a02fc05f0f863bb2191d547075d081e1bc8f6480df081c03742a389ca4b3a0e3cf5b1c2e10647a141bba49613b42008e07085e064400b801d064506c682a816d010b488c3584039807241540b690410f8606c201cd05502da12b48bf82a30d1609842568047236a14fc28c8f7723a200e46e290f10d92440c04241b1998e41e20b6d055027605b40d8811b09624204326907c836306ec1f781bb0abe4efc08e811b0962488c0e381b1099a175c7f1849921ce405484a41b1808e045c9d6858100ca2304911811d0362496c8c391a107f617122afc1bb0abe08940f495e70ada08c2273c3f509cd157e2ce855e89f319fc27c459d894e12b425887cd0a4e14a40f486cb0d9206040c181c70bf60be49a683bf1119157e0dd83ee893341ec2af8f4e8377413c0dd42258f86198a0ddc09d0f8623dc363416d827641547c5816d1ea641f4112864d023a1f0c9118499037643548a28e4c837706ec16390068abf126480282c7037508963e1908082db1f0c12a8f8b20fa02748408de305a601bc726413ba0aa4ecc2e14137827604da09ec44724c902762eb911b0ada4e542ce866322fe0274024925300aa020c1f1813d02da216c7df81af844a504a0b6d27f248a220a09ecfe30da240aa060cffd1f7d02762ce856d272a093c060809d02da04f475d416d8cc6157a04ec11b0ada4e542ce9253049e03041288049035e05b432791090b2e168404e9371230a45c428883d28c9f198c09e855fa576130a0b6c0830ada4e5492983e30b3a198c12780c10bae09448da84a70c9e44242af9081041205b2158c5890562373a2cec59d22fd18eea9f821d26691676255911b0f9a149c29493770d9205fca9f859d21860d620b6c70b0c761bd40b6470b9c76105c8184707863229621b7ca1106de27f237ece8d05823a2a350c6a12019187692988748b3b0df430e4457891247f422b86810dda1bf430a83f709a6571c29395af0302352c31b80750b3a0f84b0646fd89a61fa4ad7445789121a2c3038f0106121bdc7818a6510d6115caff85692c1a440c22642ef85de2e5473b82ef18791bee15f8eac8deb112c66946d18cc6452c5f186d08ddf08f47a246d18cc63cac84a46c78cc63cac14184c280af015c4648ca48d6f104caae46b5a5c60962359c88904c102c636390d5016116ce08d85b28d471144b0d93ca8a9b153413e46918d222aa44f5830b15491a4634889f1060227b2348c317060a2ae2067d07f0e0e0c7c06746838c4649cc2f68aec8cc3211c49b465f8f6e102a1c9d3cb19f20e4a327d18d098d18fe26984d713ad18ee29385290d9656722eec60f003e1bba29ac8cd0f0110e601f85dc872739248a542eb94fe0a1c4a241778d02143c0c6417586f24902001d14d22620cbc08d800312c218ec74d400386560cbc17f811b071e22f40ba8b171d360dd400141758c7605da076c39301da0374175837b0f8d03b660080bd02420e4c64c831d01ba05d45758c97029203b44e6819714be12fc036833706f622ec1b38c4518362ad40e583cf030a0e140568535024e431c6494393817a048407689cd0c76297c08d817780da49620bac7a301bb03b463280bd0242037452f40bd817a31940ba95f1193505d61c980bd29c6319205ec0bd02ea05dc1c9c68b05d733f4310884482ef05d464c86e901da27345758c9b18020db445d837913d231120bac175193612fc52f8aeb065a300408d8c2506da04647638379188905d652f8aeb01da273446e8c00817b02f452f40ed82ea324c52f947b01d905d604189070346116c57891d3241a20fa05ec317180100e605e81a31446320401c911881bb2bac4e680a306422734148819f01ba1c743c7839306da300206ec9cd052201b406e817705d6300208cc147062e06641b68125054205d41cb86b50d6e046421c463b8762039a31ac46306f9044e089874e8c3b1624060460b9e423d222d9cfb51e010ce652083388b63469420143098d160c222d7c3731d8d167e0e4838a8af3113c7f1449f8ad634921bfcfe90b3e3f62090c12106fe2d12090c121141a2c6c2bc896711ba2a22090c37f02422dbc08d8a0d16b22d1458d83171d76) (ReplayFast.packedGroup 6 0x2de4bc897b03f202dc4be898112fd02de4bd81f9016e055a0fcc7370bad055e4bd89790546094c0ab837b0d3e1a942a8875b0fc6052c19d415792f6015449d825511d2244c0ab839d073e0dd40fb90fd0e9e0acc86382e704ae3da20abc97912760954129855111ce443ca15827b04fa22ac29b818b283a15bc19c40b792f225ec15184ff00aa094c474835f05fe17f4353933b1a5e02dc1be81110aa21a5c40c833b0ede055c7a2829f05a9055e0ab851925ae438a05bc2a312f2015499d8d2f07e2110c12a86a70bfa25ec27f893b06be028405b894925be07e205bc2a3267601544748375271a0e7c1ce86a712f624ec12a8253122602dca6b86471ef639d477e842524f23b8a0fcc697103a1ec420e8d9d1cea3a040fc8efc816f1284288805d25ae02dc7b4911092f70a8c02a897b26760fb24c0c375007125fe7178c1702f125f6a56837b02f125ee4bd837b106d25ee4bd805507de52b4227883712760954474839d073e0dd412b81f705ce29aa4bdc05507d925e649d8e9a85470a8c49d8ef88acb52b409042a380aa0954151805883ef239c01cc03903ed032e01c8564814b032c05245dd8196177227cc0cb09f106be01c81ae91f300e447c439381960e4a359c0390d651a0e065868292ef00e486042eb80720baa177c03905dd045601c811488af00e422b42b180720ac229bc0390a6d05de01c81768673032c19c40038072000a251c0cb0945043601c810c869f032c1a740238196008a013c0390196009a05cc0cb017100a601c802892eb032c95c442d819610b24b9c03923f9222601c888892e300e44e04859807221624b7c0391e3d164e0658592868300e41a04441807211021a4c039069125b601c926c8b93032c2e448a78196229a4b5c0cb19dd2276065889c92d300e465945438072150a360c0390d81124e0658492839f00e40e742578072095a4b3c039254525960658ce692c7032c4cc4609807218220c6c0390319044601c8110813f032c04f496180723222404c0391011257e01c8b0092bb032c72442dd80720b724adc0391721256601c926e92af00e4959495380722c424a8c03924e9008601c80208d0300e4340494f8072314a4a6c0392a79252e01c8d0e929300e45874947819637224a2c0cb2095250e0659230928300e455341d18072074249fc0391b9d24f601c91f8927700e4aef430f80720c3a49cc03913f524de0658f12926b032c734464b8072192a2e1c0390b8524ce0658c0e923b00e448e4931807247da497c0cb1d8516b606585ac925b00e47ab492b80722602494c0391d05249e0658e2a8e7300e439c49258196352a491c0392135036e01c80da82f300e40bc452581961492454c0cb1151156e01c855a9143032c450489f8196227a2a8c0390aa12486065952c923f00e45c7480b8072202a108c0390421245e01c8b02922b00e4ae8491380724d12484c0392b5d241e01c8d58920700e4ae248ef8072425244cc0cb1131225e065889691d300e494448958196225243ec0cb10f921ee065887a90f3032c43c40a9807202a2064c0390191238e01c892e91af00e449a48c9807225c2426c0391099212e01c884a918f00e44c448c38072260a45ec039132522de01c8984911f00e44c5488b80722492443c03912c5220e01c895690df00e449d486b80722572434c0391355219e01c89a290c700e44d7485b8072269a429c039125115660658558909f00e44bc4847807224f2422c03912dd210601c896c907f00e44bf483b807225ca41ac03912bd20b601c89c6904b00e44e248218072270a40ac0391259204601c89b08fcb00e449c47dd807226fa3e2c03912911f0601c89608f6f00e44e8479d8072265a3c0c039139d1dd601c89b28edb00e44d24769807227223a9c03913a91d1e01c89b88e6b00e44c347278072263a389c03912411c2e01c899a8df700e44a646f5807225da36fc03912451b4601c897c8d9b00e449f46cb807224c2363c039124d1a8601c89368d1b00e44b5467f80722682330c03913c9193e01c89948c7f00e44a2462f8072253a2ffc0391285179601c891e8bb300e44a045c58072254227bc03913c1134601c899c893300e44f1445b807225ea22cc039125510be01c89b487ef00e44dd43b98072252a17dc039128d0bde01c895285b700e44ec42d9807226f2146c03913bd089e01c89da840700e44c641a380722592097c039126503de01c89a881eb00e44ee40f3807226da065c03907ed020e2ff912c8073116c93b845b2236116c578947b0072020c22d828d11ae1882026d00d062e1a8201cc04d007244fc041845b07de020c22d80f708b647443668af10106068c88380390ada476c8488511258e44dc16d822e807334ac01c81a308b63cb496f8498807351ec09780cb0f8a020c36f81e90072232426b888a8197032c3e2845b1dd657a440891d30d9653cc07a40cb81e657a409788c9010608b4090842f08b6080c05084f701962bc428882d910d212b47594203919203b409780390106111411383b8825f020c10140f58106116c17b82fb025e042c07a41f782422c7c4ab8a7b0a422c4a06ec4fd01ba11e46418a5480ef45347df84fd08b6170c22c9235052e03b43e481f709a201da2e1cb230c7e1984497459d9d761bec73a4565831a1a3417742a79d760a9c780409d87ce)) (q (ReplayFast.packedGroup 6 0xa40a3815923721cac3c5958d10d60214225813901bd07fe6398add0e8e23ac62d41f7888a204201cc1ff295a08741d8823502421be455a81eb227e0bfc0d291312be2497c000803906be096c21f81f103ee12ac2ed80030b6a134c5938a85110e02145994235a446497a10ec1ff07c2446a0ffc33103d7198c8a381eb0c3207fa0f5c4bf043a22e40f5421d846a1be487d8183287a08748364235a28e015433183ed0ad207fea1e86f7117254740f78241113d07460e8837d00a3075402841f985660ad400c937283e328f413b875683cf079c21782930ea5079e148829518d90796437829714fd076e22c8287143101460288551047e098449e8ec680a3048489f8251049e3e3c82490371c7e00cc02a8dd901a250349a190bf2076107c02841d59bb2086482440f78a66220423881c3222903d64b18358816706948a9925f2236144422780b3104a0bec410881522421cd2059c0b309ee18bc11388d722421c9a059c35f016617142c280f481670d7c165870b06ea080cb1380f6809f19840f287d9009e1f9426b911b24be1edc22784ff0a2220b4146921306ea218a027c7e50cc20b641af83cb09ae1edc26a82db0f221cc4236828d009e126484184ff103e0bda027c7e50cc219fc0ed81e505b20d7c40483cb0f1a1eec40684d505b6135c3db846d051a03ec41687770e4a1e243c88125033a1ba43fe862d0706169c24582e10ce602cc32b81d5009e05040ff84451fb9075630188bc809f0b6c236828d01f620b42d383f5109a212c0a0804f03aa15dc222842283ab19cc39e873f0f4e1c3487081d519b2138421440b385b611b414680fb105a213442585750b0e1cf43d380b283cb19841af879303ca0b641e587e483cb1df433f86610fca524c1ba88bd0542218a0edc661060e22f2031d28300c60fb20d3c2731119055e8ba896a825700040df40998132109473340a78002029c095804104a2244c388412b814e19f40008977122623a4428929f02ae08ac04681a70de204aa0d3c22b253e45d4aa188cb218d055e0538001214a4a7ca56815701ba522c1984157814e0004898867d114905468f18ec6814f0374053893b295a000474d80cb8196245a06ec0012261029e05388e9271a57c423e83310cb2185430785dd111a151c0c58924814f23a49c68643272204cc0f380dd0de6029c1208275126e092c3a884ca81bb04cc23e90291c46172205ec0dd0b8502369be91fe800325e405b893b04aa23a4489815700ba0de404680bd23fe000205ec05d06f652b448988e904aa24ec05b8157011a0de41778917017a059c19a81510c8625620a8c63511cd02f6196891f05423ab2046c37b011a08ac80a885f0b26052a046c22324a10176046825500ba00dc05b822b00d60dd4194832f073a055c49d825307da22bc2c087e303e223a4159955d0986076c82e408d84a602dc0ab805d006e01ac197825504560e740f9893b07da22bc2c087e303e2104c0fe8e7480d7017401b8157016e0954035891310be08aa035c05d006e055c05b893b04aa094c1af837d00d608aa043c681122e2c1c477406b91d20284a56806b065a1fa46b593cd14663d14886960d0c6e146425084e30316132a035c2f3291e3d144838177031a1a0448b88ef0dc244840b2883128da31ca02ec157016e24ec12a825311d2244c054808f012601741ba806b0002088c04681512b4e021a046c501232240543698dd10fd1021e1ba8151122e1a1c63b8ead2c1a39d416385191e0212848638d6a800308ac17f80011ce901ae02e83750152024c0468157016e24ec12a825300d609ec043832d1c1a1c3c17f960d1cea148c00083f0810f0aec4ac406b816e088c0ab891310bd017605480b700ba0df41ce83291c1a1c3a02ec0b7213a02a40fc806b0c420df41ce805c80d70bfc00081571276109405b909d0126023404381f304aa094c1af80a10ac606f43a087450eb21d9c1be838f073a0ca43878a3d02460cf403580bd04ae497a05ec0bd12e2069a05ec1e5051e2a8c54780bd1542589c54841e585ee1b342e282352c4e17620d3c1a7053208d41c2960b03c908d647388c283cb051c688851d117a099c0f241a7851e02f46888b93179628843628b82817b2dd411a81e480d7158c21281a7010e07cc050829d05360e140568145017a25c403540bd89fe02f20a2cabf15f22acc1c68ace80d714740a3814517c22394521870100d6364212bc50104ae1b5c36985fb074a11bc28c42578ade223205ec4bd0f2a02f20fcc255127639d20f8c05d0c41055e05b893b04aa094c48985370086055c1ce839f06f60dd4194832f0e1e38340fc816703e208ac1f3911a83e34d340f8812b0a7a229c89d41f98a6e098c29982230ab63bf46ce8e751dca3a1ca3c90ce82af23a412a80b70a6e055c313850104a61b5c0fc8533044640520fcc0431f2a4f0c32e4157a95a14dc0478043016e24ec12a825311d2244c050818d02ae0cb44838917123e04940fc845704223be40bb91c5244d07e60e7835f05fe13fca298165283a56a43968725028201a411581510d4a04aa0abc157295a23bc05b81671276095447481f90d022c1c48b41f986f21bc448b874f03b64f920abd4ad2786129499d815707c22ec44ac41578a52149c0c082f112b105461be81510c164d8a05bc0b700aa09544bc893b07b9) (q (ReplayFast.packedGroup 6 0xdb418b89ee84872ab41218bdc84d31864308855904ca185c12282690f0a16247e542698c3218442ac82650c2e094c127914d11e5099e1968a6c84af1414272424b832e0ada107c36b041d08e62448308846b19343cf41eb8d9207aa102c019040908760018922840f014c6f6416782ce0052100c1b7198507c621687da83df0dac482412d825a124a0f5c6d30d7507960248e12823f111408f41db88921e8205cc6430171074612d81f1017507360c2920518ad06e6347864d0ef106c648b86810c0223ba0d6c915097d062e3318fbd0371061e2ea85248263395c6fe40e985063bbc01f8b80815724ac47c8317060a193a03ad43f1d35015e31b80751142061cae584fb0f4900a66f483e728e9005600a9131295a154200ac01500522bf409880e900520054055805706f62c7a098c029002a29ea074c029002a015c1ba8b12815703a4014828f024247cc0a3867101d2065c001802903d21b841478121015a0a2c50192e7167a16ac29c8b2111b2000c0f486e10efe0734901862b053e236c05540e9805200544414029802a000c02b8375098600a4143888b0316020e26a888e8053005402b80030986284c26a802916f9015e00a805680731b840414015802a47cc01c4085a4d24572014c3752bd60cdc2dc401580520054001833b0b72000c79d40158052000c07480150da20c740d6883f0dc202141ba883b2a1a1e343bb880703620744422862d20d608041c592d902620b720e8c0030da20c7441f883b0dc254343c681b10ede1b7c26a931506360b720d8c0030675021641f835f010906b601480032be20de40d6833b00061b441d486f509aa1b7a0d6c6d1063a57c441d86e92a1a1e343bb83791192211431682a10b3e0b7a00ac029050a00540d684592be21f920d6c029000606b401c8285002a06c4af8833b047212fa0d8c03923e6259a00ac029050a00e4001801523e60fda0cac68b023618844218780802b00a414280e906be06c40e8819509aa0b741ba885b0a1e00520e8c029050a00e48f981da839b19c41c2877f08ca09a490d41b1805206c40ed837510a6589caf586c6836300a418e80e9000644840d88375067612fc23680f283631a2c001837d03174ad48a640e98052211c14282eb06ea211c14282eb2be20bdc00185c50bfe589c2ec85e509aa57ac1dc403980520d7c2a8837b06ea252401c80e9108e0a2431740e9800624b43708601010a0a244348671028e235c890912d044e1354076846d0ea502164648671028e1b7c3708601224244b442784d5030a11b437a4039800624b43708295050e338c0cb8b9d0aaa03b450e912109aa2f0c2368bbe805300e4014803923e629e453f828b10dd00e6042914d000607a401c808512720aac26a8ebb0156004c05b93ad25d216b2042c003010a0cea055caef110d0216001833705fe0d7caf88375010a28443468b3b019a049caf58b64810b0dd4af8800303d20214500912109aa2cd4424846d1665021600181e9010a0d7c02c8014810b06540cb87128073000c0f4835f0aa20dec1ba894912be252c0ca946b0029000ea5680030aa24534a5680030aa224c41d8803905fe0cac30480850bfa02ac1af837b06ea25246df895e815752b400191310aa10216a5680030aa203a489894ad0006154408d8013022e4dfc1d8894b0656182409282ff00720654498839d06ea10e44af80ab054202140a3882f110d03a6a5680030aa20ec44a5832b0c1200e449880e906f60dd44a48d3d12bd03a6a5680030aa224c41d880390b5e3b1c4a48367040e257a01cd4ad000615441d88029824229e4147886e8007000c01481eb295a00e4074815918a256b42b583ed03161ad42fa837d240e07343d585b7003e24940c381b0839b17ac3428558831708f4ad681d082b3196442e85930c2a007c12e87ab08e608fc120867b0abd03a601480e92b5250740ac86ed1d6e07bc120824f12e90566a0e95a901d200e400181eb18a20df412791bb04fa06241b290c281d300e412e823d295a000cad48d6700aa074201cc00303d652b401c835f0682127c1288d252b5250746b3827d1e2e0cca01cc1eb000200e424f8003295a096402a80508073000ca568039005207ac000906701ce12e40748251008223a47ca40e982f2110458c4039816e07ac02a802907da00e4074858125ae099408d40e9a95a000c0f58055007246cc1a0865900520fb400985330b5a056471490f101d1056613e823d0c6a014201cc02907da000ca56941d0316056496886ed007209f20c5d41d2b5200a41f68003295a49fc51990a7047a3adc0e840b7802654c2001c1eb06561be455a805500520fb485388ab24fe056432c8003016e1b74384828104fa30846a986890316093c129902525263fcc45640b783d60154014832b1c52046c1f690a70a6644c421b80b71c11000e37c805500520fb40f5832b214e49fc0ac94ad039a38a47b48003023600646aa94e4839b00a402a83ed03d61be419590a724fe056432c88ab156a1b7438491110502354c344962f0306450a0acc65d2b52507431b81cc807308f40e8402983d600e4195913f295a18e401480e72b9e314402e8888805300a40f5803906ee44fc244811b07b900a601481eb00720cac89f8c51227e00044444029a95a04840f58039065605e406d913f05fe4a7c1a081cf03ca) (ReplayFast.packedGroup 6 0x23c02b8bf30dc6125445f95f317b20d7c1a4825c80af22dc5f68bef17ce35843dd87210f6a1f4c39583f51552065c0518056811f22dc5f68bef17ce35843dd87210f6a1f4c3d6872b07ea112c050808f17e62aa40cb80578a0a05241258163205a05e448b835f00ad023e281841a80ff02bc08f4071815e117202dc67b00b611ec261405b944e11b4aa840578cfa4f1411e814d011e096402080a88043002c1d6401fa806002e005802124bd002e01080570232007c038800b0dda016c357807f01f2000c05a8593046101fe01080570dda016c357801f0c1e185430b909123c2003c03f83790aae096a03fc6dd0f56103c10a800300b23fa202dc119003e008400586170d3a22847b886b300fd007e30b917f0c2a016c859846700e2008400586ed003e04648ba86af228e4f24070815904a209f200fc6170236185402d824f04aa1a74859846700e2015c010800b0c1e035c231801f01c1035e36b8637113e19642d1822f0a7e20a202dc0450092008400580f90386000a02bc057287a008402b860f0c2a195400f800b0c2e046c02d80d701c302d407c40d78c2e4c5a05ac91708ae241a02dc32f00a9015e30b931700ae1eac30b811b0042002c30b88a11ee201fa02bc0210016183c30b805b00ae000c98b80d722d603e202bc60f0c2a185c88b889f228e015c01b830e80af01c430b811b010200843078615222e18e42f8800b23c203e45c2918108ce096c9e08ebb11022582010c0210d4e185c45d402180ae183c30a80210caa007c44c8513016a27ac445894f146228a41428a2e816b1a9c89880570c1e1854010865511321b5c05a80e10d9a2acc55581e508f1038600584d3016a183c30a80210caa015c00f89170a261b5c353861706c6048c070888f021e230a091c6150c1e226436b86a70c2e2fdc5ed810f9bc20f3c4908f3906ad0386125830d0e32301c60687b31b6e378205ac51300ae1854307802111322fb45f38aa9061a22da02bc60f0c2a008432a801f1132169436b800b01c2073c087836d06ce144c0b084d300ae20ec0798811085e219c1c2814907ea02d41e784cb02461d1c222922480af0db430a860f0042226436b86a700ae07341e781a118b107361b686150c1e008444c86d70d4e0c3402b8c6b079e06862658f39236d05865238459061a2932087c6150c1e008444c865501c21bb430b86a70d36046c00f818d02c20684289919d021e2bcc57383f51dc9043e289860f0c2a008400f8655031a073c44c86d710b2079408788470df60bec31f92392a1e5152087c6150c1e008444c8859003e19540c6861702361a9c0e68ad5152e0d848978ebb158e08cc196810e83cb0bfca8e41cd8a261a9c27f860f0c2e11e425f8adb152a0cb41fa94c72b4a2b14119810e8343048453f90b5150211e44374161803e07cc36b911707160cc417281ed07a200349e440e18d4e44c2010c6a70d361eac01086ed0745008634d86ed0d4e008430a828280431a6c37686dd0c6e008408c8615113e1eacb0b86a70016183c30b85132b6603843d581610d3245fc35941618dba18dc3d58419081e08bc0f2869481c3144c27f8069295a552c75d8691083203844b0888d0db2031c3b240e18156112c07087190e3a1f443c788271fe22f3208cc6170235008630a869b0dda1b7431b86a7001600841b0836d05062b2c269828080431a6c37686dd0c6e1eacb0b86a70016185430b8283004230e202bc36718760c3461a4021897e1a441b384d3147d002e12186ed00161eacb0b86172be2123c25f400b8c2e183c30a865501da57c400587751132315c00f821115ae058427f844900421c643d990f907e607341e2824300ae3d442828c62804357c412587748017185caf8816109fe073c30a860f1132090c37686af01d60d7c00f8655042203b40c286d700161bac1cc87890ec200843e287dd11c609bc13681c9046614ac0bf81812bfa0bf43b681190f39008630b816109fe185430782430dda1abc1af865501da007c0c280ad0042112c458416180420a1c30b95f10c1e185400f8655042203b40c2889902c21dd462b8197015a112414480e30ffe1c640a381490f6630dc63190f90a260682144c6172be205843ba80a30041058601082870c2e57c43078615003e195410880ed030a22640cc90f70f221e24398876105121f74136823302363b1c0b0919b01d6050cafe876c8513008414386170c1e185432a80ed2be2007c10890f70f221bac44c800b014619b4418896e80430a1c30b95f10c1e185432a889900410a1e30b860f0c2a19540768899001657c414387c515ae2b8c23c831713e50a1e1af86172be2183c30a801f0caa0844076889900160db462b87750f8e0a14631400b8486185caf8860f0c2a1bb455688c717d2002c1af836317ba0a0c44c865517ea03b44a087c717fe0a16727824a8507585c36e9011048a227a005c6172be20a0c00589408507185c55695f105062ffc28994ad118e028c78189688507185caf88be9118e2ab426e828325ce42342738bf48507185c556814909ba57c45f488c701da43dc3c8873125e6185c84642438c2e57c433e867b05062ab44638bdd17d2569c07689410dd6090c3c88731211a0d8c0a392f2850719f434e86172be2046c0a882831d8d054608d815085070d84564428186c20db44f7427786c2))))) (q (q (q (ReplayFast.packedGroup 6 0x32a03ec02f00120944020883d112a4eda01acee51d023b6ca408e86805f095449d8ec7295a001402082550152085c2c48249127d00ae8a58e8c801325e4004856b04a2010412a893b015223a40178035003e00ac03e86230bd217ac073847302ce44c406181d912a9039ea5686af2266189c065407d893e002201ad0b1259644c42c4402f84aa24ec763402b803e498a004c97904a2010412a893b0056039c01786ad001206a4102859512c613d41ad402f81ce24ec12a82510056010403e8205005e00d436981a912c64a6a03ed4ad00f9039ea56893b04aa09440159077003e00d403ed13112e500d6017827d043e07648a58eba805f154c10f8bd2805724ec10b801ba95a087407386d502f10026a56893f1d8d00160028dc700563f6400483e31fb500260158fd91fd600bc7f7864d1d3615cc01a8489094e3f9c2f084c100361364004942f0f9500d608d8e9a805f00ac0918fd8805700bc7f7802b1e3600146e38e9b00aa4c8c0f988ff1fcd00be0158f1b006a00146e3849b005e3dac02a81f31fd615d426d402f893600ac78d80051b8e413c7df8c2f19d100ae0028dc724a63dac0028dc7013a3a6c49d8e2d1fb200cc8668fbf00fa00146e3809d1fb23a6c246849b1fce0e547f740059d3600ac3e1800480570f6c080802f1d36040449d8e2d1fd600ac7df93bf01123dac7f7806f021e0b4a015c1011d3624ec716802b1fd6086c09682c9237e3fbc256813f1fd24d4c7ed83e1082e3f8a096ce9b1f621f0c17f8fef058221c2091c7c31d35040674d893b1d3600143e18fef1e363fac71681011fd2105c7f183e1248e3f6a080c00524463a6a07ed387252101f607e8fea800b3a6c03e8fef02021ce448d800506fd040603e8fef26623aa203ecfd9005e4bdc24d87970f361e6438187cf0e0a24ec86c8a371d52040403e8fe68203434412d402f9fb23a6c49d90d9146e3aa4091802f1fde4bdc3cb879b0f321c0c3e7870500fa10247f3407d9fd6193411a8c7f1ed63f6c43b890e805f048c49d802f067e23ec2578fe71f6204042f38feb166201f43cb8fdb0f7e10ac9a1846904ba137435387a319fd048e24d848d1fde0cfc7f3410f80d244fc11783e1021e3f6a069cde501a6394208cc709064e007caff40f981f240c204bd4d724e616c200bc017003a025c09a8190821f07cc8bf80891fde157432683ab1d36129c7f340f99c76104481340e5849e43ca070c00b28390136026900d0e0e291a049c1fb122900a604980a8804f00a464a8e54800f40746ea809d1baa0f9c6ea902b2066001c8138f2f07c6408c2b98fbf274a156c71d4007a0660384815802703e63cbc2b08fbf2552408c2b98006804f37540708c2f20560f8c8118421004e3dcc1e68263002a3efa070c3e71ba90216370858b010a1b0c35f88050cad021637085cf0fea1fcc40388010109035e7a382c720010286005866280e30bfca33405b80b601c4047c01f00164714ae5407180b63c0c841848902361bdc02b808f1e02181c3f48070811f1224532962f1a0601ac8bf856918a20d3a035ced3092e3be202dc48902361bdc02d806b117212fca8e86630be250f405586910c66002c0518f050a3206a4047891311d24a0c4548ee6811f37e4704848d09d23802035c05b0912046c37b805700d614640d48687011e58bc32c87ab0142035c2298fd128a615a40d59201001e274c67f81f1086a0fba06bce0901ae4a0c1f68d2f002e197a06bd04f295a16647ce840b07d10286b178913267608ec0959282811f3c04303807194a6134c638406b80b6122408d800b10ba144c9e9883708fe20ac8bf8a0900d60f841f3885d0016007c3238057045608041bc93b880d7122408d85d300ea293c2698c6c80b7122407d863702361bdca1b87e90016299428c81a9025a016c242957113a63d140008cff21a2176c704405b8dee18dc00581a921da03ec1988055250e431c20385db1a5e382486d800127dd015e02b80a10985015e04794ad083e015c02d8be91552023c45b94ad17de01c41e284270f6a20040358bf3041e2f6406b93ef06be244206bc08f116e52b45f78071078a109c3d987f10ba22dda050c08f116e52b45f78071078a109c3dd872100b62fa45548197089202bc37b8a270236134c0728beb162a18dc2428bcf0cba153c0058a65029206a45f690ed204a436cab886ee80e3016c5f488b71552065c047841f295a2fbc513811b09a62fac462805700d6028c5f981a900e20d247a2406b80b62fa445b8aa9011e107ca568bef089202bc02b80a30a16144c3e3817506be2f64513811b10aa0e040a38e03026e000425f405b80b6023c20f94ad0a22015a02dc8b71552065c047841f295a2fbc22480570146016c5f9850f253a14840388b7720f2394c5ec8179122623a49f786ef23d64b9411e88a900d6095487481b524d63662047cbe7295a028407d8f0317d6289c047851109a62fa2050c4c317ce03ec1ec408f916e2aa4051808f00ae2fbc2258bed0572113c07d8be9023639345f588e908c21204774408f81f202845f780d701c22fcc45b808f16ee48ac2e840f997de2fcc45b8a27033620cc0478b7681c32fb45f985030dc622dc225835f188e20742968aa881af245c047c05714664dc42de80c7089e10f202bc8b717de2fb45f38d610f6a1ecc3e988010fe2) (ReplayFast.packedGroup 6 0x1ec09880091f46520a098cfbf1fea451c098943d04fa062c0c3914d0501062ea1e827d229a0b6a0c3c2a1229a0a12098c96306b904a608580f7013656b43aa8eba8217026cad680f702164d5475d410b813656b430e809b2b5a15ac92982f512ba0604939882319f103de08580f70c8e026c2b595ad27821d741528128821703dc3238009013615acad6809d007617bc984953f08a201ec311961b04ba452c44d85172b4103de004809b0ad656b401d80f7261201ec098810b0986452c228825d0122033c44d8ec704ee3102085c09b2b5a4c2403d93c10bde00242b5809d00760284a1e91472162061c12e810b266a1bdc141410b878e226c08593972965061e1278187013656b445c418781364f04ad6943d04fa04c415b8004826315ac0b886a3076e18ea07bc09b00764c1c004809b0ad656b401d807b044203dc1048129229650f48a380a10dee19943848625023209a412e412990ea257494683930a2e49ca08cd0c312c60df207bc221013656b407b8119054a04a415a824f0a99046612c80a5229503de110809b2b5a50f48a3887501ee0f9488d86f728ce4a9415b40f7813656b4a1e822101ee093c13e914d056d03de110809b2b5a50f435682b71156061c37b8118813f3aec3288f0081370824098809f013602749298055219a0714331818b1466029407b914b1c2a02f20c5c2d52a4229847df41318262093c86691348263093c04f809b00aa43343318e9d05aa02944aa409f8236026e01d8131274e027c0989253219a198c127818b22920074084928f013636c41d081148137494c004809d2296026c93f94848137027401d8115126603ec1f2809a8263027c12782a7013a12e40049253219a198c206818b098604c41758f63251e11d408a8db124fe452c9c78f3685d7093c866818b081a0154929925104120a02153c09f013a00ec614805500f60e24a59409fa19a0a9c04e800900760bac25c90e900aa494c0e294491e16027a175c2a700764e9a153c009013a00ec86682eb054e198c17882ef04b2494c15293ad11e20ad408a893307ca54aa178c2a7219a198c92982f1229a452c7df42f1a51e4522153d0cd05e2494c15342f78dfa3c02178c2eb219a00ec02a8221038a198c04a820904b10bbe01d8055044207146e142eba19a4aea173c205088e07c2170c289089602aa128cf01047204fc1288100857b4dc415e42df8a26145c00583c90a261a9c0204145a95a05120f3d4ad03cd07fea5681fe816b52b405a41b1a95a06c2043d4ad010d02f6a5680bc835f52b40d742dda95a1b6a16dd4ad05dd0456a568114856352b41584177a95a05da076d4ad01d90436a56810c85ab52b44b942d3a95a28ea094d4ad02510b2ea568892859352b41a442c1a95a150a15dd4ad0d810636a56818c822352b408842b7a95a258215ad4ad12b50acea568958854752b43e4429da95a254a14dd4ad08150a4ea568950852352b434040c5a95a0312146d4ad12810a2ea56891c851352b43f5421da95a087206dd4ad01b505e6a568178850f52b42184285a95a247a108d4ad04210a06a56891684df52b4484426da95a241a12cd4ad11dd0946a5693ae849352b446b4243a95a2aca11dd4ad10d108d6a568be0844f52b4625421ba95a2eaa10bd4ad1439083ea568bf8840b52b462d4201a95a32320fdd4ad14e507e6a56875283e352b43a341eda95a1c9a0f2d4ad15b90736a568a30836b52b460441a1a95a31e20c8d4ad18e5059ea568bc682c752b427b4161a95a13420acd4ad0931055ea56845a829b52b45ce413fa95a305209bd4ad153d04d6a568ca8825b52b45274123a95a31b2090d4ad14e9043ea568c7a820b52b45e44101a95a32ba073d4ad181901069b8825c8053010401440cb8a26381a022d4ad044e18bc39388691dc21342009c93b008a004c86680cb0235011600983950236011408b8105095e4eb43e18e35023612bc07381011e060c4a080c013072a046c257804511fa15ac27c8117275a1f0c07390cd020233e42af4101a6fe4a02073c11b057223f408d86930026046c257800b008a4f241ef857d24be0faa009c11b0962040482783f10962039c25484af1d522e142158b8500264eb408b81051215040607384b1095e12241c5882907ca04040fe810e81fb390c1c581bd0e821d340fe822b1e3237047b380fd2251043e115838b095e12c402c905a82030e2c75486531e863d7424e8f0e81cf12a425784b10196413c9d68b85086e131c12d40cb89620fb2061cfb700a102c605880090ade1bc4355800f025621941fc86f10d5619dc26f8de10d2902c6004812b1b4252b4004856f000241dc49d800f02421bc43e3913913ee0c5447487510cd220ac3e08a8316ae01fc1ea8b4a80a30b940fc400f80a2003c1bd82530012030c001800b000202c2061c05506760854155833b0a2e030c00a889724ce3fda061c0591f75014649d800f12fa0dec028807d80020282028c05500120cec759821513f9010e0048258805f00243f3402ba95a0d04028400f8a2e1bc400f87c7248600ac0078043112244c419d873a805725dc004c25500820024017802b0a2e4c1c358402b838a01f412a802f003e0024020893b005244c437881d70a2e21f41bf937707c2055c10f81e1005501f6a56802f04a2010412a893b11d2244c388807d2262)) (q (ReplayFast.packedGroup 6 0x3c00f86f1068a0982015c0210f8e00843788043226a010400f800f068a01140df802b0009011601086b1001e007c37886af0cee188c2b483452486010c89a804104be22d439d40438042010400f91a68083008400f800f0de244c40218041037e4052021c01f0689010601081bf046100a6021825c8043023c92f80290042003c3788027089e0104156833b2a323af40f081d905da031443e869d0add00a6010800f0236009c02093bf07ce497c047901500520012020c08f24be008401380010de2113c007811b05fe0cd42958181008245f435493d505fa19f40898ed519aa02f2020d51901d64e4417e89650dae15a45c283ff217e100c04b8c1d003a0b72014c0b50421008602f800f004e010401483e722fe08b4010925f055500a601080290082003c37880770126011492f8a6081271bc4020805f2892030203bc04100be03ac37890eb251a452a02fc0210de2009c227805f001e024c03b809d018343ac8a54077801e009c2b483e124be1a0c8a580768127003c08d802100be024c1818eba8127017c007811b004201548a68231229645fc12a8e9e80bf1bc4a4e800f004e1bc402f82f901d61aa46dd81eb29624b84863809303be078402a928322fe4112049c027089e4f54378800f06f6335420c80bc80bf45f431e863900be024c00785690c45024e0078027089e024c04ed2730622440c74f40938de243ac155405f8c7207240078027088607640208171005206b40e78a611cca13c405680b50b52205c3b1871f0126038a020cebb0053046c007c0270886145c02f800b0c360ae441195170326060400782ff229624541558093009a00a402b80410d3a03ac9468f4d05f207240ec86d71cca0a4c138871902790106a8b805f0016003c155914b05fe208c0c0861b0a2e075c921927b10f900a615c805f0016545c007804d122a02bc04984f10a2e009c22191e706be4904020400f904605fc02f86930572145c0078029013a33dc06088e900023c52060c05f0d26145c37882b9104605fc04e8cf700160ab40c0861b170a030400e93cf0cf61f1c1fe80eb126e24bc2bd896481830ae402f8517170a42fc34988230016545c19d82ad030654d495782b30009027625a893b275a38d2014c05f001e009c1f083e70962022473a8efd1db62e946ce400f80be003c2588eba801f00ec02f86f12a2e1a4c15c86130016145c244802711460c4474f867b24d600a43f790bf001e10ec3228be303e60acc0e9407d91d2045a02fc5170de21aa433b86b106f64f5428a802710461a4c3c1818309660f9c1f083bf0782227402f807d003a027412d8ff7227e087c08a8004813b093c70d9015111a30bc2cd407d890e045c25b405f91d224ec2a240458d523dc42484041819e414c13b8126804f4ddc8ee8cb101ea009c9e186a70081009e9bb802701da011407a917f0de214bc0c18181023632c427f91dd223601f426f9077239e0544375809d099603a4574805f052e028ca55836d17b9027607694b1229e09fc21e84c31456231c2778bf480fb4ddc022911b004e298407680f522fe046c65884ff23ba0d7c02f807d2962027407d829c813b0274a4f8e4d24fa231a03ed0c7066a030202fca6101da073c07484fd15d2112c14b8534804f01149bb80f522fe1bc42978181023632c48ee911b004e03c436b907702162824265807d1d76000402f8a2d0b863ba422580d501a5042e1af917f09fe52c4085811b11cd042e0e784c300ae135c0e6888b13d6112c14b8f270a6903c6022937701ea45fc378852f0306046c65891dd2236009c0858a072962453c21e83ef098a1b74078867d04fe130c02b828b09ae40fc4f5812786c62892085c04526ee046c88d810b218e2552085d37701ea45fc08d8a09008a32c488d807d1d760cd451685c3059e3b1c07882e91d4e3c0422580d58c0a0a8c0fd407d8d9e28b2022c0a1000a4ddc08d911b1e02000c19681f3021603d403e8cb1003e1a7c323917f039e4774378868b02965074a1f88e114120d542f18b63008a401c06a8df482174ddc08d807501d901f603e801e81ef03ec14540f5804e0fc2074c78111c613543b4404184c245fc02090fe813b0024000837b0d4e3f8c074828c804f4ddc019811b2236009c09580a1007606bc77640279962477488d9377023600cc034809d1fa2015441b81f3000a096ca1f8f0126e239d4013864d0b221fb43a58031274102768ee8033224d01ee03d8c3f03420fdc56f852118fa144c37880a300ae310404e8c670a16046c7018ec704a600040048ebb1d2e1ef4a8c82591466340a04ecadf00f6310461f81a107ee148463e80a3032e02741c0846d18de2944093815d0e52146c05782b918b9027603d8c3f028e2b7a04dc44f20f101ee0aa868700f631f4002821d04b24a6c377809b09f60f4c0ec859681370fdc56f80a30a22535c63394bd1cb208e4474908e80f7144c0ba4055806639d404f803b0d9e21c201dc05500d2001c01d81f303fa00cc797403b891212fa019c09b2b5a03dc2b5803b00120274019902f0bda188c2508e9e806701a404d95ad01ee001c0048e3b006640cc9e08f7302523fd4710930903e6123447a83bd20461e641f28705018250a201dc09b0252042cad680f700764c249e0807b228e04c412780f50076027404d95ad01ee042c09493092782) (q (ReplayFast.packedGroup 6 0x84057830d0706049409e8cad0a3e1c6438d81470f661cac62a84d3084e059465383c506be0d4a03bc0250b5e00047024073ac260d0a02fd25f002e003c221807300be015c036812114ee113c14a802b14b501ce28884ff002e00941b9807900ee07a40368a6f089e01cc8f24079804a0dcc0cb86e10c02028c33581ef00f24a541134079814605a203bc02500be144427f837323ca113c1b9801700e604d494e8521178a2ad462640738e62207439487d1117e215c100405f8a22005c007805f195a0c342278c9080bf144427f8329001e017c5388c2d089e322c057913106be0dd42ef8147189d017e012814909fe0ca40cb815f061a1cb43948777001e113c6118a5b07060494a49851b054202b46218ab51765015e00b800f004a07a401c925f0a22015c5b5830d089e2d4a02bc5650dce0dcc30080a3253a1484335804d96122ad459a4039802e003c31085b28057092c8b78fdc804f1804042402580be009c012844f041d009602f802b01da013401280570072497c12184ff0a22039c42b81490fb21cccaf692f280bf01cc0128057004e113c0268039253a148402f8b79156a2f6a02fc03900e60134290805f004a015c92f851122620d7c2c2837517bd01ce02f802500ae497c2888027089e005c261804d155606e4558405f805601340128057007244c455683750a422f72026c00f009a2c7c0158c05027e009c0128057002e130c01c925f089e14445fe81db18210136007802500ae44c41ba8be5229a00ac602813f004e005c261832917ae18b492f844f09fe14445fe83b3182100ae002802500ae005c00784890c42046c0104027804e0096012804d0dd600e414b805f071e003c43095b50736414c1858fd3090a0e1a012c04d00be00e401284c3005613bc03b402b8f221c7c03c800f0072013414b802b156e092c039407780be130c26a8076804b0e3c007808306be162401280310645020e3c8871f0072013414b802b001e020c55b88cd049613fc7818bfc81071bdc3c787f70072013414b802b033e01e435c82a9155613fc6474079809a477c01c404d80be00e4007813f04860dc402687910e621ec4051850f25e6234c2668143029208d407680e70d0e144423684fb036a0fcc26a84c30f9a110c20d404d801e04fc12183710dca017c01c819f071e56d41e5839702f20a04261804d051101de55780fb1555017e007805f146901ce2bc8bfc80bf073401c91df13d5013619682ca807300e400b8057111607b402f88830642000c026819d0056091c815844f0e69017e0268039002e015c445819d03da00ac00788bd0d9a192c28791f1055201cc420805f0406450c28887f9015640c2039c039002e0a040f6800f117a015c445819d0cde22fc838881d015605f4953873480bf00e400b8281009a003c08d84bf035202ac1648918809b0bfc01c801700ae003c45e86cd28e61e2c400864b009a0a040bc81ed0a1e22fcb1e820311864fbc2ca805d18a1013601c801700ae222c0ce81ed0056003c45e86cd0c96070201cc88b098600e400788bd0d9a143428388c7040611b40414039809a44c403b84c303da01cc026800f117a222c1ba86cd118619c40a38039118e58f440e878700bd01de026914d066e130c026826b2262003c45e80b312ad01ceaf6804d80ae003c32586cd09860134445405f8106003c45e846d218e117c101404d801e22f40b587910e62135c46384d5103e223c2368202808b00540024043845200cc1174031847a00a2017c03b1ba900ae225802b0986110c01788c7001e005c3e688bd00ae13fc28886cd039e192c101828b004a19bc12b90711082000c17085bd04cd00be445828b01f6134c447402b889603dc44784d51115009e88d8056804b098c00b8281000900860078017229a44c41af837500421b54012823911790096007801700364534898848906ea0d7c01086d505fe0a542d983291e0252f451a8ab717ca2f5c09280cc80430bfc00d84890472198462a8a7715f60a5406685b3024a0ca4619401b8912094200bc1a50dfe43ec1978040801f009c01085232872005c050801b1d8e003c89a81ad004e113c0108513004a130c75d80cf009a0db41868c74804b003c89a81ad004e113c01085131d76033c026830d004a015c18f8a4c804b0c641928a2e8037009c01080170142113c2898523001e1bc43538055004a0de400d809f0985006e35380a1005600bca47801b00f100be8bf8255057a3822015c2d505760bda012c171002f0114018800f002e00bc7048913001204ac01280b11202029c9414025808a009c010800f0a4600c400b802f1c12002409583ed1226113c28986f1004a0cd48c8810d12da431c9418549120223b43d4802a802f01140188027089e008428985230002382406580ef09da100400b86430085011601380210a460094013800f22fe0f9c018901505aa0012021c025066900c6018804180060012018c021003e0004013800f008245fc01883e10a261bc4070800b0fd223842c686390c8e07cc1978043141201cc09d81bd0e861c149b2899080870de450d800511ce0a32020c0210a261bc400f8001004e148c22781bb1c1100ae355866920ee03b470488e90e9e09fc015402f8042009c16f80cb09be03ba015caad118e2ffc03f8bf480430084920802b0de21abc33c802f0042) (ReplayFast.packedGroup 6 0x1be33786e70b4e215c3bc811f0fa619240bd846a80bf15945468a8703722a0201cc039004d00ae92f80278082017c007868d004e00ac0f48059296a009202fc027001e00ac0f4806f0aca0ed43c8829700e6016422584ef119a017c5a94073804e003c01581e900de477c2b2406f8aca0a5c0ce8a8d00b2112c2778a810552017e07d84d520c5009e02f9131001e036c015836f004d017e007835f00be00ac06d8027804e067c508856500b2112c154405f801e2844013856506ea279c2908a0080b7058c0b081592c4e08ea02bc045001e005c0138057252a4534012832905a60a3c0024057804e003c022856514224a744f34045808a4a5404b4045808a016c5d68057030a135c0374057808a016c5d6800f175e0094300821b143213545d3846d01f6015a02dc0451076086c225800f175e1b8c50c819b004a2a5402f805b0a42143c1b9805d030a024c5ea872f17521ebc288857f23d501be0228a1880bb028c287837302c9015e5d4868f174501160228057013601744238aa109aa2a6c07d84ef152d0176022809b001e017403786d080bb003c02b804520a6026c26a8073107e2f0407d805c80df477c5e54057804a011404d838f1cca009c1368a1f001e13ac5104045808a015c00f838f0646027202ec4791765011602b801f107e01141c786f7090a2114012805d0bfa1fa432e86f5004e18cc405884725fa16bc03788c92146274c427405d808a121442280250602015c00f883f1072211a02bc09f008a1214422805d030a003c41f8057004a0c04423850d10e5027e007835f013901761af800f01360114242809d107e211c42281990a1e01bc42785110f9a017422182a880df143c3378c610616009a02ec19906be421c013812506165634630887320621e3435e805d0e4a1ddc17180251ca601bc486409d81361bac0cf8297089656d43c787f7013a2a8c35c82a911a22a5a04ec09b0dd60a5cada87910e3e112c8ef88cd049613fc7818bb28137026c0078104813704dc10b815711ba009204bc093012e003c0228a21002e287c8a68329004a589c50a40978126025c00b800f179620fc0cd804515464534012814706522e4c150858f015e446c2278bb2812f024c04d801702ce1b8404b409b8126005c04d86d10a422a8204dc6e30126025e022914d004a0ca4b1388451522066c890855509aa2e340c2846d1715024e5498093173e003c5d08a17004a448426a8b9b09ae2e6423681848127005c0078ba115262e540a691df119102161588ec68107007c37683790ead01fe845853b20c901ee1a8822a80bf4a6441d402b808200ac0078085148a020c049809b00be01ec63e8c7507ee01fc62e407b80f6025c2e587fb0e621c7c3c3809d0146065c071817302bd0276408885701e5026e042821d02220a542c588110ef203ca049c07b148a07c40f2810f040a0644051885707ea1f543d7841a8107010407d844f0106024c04d83f7085e1354013409b889639340518ad915be13544f84093825a048c26a81a08107113c041961f0b7a0112041c44f0a6e25341f8407b81360b9a02fc63f03ca2b8456a805f15b500ae03d846d01f6020c0428093004e036c09689f1058200ac523409b889607da04bc2d90056317a03dc04100f6021400281e709aa036a049c4d701da1dd42678c56810b29fc041808509e6003c5a4886b0aca03ec2368b3d168601fe337807e810b020c59f84d71405020e10e800480bf017c35c40798206009203bce630a4901c66d5806d859e3b1a02fc17d0ff5009e00787e500be069437f852f001e1f9402f95ed001e1f941248027025e17942c2844f1029017e124806d004e04bc2f2845906e2095c2c2826d00be2052036c027025e17942838070804f179400787e5004a0dcc12486e300da009c471811b0472005c22c826d233e1e2c40094b8804f179400787e5004a009c2218511245a1f3422c88df0d41009e012800f0fca009c03b81a5002e1bfc35083a721f60dd419488532c4e1b1a03bc5e5001e1f941b9824900da01dc36f40278bca003c3f28373049201b436f8713002a009c03bd27108b1009e2f283730492005c350831d28d6009a036c06d00e3003c3f2406d849201b437185e500ee11b407d88e3102a169c038885306d6142403c881310361a843bf85310fee18b42e392030c521b1c2c5829f02660bf40ec871280e301dc23688e30bca2ad4012811b08b2181c11c8071107101de34580770a22238c04188530dde009408d84830c0e3c040d594e48107170c03cc5e506d6238c1248509103a1cc428780172336116203bc6cb0bca143c124806d0dc6026c6bb88150b4e01dc471807910a619c41b585091a6e204c40d823308ca1fdc31586310b9a1a843638919000501e611e901880ef092434585e50a1e01b404d88150b4e497c22c81cf06e23bc482380db00ee1a84ae38e29030646ec84e857080ef1794039c8df004901b62f282c10a1e017e2de80c704921b8c2f28a33237608cc69b885280af181c0124021804a003c00b805f0c42046c01080572ad23c0202bc02100be046c00b800f0c42009403680571e020ca43028601184e028c898800106ea37cc3628c488043017c08d8017001e188422180251e0201cc0368057089e0ca4012800f002e188408d8f0100e6065c0518077193a04046488c330a16)))) (q (q (ReplayFast.packedGroup 6 0x36613182b6817f02fc02240d784c60aca06ac2631ded034e23b8044812b025402240d184c60a6a067c2630525033613182908197438c02240c9a38e0112063c2af008903166e180448187001c0a940c1800e39ba05ece5d008902ee0039450816b10dc02240b1a49a0112057c8ab008902b613182868157098c14240a784c60842051c26304dd027e131826c813b098c12c409b8fc6011204cc0072861025e519804481272204022408d84f60112045c27d008901fe13180c880e7077402240718b760112036c273008901ae120804480cb08fc0224059800e3cba02ac0071cbd014e00382d080a3001c16b404b83b20112023cb0b2a3900de00381c6803b14a43e68181128d003673a800780a6007400b8025008e003400381b70416083401b80131b95011e025800d000e06dc01280370026235410980468097007400b40378096082c10680368097001c5fd402d84c635aa00ec007036e08c4012801d005a004c0069008808f0034035402d9dfa0076025802d003a011c0098001071e00940f9800d000e06dc6c1800527420fb43a288af0ece098c14c87e101a243ba023c00103e606dc003801d01324e843a28767005a0e3c74d83ed115e098c14c941f00a1007601681b7000e3b5c115801d00020e7402388c10ef606dc1ba825b08724eb40b7401d805a0e7c0128055000200b42b481b7000e03fc11580050fbe333400e402d805a012ead5893b004a01641618ec6805b0004025802d000a001c1f681b7045601bc9a69215016e01c2025c001036e001c115802d004a3a6c1f6858100ca012c02a825b00da090411f8c690722001c0db804b001a2e14865840510f2053a036c1b7000e0fb4115934d242a0bb413682590fbe118c31084d504de431caec84a1089900b6000806d0026009401682c7040e01b4012802d058e047400981b700de00140db80070456158403f934d242a01c686382b2805b01c40db806f005901c600680071b9901be0078c50805b07cc012806d0026001486787430e0a1d2438a87410e0600b4006900b036e001c2b0864d119e096490a80d680db00040128055036e001c115825b00da46440ee827503660cd2036c051004a015402f85610a76001476d81b7000e08ac9a683e1242a431ca1f80d904da096426a81f880b300347564055836e00344734051800e367201bc0071b350076384861e801b003400381b700aa003400e80050033005455a80510055003600e800d000e06dc118822b1dae009400c806f00b243540364019803200da037c1b7000e08c41159093003a06dc00382311dae08ac02cc39f073a0dd413c401d803a01640398330803b01bc0db8007046208ac012807121aa01b49e6801d0a6e0032038d5ab00df06dc0038231000201ba00cccc105ca17bc2b480eb075e4f34312865b0f560064714912480df06dc003823104560b9405d825b1f6e09049dc85411e4a357c84e40378ad20cbc194809327964cd425581ca801b001c0db805300de004c00681f30716443c1ee818e801b005c037800d006e001c0db919100624cd2037c037036e022c0368024801b01bc02981b7006e01c4006802a80e300940378053006e025c08380131a020234038409780de00540128053006e001c0db809914c603f49d5801927990236003880f002d01c600381b71b4e005a037c053006e06dc037800d036e001c115400d891200942fc82e50a96024c0388107170200340464093a542007c90e406f806e06dc037808b820e199c130406f83e607f47694037812200dc029806f0116114478b802a811701bc01b80530bde001c03995710696368c00c8f690f5501ce172802a80df00dc0db80530bde001c1158cc1277201bc1ba82f280df06dc003822b279a00642fc85ef01161eaa029c05300b3001c0db8055842a005a029c1b7000e08c201bc053000200da029c1b7006e3b4c1fd81f31d36082c0618007036e07d46c74037804a1b3c75d400780a600dc00381b712ed014ead5800780aa001c3e181b700aa001c02c802500d20b34017800100de06dc02a800700b200946f5805280df001402a83bb000e0f9c0b683e3036e016401280530fc242ac06b406b9f5e3fb202cc03d1702041c2588667216e17dc2f98b7e800f001c000805880bf08dc00585da80b301541f383e3000a3bf47028eed21563b6a003c025036e167402a802500d20eec00386cf075e03ac0d58d1e80ab35d402c806b00aa016402f8013004a21b4029405f80b235d402f806ba90e07f202fc055004a01a401782bf1ffd0166037800100aa017c0028d751da607f4244806b00060164a6b8ef880d735d402a806f00be3b4c0fe8489044601cc32394d700d501ce0db84551dfa44a4740405f804a35d402f406f80aa00940db859c80ab23dc6ba81b71da607f424480550002104c075806f0c4101566ba8ed3232a1d0c38281fd0912015407586210c8e01cc2c88efc80e735d40fe848900ea0f9447f8f6f1de901be1bb919880bf06dc35b81fd2ab9013649d82608073093412d402b8716005a013cab50089005e0078027002e07a401580390a22446c227805f088613fc2b2804d0d1a2dac5a980a309763582026c00f004e005c0f4802b0072144488d844f00be15943738073009a01bc347404d8aca068c4428521009901ce2b28835110a14840228ab5165d) (ReplayFast.packedGroup 6 0x2fc704400b801e0004898800b0002001c89f802506ea0014008c35f03e6015c19783292236497c27f8011051e02cc027401188860cbc19482ff028a016c01080de801700048988007277e039c05783bf0782008c07a8001227e0ca40f9824f073e0254046834b017a00d40024007800e03740004007800e0004130837504b6002c8278fa30175002e003825b07e20fb49a180ba800f000406e80250002001400388e70956497a003c261073e0e741ba81d106520062000c0010236000401f807d002200040058663095e001c00e8033005d007600380368017000408d80011276004400580010026001c0128005003a00cc00f8d6c803b004cab1832d05fe00fc12d801d013e02ac09281cf022e4dfc051802900d2050439187732a7203f41228942805300b4115401d8026558c00e401f87da1bdc3f4844f0fae183200ec25b01e601ac4a2400b8002004c41b400180020024006400180220014000800b1d7622e406c400b8002004400f800b003a2994014856b113e5472014c011000a000c000802b0096007c005801d14ca001c02c825b1c1200dc247806527f2030200ec0110002001c01591a301c600440028003000200740048231010250f407580a8803b00040038011003a007c008861100023eb400280030056001c02c825b020603640f091811c11007e00880010cc50076019802b07e20fb48d180468003001c0088001000a000c00680330012087c00e865b00162994aff8d6d07da1c2405680e7016a382200ec011000a000c006821f0002009400181c3038a00f4127801e8003001c00083f1006604ac06140018022001c0028003000200cc004821f038a070c00e800b006200a415881048063004400e800b0cb2196c0008033000a000c10f8009049e032c00383ed1c120df4068905721da21fa00ec0010022001c019800907da38247a090570dee578c33a4001802200140018007004a00740188001005209940958efe8063004432c800704b6099405d941922c64d0c8278582803b000c196803b0971001e008801d044a007408d8011003a12b43e68011003a12b40478005077e122400995a9023a0f840038cdd0062495cad4803f01220ac420a8f750ab203dc0574031807e23049d390c2800f24ec02280f7000d007600e80110142198c2b48031008200440028003006200a400e86630ad20094050802b0c22040c06685af01b5010690e917f00f100c6008801d0cc615a405080310c4a18cca8e403180220014001801d0cc6017ca1e80a1005612ac65180310066093c0208ebb07de391c2c0809f00ee03ac05840418cc615a4015943d228e547445c844f113e159c2d140318022000c82287cc803b00740188005277e01242b68011003f007c042403da83a022c0538843018d00c600e917f0062022400e40318022007412793bf0196001404f802500820cb4055812506be012417f941d0062036c01e829f010601d402980cd0ee21dbc398878d00ba51cc0f8403d80660fbc00895a9049e032c04f802500ea003c06d8385019a430c08c80f701ca050c1eb88b303fd00c6008802500820cb400e824f277e032c00280ab06be012417f83e100620a7c4628053014657043b54031ab52003c01990c300ce046200ec6b300220094020832d003a00c41f3803d23c2015404c80ed01fe00ee87488e68063007401880010022196c00585690c4a1c24b17804104560cb406a807a803b004401283bf0076413c1f38043001612ac00e40438002096cad4941d11ce1bdc1a3403b8002096c1e08011008208ac018865b0016017c1328611095601cc0f1901701c20d32018c011283a00040128041065a239c0418716805f0fc41f688fd008d0046008802f000a033c012402f80220bfc01580250556012c84c4011800a00440178059001201bc01f802b039200c404f809d01e2035c012813901f611b40078101007600a49c79483095a03e201dc35f00a21dac3b992bd01564eb405c4031802200ec018800f099100ee002801100b200ac017803b014a005c10c90328057010c015403b80de00fc9d3801100b2093c460803b010e07140398935001e0df2043d13f235d01be75d801180de004475e8335000a03240748087006602dc8c788fd020d03a6014833b038a3af419a806b124e463a064c06f00260cec00881c3038a3af40198335000a093c064808707da4eb404888fd10f6128c82b8fc2810f047486380d680df01bc0128005010e036c2d780c7801e0332043c33b002203a400781a880df009419d801103863af419a81c5049e031c1af8033000a021c6b683ed078a036c007806e810f0cd406b90c7001e017c0434011801a0134000833b001a004c0859563007e096c19d83350176458c2d08117124e0042085c00d066a001408e893b218e035c0224107a18e19049414105a2c65032037c09d0886033408086e100a21dc43b787b90f1a4814a86844f040a0a3c408406d80da096a022c06f008900c6018804480f701ec022405784c6015a01cc2630071005613180148207069c022410184c606c2043c263010d001e0038f5a81ff001c50440a5814a011207ec26305b503de131817681eb165c022402380460112079cc51008903c613182d481df098c3af40eb8a020112074c5950089039e299804481c7098c40140e184c63f3206dc2630319)) (q (ReplayFast.packedGroup 3 0x140008007049e0dec1ce8003043e07140e180e7011a022c049818900e20f0c23880628007000c310801700120a547808903032a1982005c9290472013a004c01b01d9001e007800122620004003803300160fb400c800901de0e2c00b802506ea004474d4019865e0cac00b92c10715002600080070066002c1f68009043e07140e180e7015e008c00c831302b6026a00cc0010972056c0694009800e00cc00583f107da005c1c5800919f215ac22785be801300040038033002e0e2c012833705ca009c0028009058a07541b485c10c9a402a004c00700660004005801707160cdc1f68009049e0e7c8a88097163a) (q (ReplayFast.packedGroup 2 0xe741278439018a01fc21984ad24bd00260008329043e002402680028013000c9d688fd00020dd41ce8439127600e40364007800600fc0008017022e0e2c084806124be488c34a4005a29a0002001c001229a00040038003000a44c400a832f06520dd41bd800b0c420a3c0044003800244c40068033004a) (ReplayFast.packedGroup 1 0x1800502364eb400180330002446c92f893d0a220f9c227825b271e02ea002c005000244c4003800904560714001803f00024eb408d88fd0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33713 : (runProg 6 (evenMask 217) (s33713,get4 s33713 0) p33713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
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
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h38 h44 h54 h76 h78 h86 h88 h90 h100 h102 h108 h112 h116 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s33713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R (R Z7603 u54 54) u118 118),(R u1 Z3 1)⟩,⟨Z977,(R Z4925 u76 76),Z977,Z977⟩,⟨(R Z1919 u102 102),(R Z5569 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2978,(R Z6895 u10 10),Z2978,Z2978⟩⟩,⟨⟨(R u100 Z183 100),(R Z4172 u78 78),(R (R Z7832 u54 54) u118 118),(R u100 Z183 100)⟩,⟨(R Z1180 u88 88),(R Z5065 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2131,Z5820,Z2131,Z2131⟩,⟨(R u127 Z3163 127),(R (R (R Z7066 u10 10) u54 54) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4648,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1395,Z5210,Z1395,Z1395⟩,⟨Z2355,Z6198,Z2355,Z2355⟩,⟨Z3317,(R (R (R Z7172 u10 10) u54 54) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),(R Z4813 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5429 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R (R Z6711 u54 54) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3591,Z7362,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,Z7652,(R u65 Z30 65)⟩,⟨Z999,(R Z4965 u76 76),Z999,Z999⟩,⟨Z1978,Z5629,Z1978,Z1978⟩,⟨(R Z3014 u90 90),(R Z6947 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z247,Z4338,Z247,Z247⟩,⟨Z1236,(R Z5100 u78 78),Z1236,Z1236⟩,⟨Z2168,Z5856,Z2168,Z2168⟩,⟨Z3215,(R Z7096 u10 10),Z3215,Z3215⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4734 u76 76),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1411,Z5236,Z1411,Z1411⟩,⟨(R u112 Z2494 112),(R (R Z6390 u88 88) u116 116),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3399,Z7216,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z792 79),Z4837,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1653 u88 88),Z5453,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2745 113),Z6748,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,(R (R Z7466 u54 54) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,(R (R Z7716 u54 54) u118 118),(R u65 Z67 65)⟩,⟨(R u86 Z1053 86),(R Z4995 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2029 u111 111),Z5662,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3062 127),Z6993,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4392 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1292,(R Z5125 u78 78),Z1292,Z1292⟩,⟨(R u44 Z2191 44),(R Z6046 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3239 63),(R Z7120 u10 10),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z586 u10 10),(R Z4755 u78 78),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1469,Z5262,Z1469,Z1469⟩,⟨(R u113 Z2527 113),(R Z6522 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3488,(R Z7254 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R Z889 u22 22),Z4877,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u100 Z1753 100),Z5498,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2859,(R Z6796 u88 88),Z2859,Z2859⟩,⟨Z3699,(R Z7511 u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4096 u76 76),(R (R Z7774 u54 54) u118 118),(R u65 Z128 65)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R Z5040 u76 76),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨Z2084,Z5732,Z2084,Z2084⟩,⟨(R Z3120 u108 108),(R Z7040 u10 10),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z376,Z4488,Z376,Z376⟩,⟨Z1364,(R Z5147 u78 78),Z1364,Z1364⟩,⟨Z2315,(R Z6131 u10 10),Z2315,Z2315⟩,⟨(R u63 Z3265 63),(R Z7148 u10 10),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z694 u10 10),Z4777,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1501,Z5300,Z1501,Z1501⟩,⟨(R u49 Z2545 49),(R (R Z6622 u54 54) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3536,Z7297,Z3536,Z3536⟩⟩,⟨⟨Z952,Z4901,Z952,Z952⟩,⟨(R u100 Z1845 100),(R Z5529 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2920 49),(R Z6866 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3773,(R (R Z7549 u88 88) u116 116),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R (R (R Z7630 u54 54) u116 116) u118 118),(R u1 Z9 1)⟩,⟨Z981,(R Z4931 u76 76),Z981,Z981⟩,⟨(R u38 Z1925 38),(R Z5574 u90 90),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2987,Z6901,Z2987,Z2987⟩⟩,⟨⟨(R u1 Z200 1),Z4194,(R (R Z7851 u54 54) u118 118),(R u1 Z200 1)⟩,⟨Z1189,(R Z5070 u78 78),Z1189,Z1189⟩,⟨Z2136,Z5827,Z2136,Z2136⟩,⟨Z3175,(R Z7081 u10 10),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z441 65),Z4664,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1399,Z5217,Z1399,Z1399⟩,⟨(R u38 Z2365 38),(R Z6222 u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3325,Z7178,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),(R Z4819 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5436,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2660,(R (R Z6729 u54 54) u118 118),Z2660,Z2660⟩,⟨Z3614,(R Z7380 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3884,(R Z7670 u116 116),Z35⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z4971 u76 76) u90 90),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2003,Z5640,Z2003,Z2003⟩,⟨Z3018,(R Z6953 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4346,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1260,(R (R Z5104 u78 78) u90 90),Z1260,Z1260⟩,⟨Z2172,Z5866,Z2172,Z2172⟩,⟨(R Z3224 u118 118),(R Z7101 u10 10),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4739 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1425,Z5244,Z1425,Z1425⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),(R Z6399 u88 88),(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨Z3451,Z7228,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4844,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1657 u88 88),Z5459,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2815 63),Z6757,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3651,(R (R Z7488 u54 54) u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4044,(R (R (R Z7730 u54 54) u116 116) u118 118),(R u65 Z71 65)⟩,⟨Z1063,(R Z5005 u76 76),Z1063,Z1063⟩,⟨Z2040,Z5692,Z2040,Z2040⟩,⟨Z3073,Z7009,Z3073,Z3073⟩⟩,⟨⟨Z349,(R Z4415 u90 90),Z349,Z349⟩,⟨Z1299,(R Z5131 u78 78),Z1299,Z1299⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z6094 u54 54) u118 118),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u127 Z3248 127),(R Z7127 u10 10),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4761 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1479,Z5267,Z1479,Z1479⟩,⟨(R u113 Z2531 113),Z6555,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,Z7266,Z3495,Z3495⟩⟩,⟨⟨Z917,Z4883,Z917,Z917⟩,⟨(R Z1786 u36 36),Z5507,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2881 u54 54),(R Z6805 u88 88),(R Z2881 u54 54),(R Z2881 u54 54)⟩,⟨Z3719,(R (R Z7519 u88 88) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,(R Z4112 u76 76),(R (R Z7806 u54 54) u118 118),Z141⟩,⟨Z1133,(R Z5045 u76 76),Z1133,Z1133⟩,⟨Z2108,Z5737,Z2108,Z2108⟩,⟨Z3124,(R Z7044 u10 10),Z3124,Z3124⟩⟩,⟨⟨Z380,Z4512,Z380,Z380⟩,⟨Z1371,(R Z5172 u78 78),Z1371,Z1371⟩,⟨Z2326,(R Z6146 u10 10),Z2326,Z2326⟩,⟨(R u63 Z3271 63),(R Z7152 u10 10),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4782,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1507,Z5305,Z1507,Z1507⟩,⟨(R u113 Z2575 113),(R Z6642 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3553,(R (R Z7317 u88 88) u116 116),Z3553,Z3553⟩⟩,⟨⟨Z964,(R (R Z4906 u76 76) u78 78),Z964,Z964⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z5535 u90 90),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u113 Z2940 113),(R (R (R Z6881 u54 54) u116 116) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3797,(R (R (R Z7562 u54 54) u88 88) u118 118),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R Z7640 u116 116),(R u65 Z21 65)⟩,⟨Z985,(R Z4936 u76 76),Z985,Z985⟩,⟨(R u38 Z1933 38),(R Z5580 u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2994,Z6910,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z226 65),Z4248,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1199,(R Z5089 u78 78),Z1199,Z1199⟩,⟨Z2141,Z5837,Z2141,Z2141⟩,⟨(R Z3199 u54 54),(R (R Z7085 u10 10) u88 88),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u65 Z450 65),Z4684,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1403,(R Z5222 u90 90),Z1403,Z1403⟩,⟨(R u112 Z2375 112),Z6302,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3352,(R (R Z7200 u54 54) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4824 u90 90),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1617,Z5441,Z1617,Z1617⟩,⟨(R Z2672 u36 36),(R Z6735 u10 10),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3618,(R (R Z7393 u54 54) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3976 u76 76),(R (R Z7683 u54 54) u118 118),(R u1 Z41 1)⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R Z4976 u76 76) u90 90),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2009,Z5651,Z2009,Z2009⟩,⟨(R u63 Z3037 63),Z6971,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4358,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1280,(R (R Z5110 u78 78) u90 90),Z1280,Z1280⟩,⟨Z2182,(R (R Z5947 u54 54) u118 118),Z2182,Z2182⟩,⟨(R Z3228 u118 118),(R Z7107 u10 10),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4745 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5251,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2509 49),Z6423,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3456,Z7237,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4851,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5481,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2840 127),Z6768,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3677,(R (R (R Z7499 u54 54) u88 88) u118 118),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4052 u76 76) u78 78),(R (R Z7746 u54 54) u118 118),(R u1 Z92 1)⟩,⟨(R u86 Z1108 86),(R Z5010 u76 76),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u100 Z2062 100),Z5705,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u44 Z3087 44),Z7026,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z365,Z4440,Z365,Z365⟩,⟨(R Z1309 u10 10),(R Z5136 u78 78),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨(R u44 Z2245 44),(R Z6107 u10 10),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3253 127),(R Z7133 u10 10),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4766 u78 78),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1490,Z5290,Z1490,Z1490⟩,⟨(R u113 Z2535 113),(R (R Z6563 u54 54) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3501,(R Z7275 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z934,Z4888,Z934,Z934⟩,⟨Z1791,(R Z5514 u90 90),Z1791,Z1791⟩,⟨(R Z2885 u54 54),Z6819,(R Z2885 u54 54),(R Z2885 u54 54)⟩,⟨Z3733,(R Z7524 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4124 u78 78),(R (R Z7817 u54 54) u118 118),(R Z165 u36 36)⟩,⟨Z1155,(R Z5050 u76 76),Z1155,Z1155⟩,⟨Z2113,Z5742,Z2113,Z2113⟩,⟨(R u63 Z3128 63),(R Z7049 u10 10),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z394,Z4542,Z394,Z394⟩,⟨Z1381,(R Z5178 u78 78),Z1381,Z1381⟩,⟨Z2340,(R (R Z6159 u10 10) u116 116),Z2340,Z2340⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7159 u10 10),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4801,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1516,Z5312,Z1516,Z1516⟩,⟨Z2594,(R Z6663 u116 116),Z2594,Z2594⟩,⟨Z3569,(R Z7340 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z969,(R (R Z4910 u76 76) u78 78),Z969,Z969⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z5540 u90 90),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u113 Z2952 113),(R Z6885 u10 10),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3826,Z7567,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,Z7646,(R u65 Z25 65)⟩,⟨Z989,(R Z4955 u76 76),Z989,Z989⟩,⟨(R u38 Z1942 38),Z5601,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3005,Z6923,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z237 65),Z4320,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1203 u22 22),(R Z5095 u78 78),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 Z2148 44),Z5850,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3203 u54 54),(R (R (R Z7092 u10 10) u88 88) u116 116),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4704,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1407,(R Z5229 u90 90),Z1407,Z1407⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z6366 u88 88),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3392,(R (R Z7212 u88 88) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z761 15),Z4832,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1630,Z5448,Z1630,Z1630⟩,⟨(R u113 Z2738 113),(R Z6741 u10 10),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,(R (R (R Z7409 u54 54) u88 88) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4000,Z7701,(R u65 Z63 65)⟩,⟨(R Z1046 u22 22),(R Z4984 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2024 u111 111),Z5657,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u127 Z3051 127),(R Z6979 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4372 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1286 u90 90),(R Z5116 u78 78),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2186 u108 108),(R Z6019 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3234 63),(R (R Z7115 u10 10) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4750 u76 76),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1445 u76 76),Z5256,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2515 49),Z6458,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3463,Z7248,Z3463,Z3463⟩⟩,⟨⟨(R Z885 u22 22),Z4856,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5491,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2849 127),(R (R Z6791 u54 54) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3686,(R Z7505 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4076 u76 76),Z7758,(R u65 Z117 65)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),(R Z5034 u76 76),(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨(R u112 (R u100 Z2073 100) 112),Z5726,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3101,(R (R Z7036 u54 54) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z372,Z4460,Z372,Z372⟩,⟨Z1341,(R Z5142 u78 78),Z1341,Z1341⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z6118 u10 10),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u127 Z3259 127),(R Z7139 u10 10),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z681,Z4771,Z681,Z681⟩,⟨Z1496,Z5295,Z1496,Z1496⟩,⟨(R u113 Z2540 113),(R Z6590 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3517,Z7282,Z3517,Z3517⟩⟩,⟨⟨Z948,Z4893,Z948,Z948⟩,⟨(R u100 Z1799 100),(R Z5521 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z6837 u54 54) u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3741,(R (R (R Z7529 u54 54) u88 88) u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4148 u78 78),(R (R Z7828 u54 54) u118 118),(R u100 Z174 100)⟩,⟨Z1174,(R Z5058 u78 78),Z1174,Z1174⟩,⟨Z2121,Z5750,Z2121,Z2121⟩,⟨(R u127 Z3152 127),(R (R Z7054 u10 10) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4624,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1390,(R Z5191 u78 78),Z1390,Z1390⟩,⟨(R Z2344 u111 111),Z6174,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3297 127),(R (R (R Z7168 u10 10) u54 54) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4808,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u86 Z1535 86),(R Z5423 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2632 113),(R (R Z6695 u54 54) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3577,(R (R Z7351 u54 54) u118 118),Z3577,Z3577⟩⟩,⟨⟨Z973,(R (R Z4919 u76 76) u78 78),Z973,Z973⟩,⟨(R u38 Z1880 38),(R Z5563 u90 90),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2958 113),(R Z6891 u10 10),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3830,Z7584,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,Z7612,(R u1 Z5 1)⟩,⟨Z978,(R Z4926 u76 76),Z978,Z978⟩,⟨(R Z1920 u102 102),(R Z5570 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2980,(R Z6897 u10 10),Z2980,Z2980⟩⟩,⟨⟨(R u100 Z186 100),(R Z4180 u78 78),(R (R (R Z7840 u54 54) u116 116) u118 118),(R u100 Z186 100)⟩,⟨Z1181,(R Z5066 u78 78),Z1181,Z1181⟩,⟨Z2133,Z5821,Z2133,Z2133⟩,⟨(R u127 Z3164 127),(R Z7069 u10 10),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4652,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,Z5211,Z1396,Z1396⟩,⟨(R u38 Z2356 38),Z6206,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3318,(R Z7174 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),(R Z4814 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5430 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2645 u116 116),Z6721,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3593,(R Z7374 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R (R Z7658 u54 54) u118 118),(R u65 Z31 65)⟩,⟨Z1004,(R (R Z4966 u76 76) u90 90),Z1004,Z1004⟩,⟨Z1998,Z5631,Z1998,Z1998⟩,⟨(R Z3015 u90 90),(R Z6949 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u38 Z262 38),Z4340,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1238,(R Z5101 u78 78),Z1238,Z1238⟩,⟨Z2169,Z5860,Z2169,Z2169⟩,⟨Z3216,(R Z7097 u10 10),Z3216,Z3216⟩⟩,⟨⟨Z512,(R Z4736 u76 76),Z512,Z512⟩,⟨Z1412,Z5239,Z1412,Z1412⟩,⟨(R u112 Z2495 112),(R (R (R Z6394 u54 54) u88 88) u118 118),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3432,Z7220,Z3432,Z3432⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4838,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1654 u88 88),Z5456,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2750 u118 118),(R Z6750 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3644,(R (R Z7472 u54 54) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4028,Z7717,(R u65 Z68 65)⟩,⟨(R u86 Z1057 86),(R Z4999 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2030,Z5686,Z2030,Z2030⟩,⟨(R u127 Z3063 127),(R (R Z6999 u54 54) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4396 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1293,(R Z5126 u78 78),Z1293,Z1293⟩,⟨Z2215,Z6054,Z2215,Z2215⟩,⟨(R u63 Z3241 63),(R Z7124 u10 10),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z618,(R Z4756 u78 78),Z618,Z618⟩,⟨Z1470,Z5263,Z1470,Z1470⟩,⟨(R u113 Z2528 113),Z6530,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3489,(R (R Z7255 u54 54) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u86 Z902 86),Z4878,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R Z1763 u102 102),Z5500,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2866,(R Z6799 u88 88),Z2866,Z2866⟩,⟨Z3703,(R Z7512 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4098 u76 76),Z7775,(R u65 Z129 65)⟩,⟨Z1129,(R Z5041 u76 76),Z1129,Z1129⟩,⟨Z2104,Z5733,Z2104,Z2104⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7041 u10 10),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z377,Z4492,Z377,Z377⟩,⟨Z1366,(R Z5165 u78 78),Z1366,Z1366⟩,⟨Z2317,(R Z6134 u10 10),Z2317,Z2317⟩,⟨(R u63 Z3266 63),(R (R Z7149 u10 10) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z695,Z4778,Z695,Z695⟩,⟨Z1503,Z5301,Z1503,Z1503⟩,⟨(R u49 Z2549 49),(R (R Z6623 u54 54) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3542,(R Z7308 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z953,Z4902,Z953,Z953⟩,⟨(R u100 Z1848 100),(R Z5530 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2921 49),(R (R Z6867 u54 54) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3774,(R (R (R Z7550 u54 54) u88 88) u118 118),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R (R Z7632 u54 54) u118 118),(R u1 Z18 1)⟩,⟨Z982,(R Z4932 u76 76),Z982,Z982⟩,⟨(R u38 Z1928 38),(R Z5575 u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2989,Z6905,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z213 1),Z4210,(R (R (R Z7852 u54 54) u116 116) u118 118),(R u1 Z213 1)⟩,⟨Z1190,(R Z5071 u78 78),Z1190,Z1190⟩,⟨(R u44 Z2137 44),Z5831,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3177,(R (R Z7082 u10 10) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),Z4668,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z5219,Z1400,Z1400⟩,⟨(R u38 Z2366 38),(R (R Z6226 u54 54) u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3327,Z7180,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),(R Z4820 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5437,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2665,(R Z6731 u10 10),Z2665,Z2665⟩,⟨Z3615,(R (R Z7381 u54 54) u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R (R Z7671 u54 54) u118 118),(R u1 Z36 1)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z4972 u76 76) u90 90),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2004,Z5644,Z2004,Z2004⟩,⟨(R u63 Z3024 63),(R Z6955 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z300,Z4348,Z300,Z300⟩,⟨Z1273,(R (R Z5107 u78 78) u90 90),Z1273,Z1273⟩,⟨Z2179,Z5867,Z2179,Z2179⟩,⟨(R Z3225 u118 118),(R (R Z7104 u10 10) u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4740 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1427,Z5245,Z1427,Z1427⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z6402,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3452,Z7231,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4846,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1659,Z5461,Z1659,Z1659⟩,⟨(R u63 Z2826 63),(R Z6761 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3671,(R Z7489 u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z87,Z4045,(R Z7731 u116 116),Z87⟩,⟨Z1065,(R Z5006 u76 76),Z1065,Z1065⟩,⟨(R u38 Z2046 38),Z5699,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u44 Z3079 44),(R (R Z7014 u54 54) u118 118),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z353,(R Z4420 u90 90),Z353,Z353⟩,⟨Z1301,(R Z5132 u78 78),Z1301,Z1301⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z6095 u54 54) u118 118),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u127 Z3249 127),(R Z7128 u10 10),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4762 u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1480,Z5285,Z1480,Z1480⟩,⟨(R u113 Z2532 113),(R Z6558 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,(R Z7269 u116 116),Z3496,Z3496⟩⟩,⟨⟨Z922,Z4884,Z922,Z922⟩,⟨(R Z1787 u36 36),Z5508,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2882 u54 54),(R Z6815 u116 116),(R Z2882 u54 54),(R Z2882 u54 54)⟩,⟨Z3725,(R (R (R Z7520 u54 54) u88 88) u118 118),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z146,(R Z4114 u76 76),Z7807,Z146⟩,⟨Z1135,(R Z5046 u76 76),Z1135,Z1135⟩,⟨Z2109,Z5738,Z2109,Z2109⟩,⟨(R u63 Z3125 63),(R Z7045 u10 10),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z383,Z4524,Z383,Z383⟩,⟨Z1375,(R Z5175 u78 78),Z1375,Z1375⟩,⟨Z2329,(R Z6147 u10 10),Z2329,Z2329⟩,⟨(R u63 Z3273 63),(R (R Z7155 u10 10) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4783,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1510,Z5306,Z1510,Z1510⟩,⟨(R u113 Z2576 113),(R Z6643 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3563,(R (R (R Z7318 u54 54) u88 88) u118 118),Z3563,Z3563⟩⟩,⟨⟨Z965,(R (R (R Z4907 u76 76) u78 78) u90 90),Z965,Z965⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5536 u90 90),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u113 Z2943 113),(R Z6882 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3799,(R (R (R (R Z7564 u54 54) u88 88) u116 116) u118 118),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R (R Z7641 u54 54) u118 118),(R u65 Z22 65)⟩,⟨Z986,(R (R Z4952 u76 76) u90 90),Z986,Z986⟩,⟨(R u38 Z1935 38),(R Z5584 u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2997,Z6911,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z227 65),Z4252,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,(R Z5090 u78 78),Z1200,Z1200⟩,⟨Z2142,Z5840,Z2142,Z2142⟩,⟨Z3200,(R (R Z7086 u10 10) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z452 65),Z4688,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R Z5223 u90 90),Z1404,Z1404⟩,⟨(R u112 Z2377 112),(R (R Z6342 u54 54) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3353,(R Z7202 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z758,(R Z4825 u90 90),Z758,Z758⟩,⟨Z1627,Z5442,Z1627,Z1627⟩,⟨(R Z2673 u36 36),(R Z6736 u10 10),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3619,(R (R (R Z7395 u54 54) u116 116) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3980 u78 78),(R (R (R Z7685 u54 54) u116 116) u118 118),(R u1 Z42 1)⟩,⟨Z1023,(R (R Z4977 u76 76) u90 90),Z1023,Z1023⟩,⟨Z2010,Z5652,Z2010,Z2010⟩,⟨(R u127 Z3045 127),Z6972,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4360,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1282 u90 90),(R (R Z5112 u78 78) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2183 u108 108),(R Z5958 u10 10),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3229 u118 118),(R Z7108 u10 10),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4746 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1442 u90 90),Z5252,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2510 49),(R (R Z6442 u54 54) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3458,Z7241,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4852,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5487,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2841 127),(R Z6776 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3680,(R Z7501 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4062 u76 76),(R Z7751 u116 116),(R u1 Z104 1)⟩,⟨(R u86 Z1110 86),(R Z5011 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u100 Z2063 100),Z5706,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u44 Z3088 44),(R (R Z7032 u54 54) u118 118),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z366,Z4444,Z366,Z366⟩,⟨Z1310,(R Z5137 u78 78),Z1310,Z1310⟩,⟨(R u44 Z2246 44),(R Z6110 u10 10),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3254 127),(R (R (R Z7135 u10 10) u54 54) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4767 u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1491,Z5291,Z1491,Z1491⟩,⟨(R u113 Z2536 113),Z6574,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3505,(R (R Z7276 u54 54) u118 118),Z3505,Z3505⟩⟩,⟨⟨Z939,Z4889,Z939,Z939⟩,⟨(R u100 Z1796 100),(R Z5518 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6826 u116 116),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3735,(R Z7525 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4130 u78 78),Z7819,(R Z166 u36 36)⟩,⟨Z1167,(R Z5054 u76 76),Z1167,Z1167⟩,⟨Z2115,Z5744,Z2115,Z2115⟩,⟨(R u63 Z3138 63),(R (R Z7050 u10 10) u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4544,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1382,(R Z5184 u78 78),Z1382,Z1382⟩,⟨Z2341,(R (R (R Z6162 u10 10) u54 54) u118 118),Z2341,Z2341⟩,⟨(R u127 Z3294 127),(R (R Z7160 u10 10) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4802,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1519,(R Z5418 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2597 49),(R (R Z6667 u54 54) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3572,(R (R Z7341 u54 54) u118 118),Z3572,Z3572⟩⟩,⟨⟨Z970,(R (R Z4914 u76 76) u78 78),Z970,Z970⟩,⟨Z1871,(R Z5541 u90 90),Z1871,Z1871⟩,⟨(R u113 Z2953 113),(R (R Z6887 u10 10) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3827,Z7571,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R Z7649 u116 116),(R u65 Z27 65)⟩,⟨Z990,(R Z4959 u76 76),Z990,Z990⟩,⟨(R (R u38 Z1948 38) u54 54),Z5605,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨Z3008,(R Z6929 u116 116),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z238 65),Z4322,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1204 u22 22),(R Z5096 u78 78),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2150 44),Z5851,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3209,(R (R (R (R Z7093 u10 10) u54 54) u88 88) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4708,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1408,(R Z5232 u90 90),Z1408,Z1408⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6367 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3393,(R (R (R Z7213 u54 54) u88 88) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z763 15),Z4833,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1631,Z5449,Z1631,Z1631⟩,⟨(R u113 Z2739 113),(R (R Z6745 u10 10) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,(R (R Z7442 u54 54) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4004,(R (R Z7703 u54 54) u118 118),(R u65 Z64 65)⟩,⟨(R Z1048 u22 22),(R Z4988 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2025 u111 111),Z5658,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u127 Z3056 127),(R (R Z6980 u54 54) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4376 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1287,(R Z5119 u78 78),Z1287,Z1287⟩,⟨Z2187,(R (R Z6022 u54 54) u118 118),Z2187,Z2187⟩,⟨(R u63 Z3235 63),(R (R (R Z7116 u10 10) u54 54) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z582,(R Z4751 u78 78),Z582,Z582⟩,⟨(R (R Z1446 u76 76) u90 90),Z5257,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2524 49),Z6466,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,Z7249,Z3464,Z3464⟩⟩,⟨⟨(R Z886 u22 22),Z4857,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1712,Z5492,Z1712,Z1712⟩,⟨(R u127 Z2850 127),(R Z6793 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3688,(R Z7508 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4080 u76 76),(R (R Z7764 u54 54) u118 118),(R u65 Z118 65)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z5035 u76 76),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z5729,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3110,(R Z7037 u10 10),Z3110,Z3110⟩⟩,⟨⟨Z373,Z4464,Z373,Z373⟩,⟨Z1343,(R Z5143 u78 78),Z1343,Z1343⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z6119 u10 10),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u127 Z3261 127),(R (R (R Z7143 u10 10) u54 54) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z691,Z4772,Z691,Z691⟩,⟨Z1497,Z5296,Z1497,Z1497⟩,⟨Z2541,(R (R Z6594 u54 54) u118 118),Z2541,Z2541⟩,⟨Z3519,(R (R Z7288 u54 54) u118 118),Z3519,Z3519⟩⟩,⟨⟨Z949,Z4895,Z949,Z949⟩,⟨(R u100 Z1800 100),(R Z5524 u90 90),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z6846 u54 54) u118 118),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3756,(R (R (R Z7537 u54 54) u88 88) u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4160 u78 78),Z7829,(R u100 Z177 100)⟩,⟨(R Z1176 u88 88),(R (R Z5059 u78 78) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2122,Z5751,Z2122,Z2122⟩,⟨(R u127 Z3153 127),(R Z7057 u10 10),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4628,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1392,(R Z5192 u78 78),Z1392,Z1392⟩,⟨(R Z2345 u111 111),(R Z6178 u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7169 u10 10),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4810,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u86 Z1541 86),(R Z5424 u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2633 113),(R (R (R Z6702 u54 54) u116 116) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3578,Z7355,Z3578,Z3578⟩⟩,⟨⟨Z974,(R Z4922 u76 76),Z974,Z974⟩,⟨Z1911,(R Z5564 u90 90),Z1911,Z1911⟩,⟨Z2961,(R Z6892 u10 10),Z2961,Z2961⟩,⟨Z3831,(R (R Z7586 u54 54) u118 118),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,Z7614,(R u1 Z6 1)⟩,⟨Z979,(R Z4929 u76 76),Z979,Z979⟩,⟨(R Z1922 u102 102),(R Z5571 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2981,(R (R (R Z6899 u10 10) u54 54) u118 118),Z2981,Z2981⟩⟩,⟨⟨(R Z188 u76 76),(R Z4184 u78 78),(R (R Z7842 u54 54) u118 118),(R Z188 u76 76)⟩,⟨Z1187,(R Z5067 u78 78),Z1187,Z1187⟩,⟨Z2134,Z5823,Z2134,Z2134⟩,⟨(R u127 Z3165 127),(R Z7071 u10 10),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4656,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1397,Z5215,Z1397,Z1397⟩,⟨(R u38 Z2357 38),Z6207,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3320,Z7176,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),(R Z4815 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5431,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2654,Z6722,Z2654,Z2654⟩,⟨Z3595,(R (R Z7375 u54 54) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,Z7661,(R u65 Z32 65)⟩,⟨Z1010,(R (R Z4967 u76 76) u90 90),Z1010,Z1010⟩,⟨Z2001,Z5635,Z2001,Z2001⟩,⟨(R Z3016 u90 90),(R Z6951 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u86 Z276 86),Z4342,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1239,(R (R Z5102 u78 78) u90 90),Z1239,Z1239⟩,⟨Z2170,Z5861,Z2170,Z2170⟩,⟨Z3219,(R Z7098 u10 10),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4737 u76 76) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1413,Z5240,Z1413,Z1413⟩,⟨(R u112 Z2496 112),(R (R (R Z6395 u54 54) u88 88) u118 118),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3434,Z7226,Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4842,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1655,Z5457,Z1655,Z1655⟩,⟨Z2806,Z6752,Z2806,Z2806⟩,⟨Z3647,(R (R Z7484 u54 54) u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4032,Z7719,(R u65 Z69 65)⟩,⟨(R u86 Z1058 86),(R Z5000 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u38 Z2033 38),Z5690,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3068,(R Z7006 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z344 79),(R Z4400 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1295,(R Z5127 u78 78),Z1295,Z1295⟩,⟨Z2229,Z6061,Z2229,Z2229⟩,⟨(R u63 Z3242 63),(R (R Z7125 u10 10) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4757 u78 78),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1471,Z5265,Z1471,Z1471⟩,⟨(R u113 Z2529 113),Z6543,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3491,Z7257,Z3491,Z3491⟩⟩,⟨⟨(R u86 Z903 86),Z4881,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1765,Z5501,Z1765,Z1765⟩,⟨Z2878,(R (R Z6803 u88 88) u116 116),Z2878,Z2878⟩,⟨Z3704,(R Z7515 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4100 u76 76),(R (R Z7796 u54 54) u118 118),(R u65 Z130 65)⟩,⟨Z1130,(R Z5042 u76 76),Z1130,Z1130⟩,⟨Z2105,Z5735,Z2105,Z2105⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7042 u10 10),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z378,Z4503,Z378,Z378⟩,⟨Z1369,(R Z5166 u78 78),Z1369,Z1369⟩,⟨Z2318,(R Z6135 u10 10),Z2318,Z2318⟩,⟨(R u63 Z3268 63),(R (R (R Z7150 u10 10) u54 54) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z696 u10 10),Z4779,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1504,Z5302,Z1504,Z1504⟩,⟨(R u49 Z2550 49),Z6631,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3546,(R Z7309 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z960,Z4903,Z960,Z960⟩,⟨(R u100 Z1851 100),(R Z5531 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2930 49),Z6873,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3793,(R Z7553 u88 88),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,Z7633,(R u65 Z19 65)⟩,⟨Z983,(R Z4934 u76 76),Z983,Z983⟩,⟨(R u38 Z1929 38),(R Z5578 u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2990,Z6908,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z221 65),Z4232,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1191,(R Z5072 u78 78),Z1191,Z1191⟩,⟨(R u44 Z2138 44),Z5835,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3196,(R (R Z7083 u10 10) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z447 65),Z4672,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,Z5220,Z1401,Z1401⟩,⟨Z2367,(R (R Z6227 u54 54) u118 118),Z2367,Z2367⟩,⟨Z3328,(R Z7185 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z752 79),(R Z4821 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5438,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2670 u36 36),(R Z6732 u10 10),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3616,Z7382,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,Z7672,(R u1 Z38 1)⟩,⟨(R Z1020 u116 116),(R (R Z4973 u76 76) u90 90),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2006,Z5646,Z2006,Z2006⟩,⟨(R u63 Z3025 63),(R (R (R Z6957 u54 54) u88 88) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4350,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1274,(R (R Z5108 u78 78) u90 90),Z1274,Z1274⟩,⟨Z2180,Z5868,Z2180,Z2180⟩,⟨Z3226,(R (R (R Z7105 u10 10) u54 54) u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z551 79),(R Z4743 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1429,Z5247,Z1429,Z1429⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6411,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3454,(R Z7235 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4847,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5462,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2834 127),(R (R Z6762 u54 54) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3672,(R Z7490 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,Z4047,(R (R Z7732 u54 54) u118 118),Z88⟩,⟨Z1075,(R Z5007 u76 76),Z1075,Z1075⟩,⟨(R (R Z2055 u36 36) u48 48),Z5700,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u44 Z3085 44),(R (R Z7020 u54 54) u118 118),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z356,Z4424,Z356,Z356⟩,⟨Z1303,(R Z5133 u78 78),Z1303,Z1303⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6102 u10 10),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u127 Z3250 127),(R Z7130 u10 10),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4763 u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1482,Z5287,Z1482,Z1482⟩,⟨(R u113 Z2533 113),(R Z6559 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,(R (R Z7270 u54 54) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z925,Z4886,Z925,Z925⟩,⟨(R Z1788 u36 36),(R Z5509 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2883 u54 54),(R (R Z6816 u54 54) u118 118),(R Z2883 u54 54),(R Z2883 u54 54)⟩,⟨Z3726,(R Z7521 u88 88),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z158,(R Z4116 u76 76),(R (R Z7813 u54 54) u118 118),Z158⟩,⟨Z1153,(R Z5048 u76 76),Z1153,Z1153⟩,⟨Z2110,Z5740,Z2110,Z2110⟩,⟨(R u63 Z3126 63),(R Z7046 u10 10),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z390,Z4532,Z390,Z390⟩,⟨Z1376,(R Z5176 u78 78),Z1376,Z1376⟩,⟨Z2330,(R Z6155 u10 10),Z2330,Z2330⟩,⟨(R u127 Z3291 127),(R (R (R Z7156 u10 10) u54 54) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4799 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1512,Z5310,Z1512,Z1512⟩,⟨(R u113 Z2577 113),(R (R Z6647 u54 54) u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3564,Z7325,Z3564,Z3564⟩⟩,⟨⟨Z966,(R (R Z4908 u76 76) u78 78),Z966,Z966⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5537 u90 90),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u113 Z2946 113),(R (R Z6883 u54 54) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3800,(R (R Z7565 u88 88) u116 116),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,Z7642,(R u65 Z23 65)⟩,⟨Z987,(R Z4953 u76 76),Z987,Z987⟩,⟨(R u38 Z1937 38),(R Z5585 u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3002,(R Z6914 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z232 65),(R Z4314 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,(R Z5091 u78 78),Z1201,Z1201⟩,⟨Z2144,Z5842,Z2144,Z2144⟩,⟨(R Z3201 u54 54),(R (R Z7088 u10 10) u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z455,Z4692,Z455,Z455⟩,⟨Z1405,(R Z5224 u90 90),Z1405,Z1405⟩,⟨Z2380,(R Z6350 u88 88),Z2380,Z2380⟩,⟨Z3357,(R Z7203 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z759 15),Z4827,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1628,Z5443,Z1628,Z1628⟩,⟨Z2700,(R Z6737 u10 10),Z2700,Z2700⟩,⟨Z3620,(R Z7396 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3992,(R (R Z7687 u54 54) u118 118),(R u1 Z45 1)⟩,⟨(R Z1044 u22 22),(R (R Z4978 u76 76) u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2015,Z5655,Z2015,Z2015⟩,⟨(R u127 Z3049 127),Z6973,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4362,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1283 u90 90),(R (R Z5113 u78 78) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2184 u108 108),(R Z5959 u10 10),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3232 63),(R Z7111 u10 10),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4748 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5253,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2511 49),(R (R Z6443 u54 54) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3460,(R Z7245 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4853,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5488,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2846 127),(R (R Z6777 u54 54) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3682,(R Z7502 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4068 u76 76) u90 90),(R (R Z7752 u54 54) u118 118),(R u65 Z115 65)⟩,⟨(R u86 Z1119 86),(R Z5029 u76 76),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u112 Z2064 112),Z5707,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u44 Z3091 44),(R (R (R Z7034 u54 54) u116 116) u118 118),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z369,Z4448,Z369,Z369⟩,⟨(R Z1311 u10 10),(R Z5140 u78 78),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u44 Z2252 44),(R (R Z6114 u10 10) u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3256 127),(R Z7136 u10 10),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4769,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1494,Z5292,Z1494,Z1494⟩,⟨(R u113 Z2537 113),Z6578,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3506,Z7277,Z3506,Z3506⟩⟩,⟨⟨Z940,Z4891,Z940,Z940⟩,⟨(R u100 Z1797 100),(R Z5519 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z6827 u54 54) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3738,(R Z7527 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4136 u78 78) u90 90),(R (R Z7821 u54 54) u118 118),(R Z167 u36 36)⟩,⟨Z1168,(R Z5055 u76 76),Z1168,Z1168⟩,⟨Z2116,Z5745,Z2116,Z2116⟩,⟨(R u63 Z3140 63),(R (R (R Z7051 u10 10) u54 54) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z401,Z4548,Z401,Z401⟩,⟨Z1388,(R Z5185 u78 78),Z1388,Z1388⟩,⟨(R Z2342 u111 111),(R (R (R Z6163 u10 10) u54 54) u118 118),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3295 127),(R (R (R Z7161 u10 10) u54 54) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4806,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u86 Z1528 86),(R Z5419 u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2598 49),Z6670,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3574,Z7349,Z3574,Z3574⟩⟩,⟨⟨Z971,(R (R Z4915 u76 76) u78 78),Z971,Z971⟩,⟨(R u38 Z1873 38),(R Z5559 u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2955 113),(R Z6888 u10 10),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3828,(R (R Z7576 u54 54) u118 118),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R (R Z7650 u54 54) u118 118),(R u65 Z28 65)⟩,⟨Z995,(R Z4963 u76 76),Z995,Z995⟩,⟨(R (R u38 Z1950 38) u54 54),Z5606,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨Z3012,(R (R Z6930 u54 54) u118 118),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z239 65),Z4326,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1208 u22 22),(R Z5097 u78 78),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2153,Z5852,Z2153,Z2153⟩,⟨Z3210,(R (R Z7094 u10 10) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4732,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1409,(R Z5233 u90 90),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6375 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3395,(R Z7214 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z764 15),Z4835,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1644,Z5451,Z1644,Z1644⟩,⟨(R u113 Z2743 113),(R (R (R Z6746 u10 10) u54 54) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,Z7444,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4008,(R (R Z7710 u54 54) u118 118),(R u65 Z65 65)⟩,⟨(R u86 Z1051 86),(R Z4989 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2027 u111 111),Z5660,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u127 Z3057 127),Z6981,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4378 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1289,(R Z5122 u78 78),Z1289,Z1289⟩,⟨(R Z2188 u108 108),(R (R Z6023 u54 54) u118 118),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3237 63),(R Z7117 u10 10),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4753 u78 78),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1447,Z5260,Z1447,Z1447⟩,⟨(R u113 Z2525 113),Z6470,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,Z7250,Z3465,Z3465⟩⟩,⟨⟨(R Z887 u22 22),Z4858,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1736 u36 36),Z5493,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2852 127),(R Z6794 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3691,(R (R Z7509 u88 88) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4092 u76 76),(R (R (R Z7766 u54 54) u116 116) u118 118),(R u65 Z126 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5036 u76 76),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u112 Z2076 112),Z5730,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7038 u10 10),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z374,Z4468,Z374,Z374⟩,⟨Z1362,(R Z5145 u78 78),Z1362,Z1362⟩,⟨Z2295,(R Z6122 u10 10),Z2295,Z2295⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7144 u10 10),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R Z692 u10 10),Z4773,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1499,Z5297,Z1499,Z1499⟩,⟨(R u49 Z2543 49),(R (R Z6595 u54 54) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3521,(R (R (R Z7290 u54 54) u116 116) u118 118),Z3521,Z3521⟩⟩,⟨⟨Z950,Z4896,Z950,Z950⟩,⟨(R u100 Z1801 100),(R Z5525 u90 90),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R Z6854 u54 54) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,⟨Z3763,(R Z7539 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z179,(R Z4164 u78 78),(R (R (R Z7830 u54 54) u116 116) u118 118),Z179⟩,⟨(R Z1177 u88 88),(R Z5061 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2125,Z5752,Z2125,Z2125⟩,⟨(R u127 Z3154 127),(R Z7059 u10 10),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4640,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1393,(R Z5208 u90 90),Z1393,Z1393⟩,⟨(R Z2347 u111 111),Z6186,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3299 127),(R (R (R (R Z7170 u10 10) u54 54) u116 116) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4811,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1549 u78 78) u90 90),(R Z5425 u90 90),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2634 113),(R (R (R Z6703 u54 54) u116 116) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3579,(R Z7359 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z975,(R (R Z4923 u76 76) u90 90),Z975,Z975⟩,⟨Z1917,(R Z5565 u90 90),Z1917,Z1917⟩,⟨Z2965,(R Z6893 u10 10),Z2965,Z2965⟩,⟨Z3832,Z7587,Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R (R Z7616 u54 54) u118 118),(R u1 Z7 1)⟩,⟨Z980,(R Z4930 u76 76),Z980,Z980⟩,⟨Z1923,(R Z5572 u90 90),Z1923,Z1923⟩,⟨Z2984,(R Z6900 u10 10),Z2984,Z2984⟩⟩,⟨⟨Z194,(R Z4188 u78 78),(R (R (R Z7849 u54 54) u116 116) u118 118),Z194⟩,⟨Z1188,(R Z5068 u78 78),Z1188,Z1188⟩,⟨Z2135,Z5825,Z2135,Z2135⟩,⟨(R u127 Z3166 127),(R (R (R Z7080 u10 10) u54 54) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4662,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1398,Z5216,Z1398,Z1398⟩,⟨Z2358,Z6211,Z2358,Z2358⟩,⟨Z3324,Z7177,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),(R Z4818 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5432,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2658,Z6725,Z2658,Z2658⟩,⟨Z3613,Z7377,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R (R Z7665 u54 54) u118 118),(R u65 Z34 65)⟩,⟨(R Z1017 u88 88),(R (R Z4968 u76 76) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2002,Z5637,Z2002,Z2002⟩,⟨(R Z3017 u90 90),(R Z6952 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u86 Z285 86),Z4344,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1259,(R (R Z5103 u78 78) u90 90),Z1259,Z1259⟩,⟨Z2171,Z5862,Z2171,Z2171⟩,⟨Z3222,(R Z7100 u10 10),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z519 15),(R Z4738 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1414,Z5241,Z1414,Z1414⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),(R Z6398 u88 88),(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨Z3437,Z7227,Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4843,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1656 u88 88),Z5458,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z2814 63),Z6753,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3649,(R (R (R Z7486 u54 54) u116 116) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4040,(R (R Z7728 u54 54) u118 118),(R u65 Z70 65)⟩,⟨(R u86 Z1059 86),(R Z5004 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u38 Z2034 38),Z5691,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3071,Z7008,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z346 79),(R Z4413 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1297,(R Z5130 u78 78),Z1297,Z1297⟩,⟨(R (R Z2236 u108 108) u111 111),Z6069,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u63 Z3247 63),(R (R (R Z7126 u10 10) u54 54) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4760 u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1478,Z5266,Z1478,Z1478⟩,⟨(R u113 Z2530 113),Z6547,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,(R (R Z7263 u54 54) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R Z914 u90 90),Z4882,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1782,Z5506,Z1782,Z1782⟩,⟨(R Z2880 u54 54),(R (R (R Z6804 u54 54) u88 88) u118 118),(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z3706,(R Z7518 u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z139,(R Z4104 u76 76),(R (R Z7801 u54 54) u118 118),Z139⟩,⟨Z1132,(R Z5044 u76 76),Z1132,Z1132⟩,⟨Z2107,Z5736,Z2107,Z2107⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7043 u10 10),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z379,Z4508,Z379,Z379⟩,⟨Z1370,(R Z5169 u78 78),Z1370,Z1370⟩,⟨Z2319,(R Z6143 u10 10),Z2319,Z2319⟩,⟨(R u63 Z3269 63),(R Z7151 u10 10),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z697 u10 10),Z4781,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1506,Z5304,Z1506,Z1506⟩,⟨(R u49 Z2551 49),Z6639,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3547,(R Z7310 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z961,(R (R Z4904 u76 76) u78 78),Z961,Z961⟩,⟨(R u100 Z1857 100),(R Z5534 u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2932 49),(R (R Z6879 u54 54) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3794,(R (R (R Z7555 u54 54) u88 88) u118 118),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,Z7636,(R u65 Z20 65)⟩,⟨Z984,(R Z4935 u76 76),Z984,Z984⟩,⟨(R u38 Z1931 38),(R Z5579 u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2992,Z6909,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z225 65),Z4242,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1192,(R (R Z5088 u78 78) u90 90),Z1192,Z1192⟩,⟨(R u44 Z2139 44),Z5836,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3198 u54 54),(R (R Z7084 u10 10) u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u65 Z449 65),Z4676,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1402,Z5221,Z1402,Z1402⟩,⟨(R u38 Z2368 38),(R (R Z6286 u54 54) u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3351,(R (R Z7186 u54 54) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z754 79),(R Z4823 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1606,Z5440,Z1606,Z1606⟩,⟨(R Z2671 u36 36),(R (R Z6734 u10 10) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3617,(R (R Z7386 u54 54) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3915,(R (R Z7676 u54 54) u118 118),(R u1 Z39 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z4974 u76 76) u90 90),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2007,Z5650,Z2007,Z2007⟩,⟨(R u63 Z3031 63),(R (R Z6969 u54 54) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4352,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1277,(R (R Z5109 u78 78) u90 90),Z1277,Z1277⟩,⟨Z2181,Z5872,Z2181,Z2181⟩,⟨(R Z3227 u118 118),(R Z7106 u10 10),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4744 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1438,Z5250,Z1438,Z1438⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z6414,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨Z3455,(R (R Z7236 u54 54) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4848,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5463,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2837 127),Z6767,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3675,(R (R Z7498 u88 88) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4048,Z7740,(R u1 Z91 1)⟩,⟨(R u86 Z1107 86),(R Z5009 u76 76),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u112 (R u100 Z2061 100) 112),Z5701,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3086,(R (R Z7025 u54 54) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z359,Z4428,Z359,Z359⟩,⟨Z1306,(R Z5135 u78 78),Z1306,Z1306⟩,⟨(R Z2241 u111 111),(R Z6103 u10 10),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3252 127),(R Z7131 u10 10),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4765 u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1483,Z5289,Z1483,Z1483⟩,⟨(R u113 Z2534 113),(R (R Z6562 u54 54) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,Z7274,Z3500,Z3500⟩⟩,⟨⟨Z926,Z4887,Z926,Z926⟩,⟨(R Z1789 u36 36),(R Z5510 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2884,Z6818,Z2884,Z2884⟩,⟨Z3729,(R Z7523 u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4120 u76 76),(R (R (R Z7815 u54 54) u116 116) u118 118),(R Z164 u36 36)⟩,⟨Z1154,(R Z5049 u76 76),Z1154,Z1154⟩,⟨Z2112,Z5741,Z2112,Z2112⟩,⟨(R u63 Z3127 63),(R Z7047 u10 10),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z392,Z4536,Z392,Z392⟩,⟨Z1377,(R Z5177 u78 78),Z1377,Z1377⟩,⟨Z2331,(R (R Z6158 u10 10) u116 116),Z2331,Z2331⟩,⟨(R u127 Z3292 127),(R Z7157 u10 10),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4800,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1513,Z5311,Z1513,Z1513⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z6662 u116 116),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3566,Z7333,Z3566,Z3566⟩⟩,⟨⟨Z967,(R (R Z4909 u76 76) u78 78),Z967,Z967⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z5539 u90 90),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u113 Z2947 113),(R Z6884 u10 10),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3823,(R (R (R Z7566 u54 54) u88 88) u118 118),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,Z7643,(R u65 Z24 65)⟩,⟨Z988,(R Z4954 u76 76),Z988,Z988⟩,⟨(R u38 Z1939 38),(R Z5586 u90 90),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z3003,(R (R Z6915 u54 54) u118 118),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z233 65),Z4318,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1202,(R Z5094 u78 78),Z1202,Z1202⟩,⟨(R u44 Z2147 44),Z5844,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3202 u54 54),(R (R Z7091 u10 10) u88 88),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4700,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1406,(R Z5228 u90 90),Z1406,Z1406⟩,⟨(R u112 Z2386 112),(R Z6354 u88 88),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3359,(R Z7208 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z760 15),Z4831,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1629,Z5447,Z1629,Z1629⟩,⟨(R u49 Z2719 49),(R Z6738 u10 10),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,(R (R Z7397 u54 54) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3996 u90 90),(R (R Z7695 u54 54) u118 118),(R u65 Z62 65)⟩,⟨(R Z1045 u22 22),(R Z4980 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2016,Z5656,Z2016,Z2016⟩,⟨(R u127 Z3050 127),Z6976,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4366,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1285 u90 90),(R (R Z5114 u78 78) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2185 u108 108),Z6007,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3233 63),(R Z7112 u10 10),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z573,(R Z4749 u76 76),Z573,Z573⟩,⟨(R (R Z1444 u76 76) u90 90),Z5255,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),Z6451,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3462,Z7247,Z3462,Z3462⟩⟩,⟨⟨Z864,Z4854,Z864,Z864⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5489,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2847 127),Z6778,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3684,(R Z7504 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4072 u76 76),(R (R Z7757 u54 54) u118 118),(R u65 Z116 65)⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z5033 u76 76),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R u112 Z2065 112),Z5725,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3093,(R Z7035 u116 116),Z3093,Z3093⟩⟩,⟨⟨Z370,Z4452,Z370,Z370⟩,⟨(R Z1314 u10 10),(R Z5141 u78 78),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u44 Z2258 44),(R (R Z6115 u10 10) u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3257 127),(R Z7137 u10 10),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4770 u90 90),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1495,Z5293,Z1495,Z1495⟩,⟨(R u113 Z2538 113),Z6579,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3512,(R (R Z7281 u54 54) u118 118),Z3512,Z3512⟩⟩,⟨⟨Z941,Z4892,Z941,Z941⟩,⟨(R u100 Z1798 100),(R Z5520 u90 90),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6836 u116 116),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,⟨Z3739,(R (R Z7528 u88 88) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z173,(R Z4140 u78 78),Z7822,Z173⟩,⟨Z1171,(R Z5056 u76 76),Z1171,Z1171⟩,⟨Z2119,Z5746,Z2119,Z2119⟩,⟨(R u127 Z3151 127),(R Z7052 u10 10),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4552,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1389,(R Z5190 u78 78),Z1389,Z1389⟩,⟨(R Z2343 u111 111),(R Z6166 u10 10),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7162 u10 10),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4807,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1530,(R Z5420 u90 90),Z1530,Z1530⟩,⟨(R u49 Z2610 49),(R (R Z6693 u54 54) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R Z7350 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z972,(R (R Z4918 u76 76) u78 78),Z972,Z972⟩,⟨(R u38 Z1879 38),(R Z5560 u90 90),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2956 113),(R Z6889 u10 10),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3829,Z7577,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3879,Z7651,(R u65 Z29 65)⟩,⟨Z998,(R Z4964 u76 76),Z998,Z998⟩,⟨Z1977,Z5607,Z1977,Z1977⟩,⟨(R Z3013 u90 90),(R (R Z6944 u54 54) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z244,Z4328,Z244,Z244⟩,⟨Z1235,(R Z5099 u78 78),Z1235,Z1235⟩,⟨Z2167,Z5854,Z2167,Z2167⟩,⟨Z3213,(R Z7095 u10 10),Z3213,Z3213⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4733 u76 76) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1410,(R Z5234 u90 90),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6378 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3397,Z7215,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z766 15),Z4836,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1645,Z5452,Z1645,Z1645⟩,⟨(R u113 Z2744 113),(R Z6747 u10 10),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,(R (R Z7451 u54 54) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4020,(R Z7715 u116 116),(R u65 Z66 65)⟩,⟨(R u86 Z1052 86),(R Z4991 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2028 u111 111),Z5661,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u127 Z3061 127),(R (R Z6990 u54 54) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4380 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1290,(R Z5124 u78 78),Z1290,Z1290⟩,⟨Z2189,(R Z6030 u10 10),Z2189,Z2189⟩,⟨(R u63 Z3238 63),(R Z7118 u10 10),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4754 u78 78) u90 90),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1468,Z5261,Z1468,Z1468⟩,⟨(R u113 Z2526 113),(R (R Z6486 u54 54) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3467,Z7251,Z3467,Z3467⟩⟩,⟨⟨Z888,Z4876,Z888,Z888⟩,⟨(R u100 Z1752 100),Z5496,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2855,(R Z6795 u88 88),Z2855,Z2855⟩,⟨Z3697,(R (R (R Z7510 u54 54) u88 88) u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4094 u76 76),(R (R Z7768 u54 54) u118 118),(R u65 Z127 65)⟩,⟨(R (R u86 Z1127 86) u118 118),(R Z5039 u76 76),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z2083,Z5731,Z2083,Z2083⟩,⟨(R Z3119 u116 116),(R (R Z7039 u10 10) u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z375,Z4472,Z375,Z375⟩,⟨Z1363,(R Z5146 u78 78),Z1363,Z1363⟩,⟨Z2300,(R Z6123 u10 10),Z2300,Z2300⟩,⟨Z3264,(R Z7146 u10 10),Z3264,Z3264⟩⟩,⟨⟨(R Z693 u10 10),Z4776,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1500,Z5298,Z1500,Z1500⟩,⟨(R u49 Z2544 49),Z6598,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3525,(R (R Z7292 u54 54) u118 118),Z3525,Z3525⟩⟩,⟨⟨Z951,Z4897,Z951,Z951⟩,⟨Z1817,(R Z5527 u90 90),Z1817,Z1817⟩,⟨Z2912,(R (R Z6861 u54 54) u118 118),Z2912,Z2912⟩,⟨Z3765,(R (R (R Z7544 u54 54) u88 88) u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4168 u78 78),(R Z7831 u116 116),(R u100 Z180 100)⟩,⟨(R Z1179 u88 88),(R Z5062 u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2130,Z5817,Z2130,Z2130⟩,⟨(R u127 Z3162 127),(R Z7061 u10 10),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,Z4644,Z406,Z406⟩,⟨Z1394,Z5209,Z1394,Z1394⟩,⟨Z2348,Z6194,Z2348,Z2348⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7171 u10 10) u116 116),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4812,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5428 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z6710 u54 54) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,(R (R Z7360 u54 54) u118 118),Z3589,Z3589⟩⟩,⟨⟨Z976,(R Z4924 u76 76),Z976,Z976⟩,⟨(R Z1918 u102 102),(R Z5567 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2977,(R Z6894 u10 10),Z2977,Z2977⟩,⟨Z3842,(R (R Z7595 u54 54) u118 118),Z3842,Z3842⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33713 ok33713)
