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
private def s25876 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 756683905725431824) (lf 57349) (lf 57349)) (node (lf 92919873962120) (lf 8855274920576303972398) (lf 92919873962120) (lf 92919873962120)) (node (lf 102158438020456222141603906) (lf 9002839845076273135624) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389566557) (lf 891816085010481200) (lf 8389566557) (lf 8389566557))) (node (node (lf 2885787659) (lf 9298275985030361579536) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376620322978) (lf 8855364996966898057270) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139083) (lf 8117396131735627300876) (lf 138003542139083) (lf 138003542139083)) (node (lf 3375377) (lf 1098981670956892220) (lf 3375377) (lf 3375377))) (node (node (lf 14228299922) (lf 1117012562409111576) (lf 14228299922) (lf 14228299922)) (node (lf 1116998273120780456) (lf 9298276023513268551766) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7047274567) (lf 882806691967041592) (lf 7047274567) (lf 7047274567)) (lf 3342661)) (node (node (lf 352291) (lf 1135039055815114780) (lf 352291) (lf 352291)) (node (lf 15369674949) (lf 115455701016658) (lf 15369674949) (lf 15369674949)) (node (lf 16846315699) (lf 7453367401470543560740) (lf 16846315699) (lf 16846315699)) (lf 878307490117713936))) (node (node (node (lf 1335435) (lf 8043564121643404345360) (lf 1335435) (lf 1335435)) (node (lf 12684976293) (lf 9298113871936450363438) (lf 12684976293) (lf 12684976293)) (node (lf 8929206032956583854226) (lf 1098953083654569992) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1056891) (lf 115454224498736) (lf 1056891) (lf 1056891))) (node (node (lf 3154255887) (lf 927833887449874456) (lf 3154255887) (lf 3154255887)) (node (lf 11363716799950966136868) (lf 9150666026733141884986) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8389369885) (lf 945832894541742092) (lf 8389369885) (lf 8389369885)) (node (lf 3440927) (lf 1098993765584617552) (lf 3440927) (lf 3440927))) (node (node (lf 3825410057) (lf 819750793317302300) (lf 3825410057) (lf 3825410057)) (node (lf 1548349) (lf 990868890211549196) (lf 1548349) (lf 1548349)) (node (lf 1925227) (lf 107762072289348) (lf 1925227) (lf 1925227)) (lf 3277139)) (node (node (lf 30239724216359) (lf 1134999473396023336) (lf 30239724216359) (lf 30239724216359)) (node (lf 1622212) (lf 81372987654152) (lf 1622212) (lf 1622212)) (node (lf 139104933028053) (lf 91266444820518) (lf 139104933028053) (lf 139104933028053)) (lf 837765199141748782))) (node (node (node (lf 13221601413) (lf 8855256889685120040976) (lf 13221601413) (lf 13221601413)) (node (lf 96218744414351) (lf 1080966172666970164) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319301) (lf 6789140486433576091660) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056431) (lf 909824986633027634) (lf 2056431) (lf 2056431))) (node (node (lf 44531361882121) (lf 113254932578328) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 9298122889031309770816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 91269397610534) (lf 876647) (lf 876647)) (lf 3359023)) (node (node (lf 10478164998020038606860) (lf 131948911951900) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 532543) (lf 105015708942384) (lf 532543) (lf 532543)) (node (lf 7449731119) (lf 134150351650896) (lf 7449731119) (lf 7449731119)) (lf 3309923)) (node (node (lf 8486322024707362447522) (lf 7822347321140702724136) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 663627) (lf 7453223270889304653832) (lf 663627) (lf 663627)) (node (lf 16577880247) (lf 909818389563260966) (lf 16577880247) (lf 16577880247)) (lf 1080977171206242382))) (node (node (node (lf 13356032135) (lf 7896134284241535614992) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446929) (lf 981901273039798324) (lf 62126769446929) (lf 62126769446929)) (node (lf 118211594469526) (lf 891789696731316236) (lf 118211594469526) (lf 118211594469526)) (node (lf 17249018097) (lf 882806689014251576) (lf 17249018097) (lf 17249018097))) (node (node (lf 87970662170760) (lf 963875879145439256) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524816023605) (lf 8855419053356566134862) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876069) (lf 108861583835184) (lf 1876069) (lf 1876069)) (lf 3359035)) (node (node (lf 1269911) (lf 981890277923356700) (lf 1269911) (lf 1269911)) (node (lf 141300197728441) (lf 909835982755938374) (lf 141300197728441) (lf 141300197728441)) (node (lf 17181843694) (lf 882795691481890852) (lf 17181843694) (lf 17181843694)) (lf 3252619)) (node (node (lf 26940786647049) (lf 864786790262145070) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929465358) (lf 828737101985349640) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140754200477880) (lf 1098971775352045610) (lf 140754200477880) (lf 140754200477880)) (lf 1116971880478343184)))) (node (node (node (node (lf 90119) (lf 7600815242275805528080) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 7822284274044454305838) (lf 1400875) (lf 1400875)) (node (lf 120410953392339) (lf 7748479262460251439112) (lf 120410953392339) (lf 120410953392339)) (node (lf 139105067245789) (lf 103361072824368) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 11476770955) (lf 100059182235672) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579237) (lf 8855419040162426601526) (lf 31339638579237) (lf 31339638579237)) (node (lf 990912328639266970) (lf 7453367388276404027404) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522833) (lf 990899676335702084) (lf 3522833) (lf 3522833))) (node (node (lf 1237015) (lf 783718697226534940) (lf 1237015) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 738665112055087112) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16040911015) (lf 990893083024130104) (lf 16040911015) (lf 16040911015)) (lf 3293511)) (node (node (lf 1400995) (lf 6862972514117985091624) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 134148204068959) (lf 1630279) (lf 1630279)) (node (lf 68727597867093) (lf 9002893903664964468772) (lf 68727597867093) (lf 68727597867093)) (lf 1080971122617221136))) (node (node (node (lf 872488965) (lf 819734300642934800) (lf 872488965) (lf 872488965)) (node (lf 103365502861452) (lf 9150666020136072118318) (lf 103365502861452) (lf 103365502861452)) (node (lf 5704933445) (lf 801722106928054284) (lf 5704933445) (lf 5704933445)) (node (lf 1007735) (lf 120953259130928) (lf 1007735) (lf 1007735))) (node (node (lf 9731956871) (lf 1134999473395925016) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855654) (lf 8043708263219759530048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138553297944788) (lf 90169885982756) (lf 138553297944788) (lf 138553297944788)) (node (lf 3195173) (lf 1098999263142936668) (lf 3195173) (lf 3195173))) (node (node (lf 6107144219) (lf 954858784151683100) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 111060607295562) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040943819) (lf 1098986071150985284) (lf 16040943819) (lf 16040943819)) (lf 3211609)) (node (node (lf 88858040197222780681601030) (lf 9150404808059149271080) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 882786899952435208) (lf 1663051) (lf 1663051)) (node (lf 1135043461982863588) (lf 7231952430489609371686) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 954858789453594670))) (node (node (node (lf 1105927) (lf 7896044212248988041232) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 954868679756480564) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330671253) (lf 8117306059743079727116) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058960071049406) (lf 97863514849330) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 82208726765350394861289480) (lf 131948911951896) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 35737953558581) (lf 9150666030031676768320) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925349) (lf 91269397872678) (lf 1925349) (lf 1925349)) (lf 3244337)) (node (node (lf 778273) (lf 1080963973643681820) (lf 778273) (lf 778273)) (node (lf 1581247) (lf 6980100144) (lf 1581247) (lf 1581247)) (node (lf 16175194287) (lf 120956212019292) (lf 16175194287) (lf 16175194287)) (lf 3260777)) (node (node (lf 1384489) (lf 7896161319033439420456) (lf 1384489) (lf 1384489)) (node (lf 761931) (lf 747672308155727880) (lf 761931) (lf 761931)) (node (lf 2039929) (lf 1098969576328790054) (lf 2039929) (lf 2039929)) (lf 1080981569252753494))) (node (node (node (lf 9740061028098481635332) (lf 7896161305839299887120) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466419) (lf 981902372551442484) (lf 1466419) (lf 1466419)) (node (lf 8120885333) (lf 990868890009862156) (lf 8120885333) (lf 8120885333)) (node (lf 17248952513) (lf 8117477220718175928376) (lf 17248952513) (lf 17248952513))) (node (node (lf 10134659219) (lf 1135012667535654936) (lf 10134659219) (lf 10134659219)) (node (lf 35737953443865) (lf 9298239990318203011150) (lf 35737953443865) (lf 35737953443865)) (node (lf 7047258149) (lf 120956211920944) (lf 7047258149) (lf 7047258149)) (lf 3350935)) (node (node (lf 855771900466610318) (lf 954876376337989660) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1153027620231151776) (lf 1098987168514957382) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2097393) (lf 945846087204601892) (lf 2097393) (lf 2097393)) (lf 3187075)) (node (node (lf 57727112224777) (lf 1116988373152989230) (lf 57727112224777) (lf 57727112224777)) (node (lf 130855776895174) (lf 74772159791112) (lf 130855776895174) (lf 130855776895174)) (node (lf 8255135803) (lf 97861903990832) (lf 8255135803) (lf 8255135803)) (lf 79168327090192)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150341744470226436112) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 9150449847353957941294) (lf 12550791339) (lf 12550791339)) (node (lf 120410819158163) (lf 882780299124572168) (lf 120410819158163) (lf 120410819158163)) (node (lf 141304224719037) (lf 107759119401008) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 13624500363) (lf 117653515763736) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 7822284280641524072506) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810525) (lf 9002893890470824935436) (lf 1810525) (lf 1810525)) (node (lf 3375389) (lf 909835981749305414) (lf 3375389) (lf 3375389))) (node (node (lf 12282159251) (lf 927833887449874460) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 1098953083654496264) (lf 103916399648939) (lf 103916399648939)) (node (lf 1108016365720617126) (lf 891816090245054524) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3490127)) (node (node (lf 10773348927599102173218) (lf 8855220874082240544808) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 14430101703) (lf 6567671468958578475016) (lf 14430101703) (lf 14430101703)) (node (lf 112434676557187077582389332) (lf 90166933454884) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 95668450738204))) (node (node (node (lf 4630618117) (lf 954842291477315600) (lf 4630618117) (lf 4630618117)) (node (lf 103365502861452) (lf 864791188308672564) (lf 103365502861452) (lf 103365502861452)) (node (lf 64327135158341) (lf 891794099475628044) (lf 64327135158341) (lf 64327135158341)) (node (lf 974943) (lf 9002839868166017318962) (lf 974943) (lf 974943))) (node (node (lf 13892706443) (lf 864786790262095896) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 7896161332227578953792) (lf 101717107957911) (lf 101717107957911)) (node (lf 2097372) (lf 882795696850763812) (lf 2097372) (lf 2097372)) (lf 3326245)) (node (node (lf 12550627467) (lf 1116988373152940060) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311925) (lf 9932963935) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772246187) (lf 1098987170662613062) (lf 15772246187) (lf 15772246187)) (lf 3391835)) (node (node (lf 100617059377319) (lf 8855274917277769089064) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314800843) (lf 945837294735736840) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135043461982748884) (lf 846767996390572070) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 1080971124630487086))) (node (node (node (lf 4765048839) (lf 7600923328666862616592) (lf 4765048839) (lf 4765048839)) (node (lf 26941189333009) (lf 1116998268757737524) (lf 26941189333009) (lf 26941189333009)) (node (lf 990909030104334484) (lf 747674509326467084) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8658067521) (lf 1098976173398753330) (lf 8658067521) (lf 8658067521))) (node (node (lf 82209907429036952849072136) (lf 954863182198259736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 35737953558569) (lf 8043735292514105196622) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925351) (lf 846770198366617642) (lf 1925351) (lf 1925351)) (lf 3375413)) (node (node (lf 188431) (lf 954865381221548060) (lf 188431) (lf 188431)) (node (lf 1581121) (lf 846777891391242296) (lf 1581121) (lf 1581121)) (node (lf 16040911023) (lf 6789149506826970382372) (lf 16040911023) (lf 16040911023)) (lf 3285391)) (node (node (lf 57727112241189) (lf 8855401018067335692328) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436383245) (lf 7453232278088559411208) (lf 5436383245) (lf 5436383245)) (node (lf 8121032761) (lf 9002812842170206535722) (lf 8121032761) (lf 8121032761)) (lf 79168327057424))) (node (node (node (lf 9731907719) (lf 8043744265628499492880) (lf 9731907719) (lf 9731907719)) (node (lf 92487031301390908245950482) (lf 1135026961187029044) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 189124053745748) (lf 801717704855011340) (lf 189124053745748) (lf 189124053745748)) (node (lf 3285391) (lf 101162049732664) (lf 3285391) (lf 3285391))) (node (node (lf 12013723795) (lf 1117005965339246616) (lf 12013723795) (lf 12013723795)) (node (lf 94300641436780481642561560) (lf 8855419056655101018196) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 7852564549) (lf 846774596413128754) (lf 7852564549) (lf 7852564549)) (lf 3473729)) (node (node (lf 2214797329) (lf 1117005965339246620) (lf 2214797329) (lf 2214797329)) (node (lf 614467) (lf 111057654505546) (lf 614467) (lf 614467)) (node (lf 7718199347) (lf 801730898994544676) (lf 7718199347) (lf 7718199347)) (lf 3416479)) (node (node (lf 57728185999369) (lf 7822239238048180518958) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071970524325265550) (lf 801715505831755784) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980598971) (lf 882806686598234160) (lf 16980598971) (lf 16980598971)) (lf 927820693310242832)))) (node (node (node (node (lf 1335429) (lf 6862972500923845558288) (lf 1335429) (lf 1335429)) (node (lf 15772115115) (lf 9298086850338686091310) (lf 15772115115) (lf 15772115115)) (node (lf 133605092909203) (lf 74773770665992) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153060609606975676) (lf 111056043720752) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 9731940491) (lf 92362466721816) (lf 9731940491) (lf 9731940491)) (node (lf 64325524299813) (lf 9150449853951027707962) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725718605853) (lf 945832893065330700) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490077) (lf 1098989367538090058) (lf 3490077) (lf 3490077))) (node (node (lf 14429905047) (lf 1080956277062172700) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 882782499154460684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13282160193960349040680) (lf 990895282047385660) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3244369)) (node (node (lf 11342749829) (lf 837761893560385576) (lf 11342749829) (lf 11342749829)) (node (lf 14430036103) (lf 630578719991365640) (lf 14430036103) (lf 14430036103)) (node (lf 139104933028083) (lf 828753594659766310) (lf 139104933028083) (lf 139104933028083)) (lf 864783498371137576))) (node (node (node (lf 11074084997) (lf 1134986279256490000) (lf 11074084997) (lf 11074084997)) (node (lf 26941189316623) (lf 1135007169977434164) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045637) (lf 990873291277959180) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105591) (lf 882803390479368242) (lf 2105591) (lf 2105591))) (node (node (lf 1187857) (lf 1135002771930857496) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 9298113881832055013440) (lf 100617327796375) (lf 100617327796375)) (node (lf 2097312) (lf 945846091634065444) (lf 2097312) (lf 2097312)) (lf 3309863)) (node (node (lf 10478020867438799962124) (lf 105557411659804) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 139101174472891) (lf 909817291058266148) (lf 139101174472891) (lf 139101174472891)) (node (lf 1639378441600843876) (lf 111060607369290) (lf 1639378441600843876) (lf 1639378441600843876)) (lf 3318163)) (node (node (lf 127005875314855) (lf 7896071247040891846696) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053955576127045770) (lf 6125057697579801018376) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712130791) (lf 8117450189224807006246) (lf 16712130791) (lf 16712130791)) (lf 107215269134388))) (node (node (node (lf 13355786375) (lf 8855301925681393827856) (lf 13355786375) (lf 13355786375)) (node (lf 62125695688721) (lf 981897974504865844) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761367) (lf 801717702841729036) (lf 1761367) (lf 1761367)) (node (lf 17249050873) (lf 846777891995222072) (lf 17249050873) (lf 17249050873))) (node (node (lf 720655664502898824) (lf 1080966172666970136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136297) (lf 8043744299713359953998) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925283) (lf 97866467393584) (lf 1925283) (lf 1925283)) (lf 3408183)) (node (node (lf 1319067) (lf 1135009369000722460) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288241696) (lf 945863680263340100) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584161841) (lf 747687705076613156) (lf 7584161841) (lf 7584161841)) (lf 3178869)) (node (node (lf 31338833174537) (lf 9150666016837537234984) (lf 31338833174537) (lf 31338833174537)) (node (lf 565261) (lf 765686706665242632) (lf 565261) (lf 565261)) (node (lf 140754200477940) (lf 882798990822244394) (lf 140754200477940) (lf 140754200477940)) (lf 927820693310210064))) (node (node (node (lf 11342520453) (lf 8855419019271705673744) (lf 11342520453) (lf 11342520453)) (node (lf 133603213631667) (lf 7822284278442500816950) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961242) (lf 7231952416195958210572) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211529) (lf 990895278289190972) (lf 3211529) (lf 3211529))) (node (node (lf 14161436819) (lf 1117009263874179096) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184553) (lf 9150566962934502342742) (lf 136902151184553) (lf 136902151184553)) (node (lf 16443547813) (lf 97866467639346) (lf 16443547813) (lf 16443547813)) (lf 3178821)) (node (node (lf 1319057) (lf 1135023662652096540) (lf 1319057) (lf 1319057)) (node (lf 1663171) (lf 12818645072) (lf 1663171) (lf 1663171)) (node (lf 16443662515) (lf 828752496758816804) (lf 16443662515) (lf 16443662515)) (lf 3408255)) (node (node (lf 101716168335497) (lf 9297978763947629002798) (lf 101716168335497) (lf 101716168335497)) (node (lf 7583965201) (lf 7453313342881852227592) (lf 7583965201) (lf 7583965201)) (node (lf 16846250171) (lf 945857082320945200) (lf 16846250171) (lf 16846250171)) (lf 1080943082922541072))))) (node (node (node (node (node (lf 90117) (lf 6715371526736136437776) (lf 90117) (lf 90117)) (node (lf 828755251310133384) (lf 9150422825756193669166) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 102158438002440724053245970) (lf 7231970428395444469768) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389566525) (lf 909830483788398640) (lf 8389566525) (lf 8389566525))) (node (node (lf 5033517067) (lf 92361661317144) (lf 5033517067) (lf 5033517067)) (node (lf 1089971177395601554) (lf 9150512902146787754038) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733373595) (lf 828739304229896204) (lf 121510733373595) (lf 121510733373595)) (node (lf 3408145) (lf 909834882237677636) (lf 3408145) (lf 3408145))) (node (node (lf 116558232961156) (lf 1117024657037197336) (lf 116558232961156) (lf 116558232961156)) (node (lf 136352328261800) (lf 9298276037806919712880) (lf 136352328261800) (lf 136352328261800)) (node (lf 7047274535) (lf 909828289731313720) (lf 7047274535) (lf 7047274535)) (lf 3162439)) (node (node (lf 417827) (lf 1135043453861691420) (lf 417827) (lf 417827)) (node (lf 14295801989) (lf 1098993765584724050) (lf 14295801989) (lf 14295801989)) (node (lf 16309182643) (lf 882795692287361060) (lf 16309182643) (lf 16309182643)) (lf 954852740864573456))) (node (node (node (lf 1335443) (lf 8855220860888101011472) (lf 1335443) (lf 1335443)) (node (lf 11476967565) (lf 8855401021365870575662) (lf 11476967565) (lf 11476967565)) (node (lf 8929206034056095482002) (lf 738671712144752652) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1056887) (lf 120952453726256) (lf 1056887) (lf 1056887))) (node (node (lf 5301739535) (lf 981877083783626776) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 9298239979323086733370) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 9002956940865608237068) (lf 14832853205) (lf 14832853205)) (node (lf 3490079) (lf 120953259130960) (lf 3490079) (lf 3490079))) (node (node (lf 10330428900450345598984) (lf 837765192095219740) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026805) (lf 76972794044428) (lf 35738222026805) (lf 35738222026805)) (node (lf 876619) (lf 945863683820109892) (lf 876619) (lf 876619)) (lf 3293523)) (node (node (lf 30239321546759) (lf 7084369471799921393704) (lf 30239321546759) (lf 30239321546759)) (node (lf 13289160840) (lf 801722106659618824) (lf 13289160840) (lf 13289160840)) (node (lf 136905641205973) (lf 7231925408891845099558) (lf 136905641205973) (lf 136905641205973)) (lf 864786796906020910))) (node (node (node (lf 11074183301) (lf 9150404794865009737744) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971431) (lf 1116994970222805044) (lf 131403384971431) (lf 131403384971431)) (node (lf 117112149942421) (lf 7231862344203410636812) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023663) (lf 9002920932959310135346) (lf 2023663) (lf 2023663))) (node (node (lf 44533509398541) (lf 116553870114840) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653869361651826838) (lf 8855419045659984740416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942183) (lf 846767999343362086) (lf 942183) (lf 942183)) (lf 3506479)) (node (node (lf 10478164998020239958028) (lf 136347495333916) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516155) (lf 111057050353712) (lf 516155) (lf 516155)) (node (lf 16175194347) (lf 990907376675291218) (lf 16175194347) (lf 16175194347)) (lf 3178857)) (node (node (lf 8486285992611741450374) (lf 8855364989270316662824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436432397) (lf 738665111048454152) (lf 5436432397) (lf 5436432397)) (node (lf 16577781975) (lf 945847186716491814) (lf 16577781975) (lf 16577781975)) (lf 1117005968225271886))) (node (node (node (lf 1122313) (lf 8043708236831480463376) (lf 1122313) (lf 1122313)) (node (lf 11216124835161333678120) (lf 1080980466318344244) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 135254360342678) (lf 909804095509233676) (lf 135254360342678) (lf 135254360342678)) (node (lf 2105593) (lf 9002893914660080746552) (lf 2105593) (lf 2105593))) (node (node (lf 87970662154376) (lf 981890277923356696) (lf 87970662154376) (lf 87970662154376)) (node (lf 31339638497305) (lf 9150566958536455831630) (lf 31339638497305) (lf 31339638497305)) (node (lf 860261) (lf 111060607123504) (lf 860261) (lf 860261)) (lf 3391803)) (node (node (lf 1269903) (lf 1080969471201902620) (lf 1269903) (lf 1269903)) (node (lf 869299194305118368) (lf 108858027147334) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1974510) (lf 891802890870849572) (lf 1974510) (lf 1974510)) (lf 3424633)) (node (node (lf 57727649128485) (lf 954858784151732270) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929432590) (lf 846751500763267080) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140754200461496) (lf 828760191729549360) (lf 140754200461496) (lf 140754200461496)) (lf 1134986279256260624)))) (node (node (node (node (lf 155655) (lf 7822176171160722800656) (lf 155655) (lf 155655)) (node (lf 10994736881380318601250) (lf 7896071250339426730030) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605092925651) (lf 8117414143935113560072) (lf 133605092925651) (lf 133605092925651)) (node (lf 139105067245757) (lf 1098981670956531760) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 13624254603) (lf 102258473926680) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864371) (lf 9150666024534118629430) (lf 64325255864371) (lf 64325255864371)) (node (lf 1126020867820241050) (lf 882782498147827724) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3375385) (lf 107759119499332) (lf 3375385) (lf 3375385))) (node (node (lf 3691192343) (lf 92362466721820) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665770) (lf 74773166686216) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16577781959) (lf 101165002719288) (lf 16577781959) (lf 16577781959)) (lf 3359055)) (node (node (lf 1466531) (lf 7084333443002902364200) (lf 1466531) (lf 1466531)) (node (lf 12027736550504854511682) (lf 666609719791681544) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727597867061) (lf 909817291662245924) (lf 68727597867061) (lf 68727597867061)) (lf 95668450738200))) (node (node (node (lf 2483101701) (lf 837748699420852240) (lf 2483101701) (lf 2483101701)) (node (lf 12617859236) (lf 9298239972726016966702) (lf 12617859236) (lf 12617859236)) (node (lf 7852433491) (lf 828743704692326412) (lf 7852433491) (lf 7852433491)) (node (lf 1007727) (lf 134148204068912) (lf 1007727) (lf 1007727))) (node (node (lf 11745239183) (lf 95661001654296) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 8855365002464456196160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 801730903557947428) (lf 778331) (lf 778331)) (lf 3227941)) (node (node (lf 6107389979) (lf 963865983540641820) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860085) (lf 9932890192) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040943787) (lf 909835986312708166) (lf 16040943787) (lf 16040943787)) (lf 3277145)) (node (node (lf 88859811120685952419553314) (lf 7084387486198430908456) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6107553867) (lf 891794099207192584) (lf 6107553867) (lf 6107553867)) (node (lf 1135043461982863572) (lf 828753596270444582) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 963865988708352046))) (node (node (node (lf 2617319431) (lf 8855274904083629555728) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260750) (lf 963875879145439284) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206549) (lf 738667311682322444) (lf 134705007206549) (lf 134705007206549)) (node (lf 2105473) (lf 1098976173398556722) (lf 2105473) (lf 2105473))) (node (node (lf 82209907356971112272592904) (lf 136347495333912) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339772813353) (lf 9298239982621621616704) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990885) (lf 91269398069286) (lf 1990885) (lf 1990885)) (lf 3326257)) (node (node (lf 221207) (lf 1135007169977434140) (lf 221207) (lf 221207)) (node (lf 1564859) (lf 134148203995184) (lf 1564859) (lf 1564859)) (node (lf 16040943823) (lf 1098999265290518620) (lf 16040943823) (lf 16040943823)) (lf 3309929)) (node (node (lf 26940786663461) (lf 8855392010868080934952) (lf 26940786663461) (lf 26940786663461)) (node (lf 614413) (lf 6789149491433807593480) (lf 614413) (lf 614413)) (node (lf 8121131113) (lf 1098969576328986662) (lf 8121131113) (lf 8121131113)) (lf 79166716444688))) (node (node (node (lf 9740061028098951421958) (lf 8855391997673941401616) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 32439284441139) (lf 1080981565829988404) (lf 32439284441139) (lf 32439284441139)) (node (lf 5839167513) (lf 76972793659404) (lf 5839167513) (lf 5839167513)) (node (lf 2105537) (lf 909828286778523704) (lf 2105537) (lf 2105537))) (node (node (lf 10403094675) (lf 954876376337989656) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023593) (lf 9298276019115222040654) (lf 66524816023593) (lf 66524816023593)) (node (lf 958565) (lf 9932963888) (lf 958565) (lf 958565)) (lf 3375425)) (node (node (lf 2214830105) (lf 963883575726948380) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231119008) (lf 111057050402890) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990771) (lf 990882084149395492) (lf 1990771) (lf 1990771)) (lf 3219847)) (node (node (lf 31339370061833) (lf 1135002771930906670) (lf 31339370061833) (lf 31339370061833)) (node (lf 113813011087502) (lf 990866690986606600) (lf 113813011087502) (lf 113813011087502)) (node (lf 16980599027) (lf 97863514603568) (lf 16980599027) (lf 16980599027)) (lf 819734300642738192)))) (node (node (node (node (lf 1106053) (lf 9297915697060171284496) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 9298023799943902789678) (lf 11745452171) (lf 11745452171)) (node (lf 133604958691475) (lf 882780300735184904) (lf 133604958691475) (lf 133604958691475)) (node (lf 141304224522429) (lf 1098986069003108400) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 7453250302387237781643) (lf 131948911755288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286629) (lf 7896071256936496496698) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398294557) (lf 891789699013197836) (lf 51133398294557) (lf 51133398294557)) (node (lf 3391773) (lf 108858631127110) (lf 3391773) (lf 3391773))) (node (node (lf 14429642899) (lf 954855485616750620) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393267) (lf 81373256474636) (lf 138001394393267) (lf 138001394393267)) (node (lf 66528037642281) (lf 909830488754569276) (lf 66528037642281) (lf 66528037642281)) (lf 3539279)) (node (node (lf 10773348921001831055364) (lf 9150368779262130241576) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503843527) (lf 6789032397843495747592) (lf 15503843527) (lf 15503843527)) (node (lf 112434676557187077582389300) (lf 1098968476817162276) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 131948911812636))) (node (node (node (lf 4630814725) (lf 963849490866274320) (lf 4630814725) (lf 4630814725)) (node (lf 12617810060) (lf 954863182198259764) (lf 12617810060) (lf 12617810060)) (node (lf 6241820741) (lf 909808497985142796) (lf 6241820741) (lf 6241820741)) (node (lf 909407) (lf 846774593460338738) (lf 909407) (lf 909407))) (node (node (lf 11745222791) (lf 954858784151683096) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 8043735284817523802176) (lf 135802102669491) (lf 135802102669491)) (node (lf 1802400) (lf 891802896105521188) (lf 1802400) (lf 1802400)) (lf 3162407)) (node (node (lf 14698111115) (lf 1135002771930857500) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 134153237594228) (lf 68723839311901) (lf 68723839311901)) (node (lf 1126030764498567338) (lf 111060607172682) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3440987)) (node (node (lf 96218610196615) (lf 9297996775047603634216) (lf 96218610196615) (lf 96218610196615)) (node (lf 129206509461643) (lf 990873291009523720) (lf 129206509461643) (lf 129206509461643)) (node (lf 8121147447) (lf 7453367402570055188518) (lf 8121147447) (lf 8121147447)) (lf 1116988376039227438))) (node (node (node (lf 9597689991) (lf 7822284257551779889168) (lf 9597689991) (lf 9597689991)) (node (lf 62125695688745) (lf 1135012667535654964) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098999269653364884) (lf 747674510937079820) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8658034801) (lf 7453331383668640809016) (lf 8658034801) (lf 8658034801))) (node (node (lf 82209907429036952849055752) (lf 1080963973643681816) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 35737953558553) (lf 8855392031758801862734) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990887) (lf 882798995385647146) (lf 1990887) (lf 1990887)) (lf 3424565)) (node (node (lf 778263) (lf 963872580610506780) (lf 778263) (lf 778263)) (node (lf 35738222010417) (lf 891820484734795844) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040714415) (lf 7231871364596804927524) (lf 16040714415) (lf 16040714415)) (lf 3482023)) (node (node (lf 31339370061863) (lf 9298122875837170237480) (lf 31339370061863) (lf 31339370061863)) (node (lf 761937) (lf 747672310303211528) (lf 761937) (lf 761937)) (node (lf 113643749955258445950943288) (lf 828755795293700138) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 819734300642705424))) (node (node (node (lf 11342520455) (lf 8855401004873196158992) (lf 11342520455) (lf 11342520455)) (node (lf 92487031319405306755432466) (lf 1117024657037197364) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 189124053745688) (lf 801717706465624076) (lf 189124053745688) (lf 189124053745688)) (node (lf 3293443) (lf 1098979471933440056) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 1135020364117164056) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719529) (lf 9150666041026793046100) (lf 106115288719529) (lf 106115288719529)) (node (lf 7852564517) (lf 882803393432158258) (lf 7852564517) (lf 7852564517)) (lf 3506497)) (node (node (lf 4362346521) (lf 963886874261880860) (lf 4362346521) (lf 4362346521)) (node (lf 680003) (lf 1098989367538212938) (lf 680003) (lf 680003)) (node (lf 16577896691) (lf 9002812838871671652388) (lf 16577896691) (lf 16577896691)) (lf 3506557)) (node (node (lf 89464347826474012186542088) (lf 8043600166933097791534) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7583965263) (lf 801715507442368520) (lf 7583965263) (lf 7583965263)) (node (lf 16846315739) (lf 891813885987192880) (lf 16846315739) (lf 16846315739)) (lf 954842291477118992)))) (node (node (node (node (lf 1138823) (lf 7084333429808762830864) (lf 1138823) (lf 1138823)) (node (lf 15771984011) (lf 7896161322331974303790) (lf 15771984011) (lf 15771984011)) (node (lf 8929206034056162730178) (lf 1098953083654373384) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153060609606779068) (lf 990902974870536240) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 9731940485) (lf 819747494782369816) (lf 9731940485) (lf 9731940485)) (node (lf 11363464596172608782372) (lf 9298023806540972556346) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8389369941) (lf 990868890010124300) (lf 8389369941) (lf 8389369941)) (node (lf 3522845) (lf 990902975675990090) (lf 3522845) (lf 3522845))) (node (node (lf 31337759301641) (lf 1116985074618007580) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150620029082) (lf 891789698409218060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13282196222757368004648) (lf 103364025974844) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3342673)) (node (node (lf 15369314469) (lf 864783491727261736) (lf 15369314469) (lf 15369314469)) (node (lf 127008023109831) (lf 630578721601978376) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905641320661) (lf 846767993437683750) (lf 136905641320661) (lf 136905641320661)) (lf 1080956280485314600))) (node (node (node (lf 13221568645) (lf 7084369458605781860368) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122169870) (lf 864793387331960884) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785989) (lf 81373256548364) (lf 121510330785989) (lf 121510330785989)) (node (lf 2105583) (lf 9002893911361545863218) (lf 2105583) (lf 2105583))) (node (node (lf 26939175854093) (lf 100059182432280) (lf 26939175854093) (lf 26939175854093)) (node (lf 135801968418983) (lf 8043744292016778559552) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 990882087907852324) (lf 843877) (lf 843877)) (lf 3424553)) (node (node (lf 10478164982626875817996) (lf 113254932578332) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16980091067) (lf 90166329475108) (lf 16980091067) (lf 16980091067)) (node (lf 1957999) (lf 1098989369685868618) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 127004935774343) (lf 8855301938875533361192) (lf 127004935774343) (lf 127004935774343)) (node (lf 1053962173196812426) (lf 738665108900970504) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130775) (lf 882796793409601574) (lf 16712130775) (lf 16712130775)) (lf 1080969474624847936))) (node (node (node (lf 11208351879) (lf 9150449830861283524624) (lf 11208351879) (lf 11208351879)) (node (lf 35737416572945) (lf 1080977167783411764) (lf 35737416572945) (lf 35737416572945)) (node (lf 5839151175) (lf 828739301008605196) (lf 5839151175) (lf 5839151175)) (node (lf 17249050865) (lf 9002857885863061717048) (lf 17249050865) (lf 17249050865))) (node (node (lf 720655664502898824) (lf 1116994970222805016) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136281) (lf 8855401038958056620110) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990851) (lf 101165002326064) (lf 1990851) (lf 1990851)) (lf 3424567)) (node (node (lf 1319063) (lf 927847081589604380) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268288176160) (lf 990899676537126980) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7583965233) (lf 7231889378995314442276) (lf 7583965233) (lf 7583965233)) (lf 3195253)) (node (node (lf 57728185999399) (lf 9298239969427482083368) (lf 57728185999399) (lf 57728185999399)) (node (lf 761869) (lf 765686708812726280) (lf 761869) (lf 761869)) (node (lf 1153058410315284664) (lf 882798992432857130) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 954842291477086224))) (node (node (node (lf 11342585993) (lf 9298140877041540218896) (lf 11342585993) (lf 11342585993)) (node (lf 133602945163411) (lf 8855301946572114755638) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357895706) (lf 7305739392490930634764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227913) (lf 103361072988220) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 981902372551442456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565532897448) (lf 9298140915524447191126) (lf 105565532897448) (lf 105565532897448)) (node (lf 15369543845) (lf 97866467835954) (lf 15369543845) (lf 15369543845)) (lf 3195205)) (node (node (lf 1581217) (lf 981902372551442460) (lf 1581217) (lf 1581217)) (node (lf 1728707) (lf 6980100176) (lf 1728707) (lf 1728707)) (node (lf 16577880275) (lf 828752498369429540) (lf 16577880275) (lf 16577880275)) (lf 3441023)) (node (node (lf 101716168319113) (lf 7084387489496965791790) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513271052884099088) (lf 828737103596027912) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846119099) (lf 101162049536048) (lf 16846119099) (lf 16846119099)) (lf 1116971880478375952))))) (node (node (node (node (node (lf 286725) (lf 6862945479326081286160) (lf 286725) (lf 286725)) (node (lf 101166412513416) (lf 9297996778346138517550) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438020455122562727954) (lf 7453331357280361742344) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389369917) (lf 103359462211632) (lf 8389369917) (lf 8389369917))) (node (node (lf 9597722763) (lf 95660598853656) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376418857106) (lf 8855392018564662329398) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139035) (lf 9002839847275296391180) (lf 138003542139035) (lf 138003542139035)) (node (lf 3457297) (lf 909834883848290372) (lf 3457297) (lf 3457297))) (node (node (lf 116558232961156) (lf 1135039055815114776) (lf 116558232961156) (lf 116558232961156)) (node (lf 1531963) (lf 12818571312) (lf 1531963) (lf 1531963)) (node (lf 6912794663) (lf 101165002522680) (lf 6912794663) (lf 6912794663)) (lf 3211591)) (node (node (lf 1351843) (lf 783718697629237288) (lf 1351843) (lf 1351843)) (node (lf 15369543813) (lf 120953259155548) (lf 15369543813) (lf 15369543813)) (node (lf 9224480056519836713138) (lf 8117450188125295378468) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 954870333050617872))) (node (node (node (lf 7158066364012550996100) (lf 9150368766067990708240) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12684976269) (lf 9298122879135705120814) (lf 12684976269) (lf 12684976269)) (node (lf 1744981) (lf 747678911399510028) (lf 1744981) (lf 1744981)) (node (lf 1056879) (lf 6979977264) (lf 1056879) (lf 1056879))) (node (node (lf 5301985295) (lf 1080956277062172696) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 7822347334334842257472) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353243) (lf 990868890815528972) (lf 16980353243) (lf 16980353243)) (node (lf 3522847) (lf 1098999263142838352) (lf 3522847) (lf 3522847))) (node (node (lf 1269787) (lf 864786790262095900) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 1098955282677751820) (lf 35738222026781) (lf 35738222026781)) (node (lf 876587) (lf 990899680093896772) (lf 876587) (lf 876587)) (lf 3342675)) (node (node (lf 56628540153895) (lf 7600878305864728363048) (lf 56628540153895) (lf 56628540153895)) (node (lf 1622152) (lf 828743704423890952) (lf 1622152) (lf 1622152)) (node (lf 139104664461525) (lf 801731998506172454) (lf 139104664461525) (lf 139104664461525)) (lf 878307492130979886))) (node (node (node (lf 13221666949) (lf 9297978747454954586128) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 1135009369000722484) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319253) (lf 7453223273088327909388) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023615) (lf 945853783786258482) (lf 2023615) (lf 2023615))) (node (node (lf 44533509398537) (lf 117653515960344) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653868811560468630) (lf 9150566950839874437184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 882796796362391590) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178801)) (node (node (lf 270363) (lf 138546787024924) (lf 270363) (lf 270363)) (node (lf 516151) (lf 6375997488) (lf 516151) (lf 516151)) (node (lf 16175194343) (lf 115458653880402) (lf 16175194343) (lf 16175194343)) (lf 3211625)) (node (node (lf 8486322021408760414342) (lf 9150512894450206359592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 614469) (lf 8117306057544056471560) (lf 614469) (lf 614469)) (node (lf 16577781943) (lf 990883183661285414) (lf 16577781943) (lf 16577781943)) (lf 1135020366734786638))) (node (node (node (lf 22541666230281) (lf 9150512881256066826256) (lf 22541666230281) (lf 22541666230281)) (node (lf 11216124826914795094032) (lf 1117009263874179124) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135254360244374) (lf 76971183046668) (lf 135254360244374) (lf 135254360244374)) (node (lf 17249018049) (lf 891813886658396216) (lf 17249018049) (lf 17249018049))) (node (node (lf 1204243) (lf 1080969471201902616) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 9298140911126400680014) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852597349) (lf 9932767280) (lf 7852597349) (lf 7852597349)) (lf 3440955)) (node (node (lf 1237135) (lf 1116998268757737500) (lf 1237135) (lf 1237135)) (node (lf 1153027620231151800) (lf 945864779774967878) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17181843694) (lf 909817289648767012) (lf 17181843694) (lf 17181843694)) (lf 3449251)) (node (node (lf 31338833158153) (lf 963865983540690990) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717255) (lf 882780298319101960) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389615707) (lf 846774590507466800) (lf 8389615707) (lf 8389615707)) (lf 756683904920027152)))) (node (node (node (node (lf 155659) (lf 7895963147455695224848) (lf 155659) (lf 155659)) (node (lf 10994736874783047434250) (lf 8043645202929371578414) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 118211795902611) (lf 846751503716155400) (lf 118211795902611) (lf 118211795902611)) (node (lf 139105067049149) (lf 909834881834975280) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11476787339) (lf 105557411463192) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834789) (lf 9298239977124063477814) (lf 33538661834789) (lf 33538661834789)) (node (lf 1126020867820175514) (lf 8117450174931155845132) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3424537) (lf 1098986069003206724) (lf 3424537) (lf 3424537))) (node (node (lf 5838675991) (lf 837761893560287260) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 945830694914506760) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781927) (lf 1098979474081218616) (lf 16577781927) (lf 16577781927)) (lf 3408207)) (node (node (lf 1351717) (lf 7822203205952626606120) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 6124949611188743929864) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528305913909) (lf 945846087204864036) (lf 66528305913909) (lf 66528305913909)) (lf 136350381572120))) (node (node (node (lf 4630585349) (lf 864770297587728400) (lf 4630585349) (lf 4630585349)) (node (lf 11409850508) (lf 9298276001523035996206) (lf 11409850508) (lf 11409850508)) (node (lf 51132995625029) (lf 846758103201841164) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007711) (lf 6936804531906789441586) (lf 1007711) (lf 1007711))) (node (node (lf 13892722831) (lf 819750793317302296) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 9150512907644345892928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 828752501322219556) (lf 778327) (lf 778327)) (lf 3260709)) (node (node (lf 12550627475) (lf 981880382318559260) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 115458653806674) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846250187) (lf 108861583917126) (lf 16846250187) (lf 16846250187)) (lf 3293529)) (node (node (lf 88859811084653856798556166) (lf 7896044225443127574568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7181393995) (lf 909808497716707336) (lf 7181393995) (lf 7181393995)) (node (lf 1117027414004498644) (lf 828753597881057318) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 981880387217866798))) (node (node (node (lf 4764803079) (lf 9150422809263519252496) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 981890277923356724) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 747674507178983436) (lf 134704470204565) (lf 134704470204565)) (node (lf 8658067577) (lf 990889781536456754) (lf 8658067577) (lf 8658067577))) (node (node (lf 82209907429028706310520840) (lf 138546787024920) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 31339772813337) (lf 9298276011418640646208) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876163) (lf 1098969578476568614) (lf 1876163) (lf 1876163)) (lf 3162419)) (node (node (lf 221199) (lf 864793387331960860) (lf 221199) (lf 221199)) (node (lf 1564855) (lf 97862910869554) (lf 1564855) (lf 1564855)) (node (lf 16040943791) (lf 134150351650920) (lf 16040943791) (lf 16040943791)) (lf 3342697)) (node (node (lf 31338833174565) (lf 9150539916047970631720) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241787973) (lf 6936723444023752441864) (lf 6241787973) (lf 6241787973)) (node (lf 66528306077753) (lf 882798990016774186) (lf 66528306077753) (lf 66528306077753)) (lf 756683904919994384))) (node (node (node (lf 9740061028098951421956) (lf 9150539902853831098384) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 30240126951443) (lf 1080983764853276724) (lf 30240126951443) (lf 30240126951443)) (node (lf 8120885273) (lf 1098955282677366796) (lf 8120885273) (lf 8120885273)) (node (lf 3187075) (lf 9002920936257845018680) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 981897974504865816) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 8855401042256591503444) (lf 66524816023577) (lf 66524816023577)) (node (lf 827461) (lf 134150351650864) (lf 827461) (lf 827461)) (lf 3408193)) (node (node (lf 2214830097) (lf 981897974504865820) (lf 2214830097) (lf 2214830097)) (node (lf 565315) (lf 945866978798223434) (lf 565315) (lf 565315)) (node (lf 7852679251) (lf 90166933192740) (lf 7852679251) (lf 7852679251)) (lf 3375485)) (node (node (lf 57728186064937) (lf 6863008546213539004462) (lf 57728186064937) (lf 57728186064937)) (node (lf 130855776895118) (lf 74773770403848) (lf 130855776895118) (lf 130855776895118)) (node (lf 16980599019) (lf 1098976173398310960) (lf 16980599019) (lf 16980599019)) (lf 837748699420655632)))) (node (node (node (node (lf 1138821) (lf 783705503489703952) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 7822347324439237607470) (lf 15772016811) (lf 15772016811)) (node (lf 133605361377491) (lf 945830694042075144) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664395965) (lf 909835981346619440) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1155085) (lf 136347495137304) (lf 1155085) (lf 1155085)) (node (lf 64325524332597) (lf 8043645209526441345082) (lf 64325524332597) (lf 64325524332597)) (node (lf 8389369947) (lf 909804095912099852) (lf 8389369947) (lf 8389369947)) (node (lf 3440925) (lf 1098987168514834502) (lf 3440925) (lf 3440925))) (node (node (lf 12282159239) (lf 963862685005709340) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 738667311078342668) (lf 138001394393259) (lf 138001394393259)) (node (lf 13282196226605860044900) (lf 103364025778236) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3178833)) (node (node (lf 88255274414891845003001860) (lf 9297942731852075089960) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165191) (lf 6936606350433440595976) (lf 13893165191) (lf 13893165191)) (node (lf 112434528969722038816768052) (lf 990882084955062308) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 131948912074780))) (node (node (node (lf 9463472261) (lf 1080943082922737680) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 1080963973643681844) (lf 1433647) (lf 1433647)) (node (lf 7852499029) (lf 81373256351756) (lf 7852499029) (lf 7852499029)) (node (lf 115457138689183988937637950) (lf 9002857882564526833714) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13892706439) (lf 1080959575597105176) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 8855392024062220468288) (lf 101717107859607) (lf 101717107859607)) (node (lf 17181671584) (lf 909817294615035940) (lf 17181671584) (lf 17181671584)) (lf 3211559)) (node (node (lf 14698373275) (lf 100059182432284) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810909) (lf 134150351650911) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389533803) (lf 945866982354993226) (lf 8389533803) (lf 8389533803)) (lf 3473755)) (node (node (lf 127005338443943) (lf 7600923341861002149928) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173398212802) (lf 81372988112904) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986667575) (lf 882796791798988838) (lf 7986667575) (lf 7986667575)) (lf 1135002774548742190))) (node (node (node (lf 10134560903) (lf 7896071233846752313360) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622097) (lf 954876376337989684) (lf 35737416622097) (lf 35737416622097)) (node (lf 1098995421161226388) (lf 7231889365801174908940) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8658034753) (lf 846777890384609336) (lf 8658034753) (lf 8658034753))) (node (node (lf 79724190736521) (lf 1116992771199516696) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023607) (lf 9150539936938691559502) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892515) (lf 909820593149919274) (lf 1892515) (lf 1892515)) (lf 3506485)) (node (node (lf 778255) (lf 1080966172666970140) (lf 778255) (lf 778255)) (node (lf 96716463925156082222497824) (lf 909834883244310596) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8855513644349823500462) (lf 7453232293481722200100) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506545)) (node (node (lf 26940786663433) (lf 8855419032465845207080) (lf 26940786663433) (lf 26940786663433)) (node (lf 663565) (lf 747672311913824264) (lf 663565) (lf 663565)) (node (lf 136905775554745) (lf 846770193803214890) (lf 136905775554745) (lf 136905775554745)) (lf 837748699420622864))) (node (node (node (lf 92918464454789) (lf 9150548910053085855760) (lf 92918464454789) (lf 92918464454789)) (node (lf 92487031319406406267060242) (lf 1135039055815114804) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1794139) (lf 9002812825677532119052) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 882808886426894396) (lf 3350935) (lf 3350935))) (node (node (lf 12013756563) (lf 963886874261880856) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 9298239993616737894484) (lf 136902151184567) (lf 136902151184567)) (node (lf 6778560549) (lf 891810592686915634) (lf 6778560549) (lf 6778560549)) (lf 3522881)) (node (node (lf 4362346513) (lf 1080980466318344220) (lf 4362346513) (lf 4362346513)) (node (lf 1614019) (lf 115455096930384) (lf 1614019) (lf 1614019)) (node (lf 16846332147) (lf 7231952429390097743908) (lf 16846332147) (lf 16846332147)) (lf 3539325)) (node (node (lf 101716168335525) (lf 8855256906177794457646) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436465169) (lf 9002812823478508863496) (lf 5436465169) (lf 5436465169)) (node (lf 16846315707) (lf 909828284765110320) (lf 16846315707) (lf 16846315707)) (lf 963849490866077712)))) (node (node (node (node (lf 1204359) (lf 7822203192758487072784) (lf 1204359) (lf 1204359)) (node (lf 102816082649227) (lf 8855392014166615818286) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043744303020015894674) (lf 9002956938666584981512) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1139548161054572732) (lf 111057654333488) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 79174300680324) (lf 837761893560287256) (lf 79174300680324) (lf 79174300680324)) (node (lf 93091568025198314593337380) (lf 8855392020763685584954) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241820701) (lf 76972793921548) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 990907372917112912) (lf 3359007) (lf 3359007))) (node (node (lf 1677910025) (lf 1134999473395925020) (lf 1677910025) (lf 1677910025)) (node (lf 9224227824150619963546) (lf 909804096918732812) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13282196226605860044840) (lf 1098981673104474172) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3162451)) (node (node (lf 1026913085091496068) (lf 1080956277062271016) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466157489704943750) (lf 738671711876317192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104664576213) (lf 882796790993518630) (lf 139104664576213) (lf 139104664576213)) (lf 95668450787374))) (node (node (node (lf 10000375941) (lf 7822239221555506102288) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122137102) (lf 927843783054671924) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007206611) (lf 1098959682335047692) (lf 134705007206611) (lf 134705007206611)) (node (lf 2105535) (lf 891810588123512882) (lf 2105535) (lf 2105535))) (node (node (lf 26939175854089) (lf 102258474123288) (lf 26939175854089) (lf 26939175854089)) (node (lf 7010591510958326464662) (lf 8855401031261475225664) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876645) (lf 90169886441508) (lf 876645) (lf 876645)) (lf 3162411)) (node (node (lf 10478164998020239958042) (lf 116553870114844) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16980123837) (lf 1098968476817285156) (lf 16980123837) (lf 16980123837)) (node (lf 7584211023) (lf 115458653700176) (lf 7584211023) (lf 7584211023)) (lf 3162467)) (node (node (lf 100617059360903) (lf 9150449844055423057960) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 6789140484234552836104) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130743) (lf 9002893904764476096550) (lf 16712130743) (lf 16712130743)) (lf 1080971125838446656))) (node (node (node (lf 13355835527) (lf 9298023783451228373008) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446953) (lf 1117005965339246644) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804116164807) (lf 846753699786522636) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105597) (lf 7453367412465659838520) (lf 2105597) (lf 2105597))) (node (node (lf 79724123619464) (lf 927847081589604376) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953542185) (lf 9150548944137946316878) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990819) (lf 103364025614384) (lf 1990819) (lf 1990819)) (lf 3506487)) (node (node (lf 1319055) (lf 954868679756480540) (lf 1319055) (lf 1319055)) (node (lf 96718788228421268019740704) (lf 107759119622212) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129454063665) (lf 765702101975515172) (lf 62129454063665) (lf 62129454063665)) (lf 3277173)) (node (node (lf 57727112241161) (lf 9298275998224501112872) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 765686710423339016) (lf 1695823) (lf 1695823)) (node (lf 1153058410315284664) (lf 909820588586516522) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 963849490866044944))) (node (node (node (lf 756683911430455428) (lf 9150666003643397701648) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 133603213598867) (lf 9150449851752004452406) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439179) (lf 7453313345080875483148) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293449) (lf 1098981670956695612) (lf 3293449) (lf 3293449))) (node (node (lf 10000416900) (lf 1080981565829988376) (lf 10000416900) (lf 10000416900)) (node (lf 136352328261814) (lf 9150666042126304673878) (lf 136352328261814) (lf 136352328261814)) (node (lf 134155788124324) (lf 1098976175546335282) (lf 134155788124324) (lf 134155788124324)) (lf 3260741)) (node (node (lf 303139) (lf 1080983764853276700) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 134148203995216) (lf 1613893) (lf 1613893)) (node (lf 16577880243) (lf 9002839860469435924516) (lf 16577880243) (lf 16577880243)) (lf 95668450910254)) (node (node (lf 828755251310133384) (lf 7822257252446690033710) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 50033618231379) (lf 8117396129536604045320) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298289549712696230074) (lf 1098979471933243440) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1134986279256293392))))) (node (node (node (node (node (lf 548869) (lf 7084306408210998558736) (lf 548869) (lf 548869)) (node (lf 101166412497032) (lf 7600923345159537033262) (lf 101166412497032) (lf 101166412497032)) (node (lf 102158438020456222074355730) (lf 846751502105542664) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 114852675792889672658288700) (lf 945859281344233520) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10403029131) (lf 3489890328) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286643) (lf 8855401025763917086774) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003407855771) (lf 846753701128798220) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490065) (lf 945863679390908484) (lf 3490065) (lf 3490065))) (node (node (lf 14228299908) (lf 1135043453861691416) (lf 14228299908) (lf 14228299908)) (node (lf 33539064487979) (lf 630578720997998600) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911047) (lf 945857086750343224) (lf 16040911047) (lf 16040911047)) (lf 3260743)) (node (node (lf 1368227) (lf 6715398561528040243240) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 1098999263142862940) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007157) (lf 882795693897973796) (lf 2007157) (lf 2007157)) (lf 1080953530431176720))) (node (node (node (lf 1089541) (lf 9297942718657935556624) (lf 1089541) (lf 1089541)) (node (lf 12684927117) (lf 8855419035764380090414) (lf 12684927117) (lf 12684927117)) (node (lf 6241820755) (lf 81373256089612) (lf 6241820755) (lf 6241820755)) (node (lf 1056863) (lf 134148203872304) (lf 1056863) (lf 1056863))) (node (node (lf 9731956875) (lf 1116985074618007576) (lf 9731956875) (lf 9731956875)) (node (lf 93694038668630720082395158) (lf 7896134310629814681664) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980353237) (lf 1098955282677825548) (lf 16980353237) (lf 16980353237)) (node (lf 3178789) (lf 134148204068944) (lf 3178789) (lf 3178789))) (node (node (lf 3959660571) (lf 927837185984806940) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 107762072412228) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181262891) (lf 107762072485956) (lf 7181262891) (lf 7181262891)) (lf 3178841)) (node (node (lf 30239724199943) (lf 8855256902879259574312) (lf 30239724199943) (lf 30239724199943)) (node (lf 1605768) (lf 846758102933405704) (lf 1605768) (lf 1605768)) (node (lf 9298276040563618513108) (lf 9002812839971183280166) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 927837191689322542))) (node (node (node (lf 13221798021) (lf 7084387473004291375120) (lf 13221798021) (lf 13221798021)) (node (lf 855780147877691534) (lf 927847081589604404) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206597) (lf 738667310071709708) (lf 134705007206597) (lf 134705007206597)) (node (lf 1958079) (lf 990889780731052082) (lf 1958079) (lf 1958079))) (node (node (lf 44533509529617) (lf 119852807651352) (lf 44533509529617) (lf 44533509529617)) (node (lf 1515577) (lf 9298140903429819285568) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 909818394126663718) (lf 1892581) (lf 1892581)) (lf 3211569)) (node (node (lf 270351) (lf 864791188308672540) (lf 270351) (lf 270351)) (node (lf 516143) (lf 120952655151152) (lf 516143) (lf 516143)) (node (lf 16175194319) (lf 1098993767732379730) (lf 16175194319) (lf 16175194319)) (lf 3228009)) (node (node (lf 8486322024707295297670) (lf 9298086847040151207976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5033730061) (lf 738665112659066888) (lf 5033730061) (lf 5033730061)) (node (lf 16577650871) (lf 91266445082662) (lf 16577650871) (lf 16577650871)) (lf 1080980469741125716))) (node (node (node (lf 9740061023700435124228) (lf 9298086833846011674640) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11216124835161333628944) (lf 1135023662652096564) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1108003719927611542) (lf 945832893065068556) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105585) (lf 909828285167910968) (lf 2105585) (lf 2105585))) (node (node (lf 5570453523) (lf 1116998268757737496) (lf 5570453523) (lf 5570453523)) (node (lf 66524279119897) (lf 9150666037728258162766) (lf 66524279119897) (lf 66524279119897)) (node (lf 7047258181) (lf 115458653700144) (lf 7047258181) (lf 7047258181)) (lf 3506491)) (node (node (lf 1564815) (lf 1135012667535654940) (lf 1564815) (lf 1564815)) (node (lf 9445602264933595545760) (lf 990900776048754758) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17181843694) (lf 90165322580004) (lf 17181843694) (lf 17181843694)) (lf 3539321)) (node (node (lf 57728185999397) (lf 1080959575597154350) (lf 57728185999397) (lf 57728185999397)) (node (lf 113813078204559) (lf 909801896485978120) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389615675) (lf 882803388063301680) (lf 8389615675) (lf 8389615675)) (lf 783705503086903312)))) (node (node (node (node (lf 286739) (lf 8855193839290336739344) (lf 286739) (lf 286739)) (node (lf 10994736881380117200906) (lf 8855301942174068244526) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361361107) (lf 9002857859474782650376) (lf 133605361361107) (lf 133605361361107)) (node (lf 141304224719069) (lf 107757508788272) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11476885643) (lf 116553869918232) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299827) (lf 7600923351756606799930) (lf 64325524299827) (lf 64325524299827)) (node (lf 1126020317460381850) (lf 882782499758440460) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490073) (lf 1098986069003403332) (lf 3490073) (lf 3490073))) (node (node (lf 5838921751) (lf 864783491727163420) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 990866691188293640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15503777959) (lf 882808890990297148) (lf 15503777959) (lf 15503777959)) (lf 3457359)) (node (node (lf 10773132748219717271556) (lf 7895990182247599030312) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12027736550504384708614) (lf 630578717843881992) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727329169461) (lf 990882084149657636) (lf 68727329169461) (lf 68727329169461)) (lf 136352529055768))) (node (node (node (lf 2483134469) (lf 927820693310439440) (lf 2483134469) (lf 2483134469)) (node (lf 12617859212) (lf 837769590141796404) (lf 12617859212) (lf 12617859212)) (node (lf 64327672045651) (lf 882786900220870668) (lf 64327672045651) (lf 64327672045651)) (node (lf 974959) (lf 828760193340211250) (lf 974959) (lf 974959))) (node (node (lf 11745222795) (lf 837765192095219736) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 9298086860234290741312) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 846766899831734308) (lf 778319) (lf 778319)) (lf 3309861)) (node (node (lf 14698111123) (lf 1080959575597105180) (lf 14698111123) (lf 14698111123)) (node (lf 35738221977629) (lf 120956211945564) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846250155) (lf 990900779605524550) (lf 16846250155) (lf 16846250155)) (lf 3359067)) (node (node (lf 88859811120682653817520134) (lf 8043618178033072422952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107521035) (lf 81372987916296) (lf 6107521035) (lf 6107521035)) (node (lf 1135041812513980628) (lf 846767994779959334) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1080959579020197934))) (node (node (node (lf 4764852231) (lf 9297996761853464100880) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622121) (lf 1080969471201902644) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269653364932) (lf 7231871351402665394188) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8658067569) (lf 9003001997752602951730) (lf 8658067569) (lf 8658067569))) (node (node (lf 82209907429036952849072140) (lf 864791188308672536) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 66524279136309) (lf 7896161339924160348238) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876131) (lf 828755799857102890) (lf 1876131) (lf 1876131)) (lf 3309875)) (node (node (lf 778267) (lf 927843783054671900) (lf 778267) (lf 778267)) (node (lf 1564847) (lf 1098983324385181746) (lf 1564847) (lf 1564847)) (node (lf 16040911055) (lf 747687701318516772) (lf 16040911055) (lf 16040911055)) (lf 3244397)) (node (node (lf 22542605918217) (lf 9298113868637915480104) (lf 22542605918217) (lf 22542605918217)) (node (lf 663621) (lf 7231871349203642138632) (lf 663621) (lf 663621)) (node (lf 8121131065) (lf 801734197529428010) (lf 8121131065) (lf 8121131065)) (lf 783705503086870544))) (node (node (node (lf 92918464454791) (lf 9298113855443775946768) (lf 92918464454791) (lf 92918464454791)) (node (lf 63225610018867) (lf 1117012562409111604) (lf 63225610018867) (lf 63225610018867)) (node (lf 8120868889) (lf 7231925394598193938444) (lf 8120868889) (lf 8120868889)) (node (lf 3219847) (lf 945857082321141816) (lf 3219847) (lf 3219847))) (node (node (lf 14161191059) (lf 1080977167783411736) (lf 14161191059) (lf 14161191059)) (node (lf 66524279021593) (lf 9298122900026426048596) (lf 66524279021593) (lf 66524279021593)) (node (lf 827429) (lf 828760197903614002) (lf 827429) (lf 827429)) (lf 3440961)) (node (node (lf 4362346525) (lf 1080977167783411740) (lf 4362346525) (lf 4362346525)) (node (lf 581699) (lf 990902975072010314) (lf 581699) (lf 581699)) (node (lf 7852679219) (lf 1098968476816900132) (lf 7852679219) (lf 7852679219)) (lf 3391869)) (node (node (lf 57727649128457) (lf 7084369475098456277038) (lf 57727649128457) (lf 57727649128457)) (node (lf 130855776862350) (lf 1098953083654111240) (lf 130855776862350) (lf 130855776862350)) (node (lf 16980599003) (lf 846777889042399280) (lf 16980599003) (lf 16980599003)) (lf 864770297587531792)))) (node (node (node (node (lf 1204357) (lf 6715398548333900709904) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 8043708253324154880046) (lf 12550758539) (lf 12550758539)) (node (lf 120410953375891) (lf 990866690986868744) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153060609606975708) (lf 108857020432432) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1946296333) (lf 783718697226534936) (lf 1946296333) (lf 1946296333)) (node (lf 64325255864357) (lf 8855301948771138011194) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241869853) (lf 8117477196528920117260) (lf 6241869853) (lf 6241869853)) (node (lf 3473693) (lf 111057654382666) (lf 3473693) (lf 3473693))) (node (node (lf 14429642887) (lf 981877083783626780) (lf 14429642887) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 801717705861644300) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 108807751488355205487820840) (lf 945859285773598780) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211601)) (node (node (lf 10773348927598900822020) (lf 819747494782468136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503909063) (lf 7231754255613330292744) (lf 15503909063) (lf 15503909063)) (node (lf 112434676543674628493180980) (lf 1098968476817358884) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 783718705078321192))) (node (node (node (lf 10000343173) (lf 1116971880478572560) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349415) (lf 1116992771199516724) (lf 26941189349415) (lf 26941189349415)) (node (lf 7852433477) (lf 945837295004172300) (lf 7852433477) (lf 7852433477)) (node (lf 2105595) (lf 882803388868755506) (lf 2105595) (lf 2105595))) (node (node (lf 13892968591) (lf 1116988373152940056) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 9150539929242110165056) (lf 135802102669479) (lf 135802102669479)) (node (lf 17181671584) (lf 90169886244900) (lf 17181671584) (lf 17181671584)) (lf 3227943)) (node (node (lf 981886983751221386) (lf 102258474123292) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953559227) (lf 891802892548751396) (lf 12953559227) (lf 12953559227)) (node (lf 1024113) (lf 990902978628780106) (lf 1024113) (lf 1024113)) (lf 3539291)) (node (node (lf 100616656707719) (lf 7822284270745919422504) (lf 100616656707719) (lf 100616656707719)) (node (lf 981897982089117834) (lf 1098959682066612232) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130803) (lf 7748515307749944885286) (lf 16712130803) (lf 16712130803)) (lf 105564055535668))) (node (node (node (lf 11208302727) (lf 8043645186436697161744) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446959) (lf 963883575726948404) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098999269653250196) (lf 765688907835981836) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8657969217) (lf 8117414170323392626744) (lf 8657969217) (lf 8657969217))) (node (node (lf 88520417976457) (lf 864793387331960856) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772715033) (lf 9298113889528636407886) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990891) (lf 93468421128234) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 86441664369572614215221262) (lf 1116994970222805020) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241712) (lf 107758515519556) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7584161873) (lf 747687703466000420) (lf 7584161873) (lf 7584161873)) (lf 3539313)) (node (node (lf 57727649128487) (lf 9298140890235679752232) (lf 57727649128487) (lf 57727649128487)) (node (lf 761925) (lf 9002758780282980319240) (lf 761925) (lf 761925)) (node (lf 141303956283577) (lf 7453367404769078444074) (lf 141303956283577) (lf 141303956283577)) (lf 864770297587499024))) (node (node (node (lf 9731907717) (lf 9298122862643030704144) (lf 9731907717) (lf 9731907717)) (node (lf 102816619585683) (lf 1135043453861691444) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 6936804511016068513804) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178761) (lf 882808888037507132) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 1080980466318344216) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297257) (lf 8855419057754612645974) (lf 136901614297257) (lf 136901614297257)) (node (lf 16443547845) (lf 909824991196430386) (lf 16443547845) (lf 16443547845)) (lf 3547567)) (node (node (lf 12953329809) (lf 1117009263874179100) (lf 12953329809) (lf 12953329809)) (node (lf 1630403) (lf 120952655151184) (lf 1630403) (lf 1630403)) (node (lf 16443662547) (lf 7453313358275015016484) (lf 16443662547) (lf 16443662547)) (lf 3383707)) (node (node (lf 92919941079177) (lf 9150404811357684154414) (lf 92919941079177) (lf 92919941079177)) (node (lf 62127843434513) (lf 7231952413996934955016) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846250203) (lf 101160438923312) (lf 16846250203) (lf 16846250203)) (lf 981863889643995152)))) (node (node (node (node (lf 1204363) (lf 7895990169053459496976) (lf 1204363) (lf 1204363)) (node (lf 8633913991695749628042) (lf 9150539919346505515054) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929188018558074372242) (lf 990866691792273416) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153060609204125884) (lf 1098989367538040880) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1171471) (lf 864783491727163416) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136882) (lf 8855419042361449857082) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725718556701) (lf 1098955282677628940) (lf 68725718556701) (lf 68725718556701)) (node (lf 3408159) (lf 115455700910160) (lf 3408159) (lf 3408159))) (node (node (lf 31338296188937) (lf 95661001654300) (lf 31338296188937) (lf 31338296188937)) (node (lf 9224227823600260169882) (lf 76972189941772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196226605860028456) (lf 909834886801080388) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3195219)) (node (node (lf 1368103) (lf 1116985074618105896) (lf 1368103) (lf 1368103)) (node (lf 13356277897) (lf 747678911131074568) (lf 13356277897) (lf 13356277897)) (node (lf 139104933028069) (lf 91264834207782) (lf 139104933028069) (lf 139104933028069)) (lf 819750800632234030))) (node (node (node (lf 11074117765) (lf 8043600150440423374864) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943849737030778894) (lf 954865381221548084) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510330785941) (lf 738667307924226060) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056439) (lf 9002902918560800620594) (lf 2056439) (lf 2056439))) (node (node (lf 26939175837705) (lf 105557411659800) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651925158) (lf 9150548936441364922432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942181) (lf 1098968478964940836) (lf 942181) (lf 942181)) (lf 3195179)) (node (node (lf 85837127663781805736280076) (lf 117653515960348) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138551351550138) (lf 91265841102886) (lf 138551351550138) (lf 138551351550138)) (node (lf 7584210991) (lf 9932963920) (lf 7584210991) (lf 7584210991)) (lf 3195235)) (node (node (lf 6715398561535624495238) (lf 9298023796645367906344) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436432453) (lf 7231862342004387381256) (lf 5436432453) (lf 5436432453)) (node (lf 16577880279) (lf 891803991053746214) (lf 16577880279) (lf 16577880279)) (lf 981897979403911246))) (node (node (node (lf 11208417415) (lf 7822347307946563190800) (lf 11208417415) (lf 11208417415)) (node (lf 62125695639569) (lf 1135020364117164084) (lf 62125695639569) (lf 62125695639569)) (node (lf 135254360342726) (lf 882782497342357516) (lf 135254360342726) (lf 135254360342726)) (node (lf 17249050817) (lf 882806687403638840) (lf 17249050817) (lf 17249050817))) (node (node (lf 87970662170764) (lf 954868679756480536) (lf 87970662170764) (lf 87970662170764)) (node (lf 35737953542169) (lf 9298122896727891165262) (lf 35737953542169) (lf 35737953542169)) (node (lf 8929278100447367282850) (lf 107762072191024) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326265)) (node (node (lf 1564833) (lf 963875879145439260) (lf 1564833) (lf 1564833)) (node (lf 106115557171361) (lf 1098986069003329604) (lf 106115557171361) (lf 106115557171361)) (node (lf 111225898279995991730552880) (lf 828752495148138532) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3342709)) (node (node (lf 31339370061861) (lf 819750793317351470) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535523139655) (lf 801715503818473480) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905708437688) (lf 93465468338218) (lf 136905708437688) (lf 136905708437688)) (lf 1080943082922508304))) (node (node (node (lf 1138699) (lf 9298239956233342550032) (lf 1138699) (lf 1138699)) (node (lf 837769598262853778) (lf 9298023804341949300790) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733439131) (lf 828739302619283468) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326217) (lf 990895279094595644) (lf 3326217) (lf 3326217))) (node (node (lf 116558232961156) (lf 1080983764853276696) (lf 116558232961156) (lf 116558232961156)) (node (lf 136351858475176) (lf 9298239994716249522262) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892455) (lf 846777894948012088) (lf 1892455) (lf 1892455)) (lf 3293509)) (node (node (lf 319523) (lf 1117024657037197340) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 990907373118521426) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846315731) (lf 846766895268331556) (lf 16846315731) (lf 16846315731)) (lf 878297594512916496)) (node (node (lf 101166412513444) (lf 8043618181331607306286) (lf 101166412513444) (lf 101166412513444)) (node (lf 63228026200147) (lf 828737105206640648) (lf 63228026200147) (lf 63228026200147)) (node (lf 2072701) (lf 882808885621522480) (lf 2072701) (lf 2072701)) (lf 6420223621556246741008))))))
set_option maxRecDepth 524288 in
private def p25876 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8635281568d3b1a840ab46738d3a055a008c67300213ec602284491f5d0c261a18308861b0d0c186430f86860c3a1f1c4af07c510161b984049f2b0d2c7ca436b82f60daa7bfc6411efd3df60c38f7c9d5f0dd47574f8786ea3e1a7c5c1891f153dd61a58f749f070dec7c14f278a1e3c9a79fc1771e7d3c961bc8f249e57160c7954f0b86f23c2a772c4ef1dc93c061a18f009e370de478d4ef986de3be2770c0411dc109261a782489f5f0dd41c343bd86f20ef21dbc379076d0ed61bc83b49d7b062c75e42bf869a0afa161c34d05850b161a682c488370dec20d431f86960c7a18cc34b06310c5e1a58316838b061c0e241c1830e07020e3c187038d09fe0c5827e8507062c141442386f6108a20ec37b083906fe0c381be857b0d3415e42c1869a0b022d8c0af0b610a060c58280850b062c142421f8312087a1cec37707390ee61bc83b887770de41dd442186f610821b2c34906c90d9e1a4836686c70d241b14f9f86ee3e7a7d6c4f91e613d460c28f509dff062c77f4ee3869a3b8a36fc0450dbd3eae070805b03853ea601a807c8d1b1d94346424b837e0714284824a9f4f3afc1d14fa581de04127d1c247016602ac03e46bb8eca1aea36dc7650db506760df81c10026131c0ce4fa180ae01841d14f9f80c2143c1ce4f9d816602bc012437f86da0dfa7cdc4a709691e0609887809f3305bc1928f97824e04f234dc6f70d3511e609585e907fa11e27cac5f106313e4e2a2854309bd1d8e3b2876285b30b647c9889f05aa226a7c9c2ed05b6268a16cc2ef05b20bac4674f8580ae00dc03e4a7d94fa3e127c8c65b0c313e3e2e1839708c93e362e184649f170de429884de86370d2c18d4f8980ae01f253eca7d05d20b4c4d44a7d937a0b5c53e4f87808e0e1a7c2c8d5114e0b444734f8381de10827c0c01d00f93dfe31d861a9efb015c0e24f7b8a1a14243244f7984220c62138c18304e13dde12c8a10883f0dec077841e9eeb17c418d4f7386f6107a7b8c74b0cfb1ce433e4f6f814208f218ec34b06393db61a585f106393dae326858b0c0d09361a7824c9ed3139c28d4f6784923d962a8854d09bd3d8e0c08081041d3d8633384b886d719ac1b54f5f89ce0dfa7aecc2b07b2340251bcebb1eba3d7c51882ed146d3d7e16982db14a13d7675d88cb11760b5445f4f5b808603f27acc63f0c6e17827abcd9d03ba38427aac34b0aea15e418f4f53869615d42bc83188dff1ce437f4f5189f6011c0ce4f4f89f216a27a6c4d109a617f27a5c4c9099617f275fc50f1d7d3d2605683ec9e8f0d24335817b06cd3d1632f861a9e8719ac0bd83689e8314fc1a38259014208ea79fc0ab01bd3cf632f83689e7719441ac4f3982ee0da279bc6bd0d4d3cd679186590c913cce0bc8f1e9e5b19ac79646cd81060832071c7690d990376071815d01b93cc60c2804303393cbe129825d10353cb60bd84b881b702b406d4d8989de13ac6c44f2b81f2108a155c345055519e633c86fa9e5300b40148c8a80bb0ddc02e80b707393c9e1578ebe9e4b022c1db46c18eee1b02349c7710d253c8e2f685eb09bd3c860bb8f1f8156038278ec5290aa9070e0c381c29e37022c1dc4ebf830e3afa78cc3c51c313c5e1a4866505ea0daa786cf151e1a3a0a78ac3c507b23252789c34906d53c460a680ce9e1f04a423d4f0d87960f146454ed1816e3b42785c08b07753c261bb824d07da01841ce440f8be6103c2454f0787ae0f6c6454f0587b2314264dcc9b07b23a22781c17701c13c062f4812b06193bfe2c180f905053bf6055817701b13bee27481949df31414028838e9def073c77ac1931de7019c35486798ed619e2778c5490ac93bbe07685e29ddb05e433584b89dd711d42ff84a88bc700f407e45df8bc618e42ef4ee983d2064a773c1e303253b960be802f032d1d3e3b0874e9dc7171c08c82c09dc3136c26583869dbf171c08c84628d3f055c39887710d3d3b762a385649db705740ad824d0c860b0a083c5ef09150406083801702013b660ad84630c92102c29784de9daf0de476b45699da603f22b1c5630c7615a276bc53101220ee276ac4c10a313b4e07580e902d11c8628d86b38e421aca768c55307d91ec61a7824a8c3f154c1f8461d8c3a18dc30f470983161ec2381c7390e1119b633687029d9b06140ce4005800a000428181ac8e431da43a146df86ea3b3235ec7690d7919d633a86de8a4714942918dd68ce319c43904007800e00043a2c501071919be33787449d9f146c26185908e0b19bc38246b58ed61ad2766c4f7089a0e1a123c34f048d3b2e35a876b0d7d3b167628c4a9d931da43594ec78a06146a762c4fb191d1a163a986849d87044c08b80249d830454088802486d30d241b44ebf80c207121adc34106b53af6076828280df01bc03a80248b6318f431d8213049516ae2d884cb0b553aee75d8ebd05ce0b3c4674ebd9d7629f416688e69d770b8416482df11a91ef61eb8c168f6303b42bc82828f4b0f2c1ec8e5c8f130abc17e419382fa064a13cc18709a609e40e347818c7a18dc10b831c8eff1dfc3de878104b21e923bfc77f0f6209543c44eb984ae098440c4eb78ab6155c704477f84ae09843bf4eb580b6017c0b44eb384ae09844124eb183ea08ca757c041070d3ab601e81049d573aac014802b18453aae5ce802f1715) (q (ReplayFast.packedGroup 6 0x29dc29f8f3d14a2097412b899f13d229be03d8f328a7f29dc1d4876f1e7a407c0bc865d096e129429f80ad01c201ec7b3453f8a7e29ba78ccf191c1d407e1d480dd14ee1dbc79e8f6700f60ea276cc4c909ae16b253bca771db20ea2806c2172019407676082fea0370e441d04bd398322f0c0e88bd2a0330d6c80bc13f201f1a643794ff58146033a778cf5309f216b2521cff506fd14fe52e8f250a7d0ea680b8a51106e0ea4130825514e627a44a1c6671de115960ae84b88753250c80b8a510ede3814199832514ee290c1d489e904223db40b1813502621ec4537854d0aa60ef452e853f875638621d4c8371286405c528876f1c0a0ccc53b900f012a197429f8a730aca151c1d48a5ca02f1dbc7a14ff99ff208441b4815902ba3fda80ac6411fb9404e0ae8368a02305741b1500f9286025c632500d84ee00927ebc127065a3f5a79ec1771e79402e398870ca01319742f8861aa00f0eac6fa50058b7e1922801c3ab200315041f04fff8afa192211dc54104753ff628d8ffb8cde1aa27f4c63b04991d562fc831c8d0717bc252861a875320dc051876f1e8629444a1809702da033c34086830d0a1c2c34986f10752290c192875506b618941e483e0875305b43b78f4314a2028c04b80cf0d0a1bc42af8a770d021c2c1d4853b0a8227a41088fdd02c63db23aac127064a04fa2afc3330ca20d6a29fc76f1e862944130865702da14fc7f48ffb064a0ccc34086850d0e290c53b86c10de21d542f8865d1e821d141ae855f0c36186410481db094e3d4c115899f033616b27fdc0a104aa033a7fcc2110c6e18ec18e81631fb93fde7ee864106393f5e2f3830e8e831d0437643a98be20f841d483ab14de12947eb414d829a3f927fac6b10e011dbe2b1876e88f717a41d5847a9f7f0854299476f9f7e1dbc7f9c65d1ef101d603a809b01b93fc676082c29fdf02941f14fbf94e6250c3b7833b1486049c19e8a5102de0c8441b826114ca1bcc34c865d096212447df4fed8bf6123a7f5c09b013200927e5cec105793efe04b813e8ee314f47df476f9f96199c4a18a770ee20c847968a510ca205bc7d98837012e1dbc7f4c25501423f927f3c03d01393f961ad8fc5019d3f8e7c9856684fb17d413e4fe18152038213ec12d04fa0c7a7efc0ab1fbb08443d84fd7826a12323bac69b0ee91dc63b88fd71fb7158c5394fd980f603727ebc3f907e620dc52e8fd580f63f460bc80ad01c13ed6095847a9e230e4c26f4ecf80ae070a465cf11027d1dc63b886671d9e3cb44cf88cb14a13ece3338f789ecf29447e8899e9d9f267c7968a51067e3d9c1908fd49197250c0b783211ef220dc7da809711963ecc7dc80650de61a1c34c8ece9fab294453b8651128605bc1ad86f30d321a1c250899f11963f5441b809700ca3b3e76780c89fab29dc76cc1791db13f4e29e83e08ee31dc4539865d1f913f46465830305d237da7e7c39107d53f1e1c883ef1f7b190c2324a6582de3f323b8ca73133e3f1c7e5894306423de441b816d012e0fe43b886830d0a1a4c3788fcd14a20ce40bd8a4314ca3ef27e6c65706b51dc63b880d29f9729cc7e4c53714ed3f1e4cf825f1ef220da7e2c6870de53f0e05587b09f8300e47664fbf81460f827dec127027d3eee1e78c5e9f7312442584a659f3612745324fb584b63ed27dbc17909693ed619e8a509f670ba412d83549ef305e425c468f8d1e1bca7b7c53d0abd3d9e12e825b049e29cc41b89e9015608447afc5490f613cee2a987b09e5f1c2c1f14f0f97ca10dc5f74f0981a21d5c2af4f078d0a1a5a77dc6710df93bde0ee8d6c9dcf0f5462d4edb9be20f6462d46a380a601540b4401180221a8a76ccf610a6e29ca3abc6890ead3b3e0a6813e9937006c03e436b86920daa53ec39108c91dee2f287388ef302bc123477781f2160c142477180ca232a3b7cef113d11dae009801d02091da60c48ed88ecb0d3c784476189ca3b3a125c18704951d761a78f668ea700ac77b47519e0e326a23cc4ab08f10e1e0168f5e86f30de41c34745868e3dba39dc34f1ef10b6616c8a7c8d9b097c797434186823cea293c5270d991ce62558f0e8e23057c76d46f786de1d120bec17d1df5100e2748ee6831f05f40c7435d86820d7211dc3470475082e0c0820a841f0604107420d830208321c5c36f07150e3e1b7838e855b0d1415641af82fe06ba0d5c17f035506b60bf81ac835305fc0d4423d868e08f2154c34505510a9e1a282a686170d0c185423f868e08fa0cac17d032906460be8190832f05f40cb4275830609d2139c18304e50d661a0835886af0d041ab435586820d521b9c37308050e361b7838c88030dcc200440786e6101a23dc4ab08f50f8625783e08d431bdc35046f58dee1bd2344c6f70d11055e39d81568d331cec34c46e98e761c42343c73b0d0d1a3e39d868e8d971ba436546b18dd21ac233fc6e90cfd004639c80108e5b1ce439647238e721c8a387c7530e1d1b4e3b286d28e831dc43b747318ee21cc2371c7710dc519ce3bb86728e5f1ddc397470b8eee1c2a370c7770dc11b5e3bb86d68e7f1d443ae472b8ea21caa38cc7610e311b263b086c88e531dac39447178ed61c5a363c76b0d8d1a963b486a48e3b1da438e46358ef218d239ec77b0c69131639f84c48d4b1cf426246a38e8213120abc6a302ad) (ReplayFast.packedGroup 6 0x137426d8ec3004a0e6423251719da60412812c5c7204945be2d982aaa2db084488a516b811202143d85169a0a2415e0f581f120ad459e28181ac9a6335041488cf899eb33d41488d30a2cb33ec1488d4ca2c73ffc1425161815a05a28afc16f02ea05cc3e5515d84d60a7a8adc33d1e7945662a584dea2af19041f643e381460fdc29e83e2a2ab19642ec5059a0b210728a9c56f04e1454622d908aa29f15e4879514d8af216a28a5c4f903ea3b328a4c21120bd451e27b8eaea28b07dc83e51439ea20e8a8a0c1f51ea144fe0f4819482fb00cc0be50bf83d242fa7bec1f91ef944f67648676a277060411b8526a2730abc14050df89d2078c86f51378e86145289ac5cb0b21441e3ac9106a26719b477c46a58302138c352513183923d4229ac5350a2944be3008590a25b163457a46b7846e1ada895c01f01f91d4e0258752a2531b4c372512781da03f2201c02f08053ff67fe81929f0f13ec7c3512587be0e32891c503009607740d64ee989d23ba2890c4e903251a8635083e0a23f15e488ec0ed0509446e0fd8fc0a1ff15e487f438d80a214141c650b995aa11b45675059899642e21dec0910a620ef2814c579050908ee052823a8bd317a482c90288e831d043035119846e06b288bc1fb1f5940660768f5a9e570dec79547678a321d9c033414d89420fe404b816d0c9e0ccc130814d203144562fd81350639444e27391118ba2076c28d510f83de4302391c6e306191b3e39186cea21b1984833d0670bb1442e2e58470a213134c0e251078b2214dc28a51058a620eea881c4e321c644067fd8192a1ff0c4414250fd9dbe0a0a87dc2af038943e62f88618a1ef140c81d50f58a02146a879c2af0505411e2e39046972f00bc0158b96a1e3085c09883168d6f06b413286c90d6d415627a8033032506960e58192834711f47c1417f80664152008c17f0346069400850ef82de4062853c4f50066429a139c0e70ae21012006c00d04e51d9e12c81ac8deb1bd43b34951865e2542876cec9035943ae00b90e9803e0272873c01f04fd290e11b826282fb290c0be50e589ae0a02871c5010aae1462870c0671ee2146286fc55d0a3143762808518a1b7096413088b0a1b315dc7b950d78172027286ac0331486064a33cc02d06fe19e403350d180524342869c26104b2282283fc47d0835265e83f8996a1a302fc03350cf89ae16a2866c57701de11147b950cb86960d341a790c9850209fc269801d038d431e044821ea18b13440e340698a0201340158068a18714c4048821ea183156428c406983261a9c35786a90cda19f4337838f00d211b428d50bf80560a440be4a7794ee146a85ecffb0a311a9629286a4a17707d479850b9802e3eba85bc6710e0d42d6274851b0e9a1ac40c850b38fa60b543eb50b18d52064a857c34d069e42b62878061038d42ae31e815f097142a600d809ca14f290c0cb50a58a020e2a851c47d1e15427e27b909ea1431ab439f8592a13f111c757509d8e9e14e284dcac905b629ea84cca4f04aa279a84bc579050129161928a44a12b112c0805093803e040a7b1c5251ec5424627185590a3d423e1f6839c926f24e449b8327128942362e583a8a11715c40738372a11311147d25087832e165439f86aca10b00ec7d750838ade1652840c5771f0541fe83f82d105ae22fa83fc89905a6266a83ec03920f713e47665079869a0d3c2dac057037d043e193810f0b6a09ac16482ab068241de36b86ea9fcb195c0ba82611fc941d60198cd2a0e706240c3824888cf106423350718cc215827ffc5811ffd3cee0128f9d1e7541be04b816d027d3ede3338fb68b3b16742d28f64a0db1ec41268215036a137a835c63908c940060529000a0d318e4833c6430ac1419609a85fb0915418e05380a900493f167e2835ca0c3049c2f3830ca0bf0cec7b644b782f612da82ec5c505890ab62da810f0559416e0bb905385f2414a82cc6e30c69415e0f28d6ca0ab13d41bf50538cca3c4a828d05120a635ec0f08dfaa0a707bc0f48d5ea0a32f845ff81e31779413e7618464a09b16cc16d85d2a0970b6c08590498b660ab2187c127065a179c1874f6f8a263dba823c11908cd411607b80f302d1410e0b983310ca20b7c1ac50418aa602dc1f7503f873e080281ec6e30dd90c3e370830e9f6b17a47da4f418af216b2465c1751e82195c36086eb06b9124e094849302791b760b686870d32232a0dec2110639055e08785b502ae1b7415540b3816606f412640bd8812118a05dc127068605b405e8139017602fc34ec69d0d1a048a05ec6950d221a3433980bd024540b6816812f04fd40ee02581aea043154c81050399e6e064a816ceff205a0a0281bcf2d0a6e2b2281ac16b027940ce373813ca0630a445f7502f866e3d0a816c581091540ae08882bca05309ac780502784d60c32812c11908c9408e7ce824ca04302dc126501f803a03f2350c6a10e253fe60978168896f19ac25b4fdb8c6e18ec246816307d93f261798f130c7218ec53946e78d321b9a7b3c7750c0d3cee10987b094ef19bc2624a5d83620924123864314b929ce0d8824d14bb05941614a5188123b7a4f4c3371ff1267e05b8f3a906f19bc37d476f82c603821d4c76f1fe60ea23b7cfc91fb50ea641b83a907f20fd45398a5d0cce3b7229fc0ed02050ea67ed83a90ede))) (q (q (ReplayFast.packedGroup 6 0x1f3a950c859106a48bc3fc529f91ca1f7c12a88b4a53b3acc42d52098c8648248ac529b8eee447c22852998032008404e529782b60b0a854c01321514a561359032a5270ca454c430b8bce0c2a948c647251f03c48e7528d99060f64730528b82f202b406f430f861e1baa944c65706b147d681491f4a4e30b040fc82c4811f023c93852878caa0d62942c5ad0c2d4a0e31d8f78a503141c1ce527f8ab239ea23cca4b1476293423c8a48a4eb15e41415273a4ea495c939527d815a0faa92cd259149e2a5c1948962a4f71904112831b24e13bd60158ef4a3b7234c16a88e4a137476c84d527981f2118a93bc335159949d64a08a4f066629d2939cacb066a258a938c52b043d03660ad80d88aab131c2aa526f99fe495c90d926d9596258c1968a969a6734cc1e28d20a09f3f24827495986460cbc1988958a453056c914526b833613f2934c189030a08b2933c32f245e49968078142a4c708bc18d821e8aab13242aa526194ea0ccc4a0525f82de0cbc917900f0271260e1978331130549763878696a02f05bc1979017245d255e197832312ad496e48f833313d5496692c8941064a290292cc32f0646255292bd25304ae495619783311265494e19783311301494632386410c764922927c31f067d493629483b89e9f15e47a7524b810e02140b452499ef6071a923c39d07491dbe0ac876ea48b0dec1ba844ea48703bc07e524185ce266a91fc40908da288a91ec46f1439489e0ad922693e727e47b589f2a47702b403d80e09ed7179424c81291ed548e616d89dea46f11bc435523588de2ad2919ca6f114d20f6237883ca4631ba4379522f82de0cbc1ac430b82164574135830b0da148b626984d70aa93dae09e87758eea3daa915c15b08c548a60b280e0a44f059406f5225865202ea911c40b08c5181e24f8606a443049c194813ca43f0e4422f521d830e062c15f51d182323e3c8e850338abe0cb409390329de700ac7798ee8a4130e4490451598a9e456290dc5591a1548660bd9052a32316748c85217812e30f290ad01706b13f261bd837708bd3ef60ad8fbc8e230bcc7e481b10e21484e16683a8a42306240c3918aa41f32c41e28cb4a41b15dc2d6520b8c2a16aa904c40b08bd481e2058edea2f345e40f59050a40b004c0e352038b1a162c4e7476d8eda3daa900c2df0751476623291d908bd11ee23d900b200547fe2f281290c0f181c3ba813ca3fb163c1d451fb8db60aaa8fcc1e303962f528fbd1f71b22072c6e34fab9d9e3eaa8fbc1e303ae355a8fac77708a947ce0f781d503c235628f8c46f10a516962d291908bd312ac2f4430b8dae1b841538237061547be08c82c4a3db078465e51eb9d4e078c6c945e9868a17a28f4c1b103fd479e17a85daa3cb276423789caa3c734c465b51a19082212c08591a0a3c332742e68c9ea3bf2f1c1488bf2a3bb056424551db85da0b4c54551d9822610828ebcd8703c2304a8e9d1d303de078c5e151d5821645ba8e9cd9103c230628b2d165197933d667a8cb2a3a340941c88554a39f03d40b451cd9dae472e3d28c79078a31f28e4c135025a10828e3c02b1dd2013477951c582320b0a876d0ed0d4d427684e86aaa1631b1c85851c182de0d0619983408ee71cc437641458c9e05060a081450285193e2c5864f0d2a1a643b187731ed618a48e051c3892212da8e0c5590ba546fe7cf805d048d46f60f681d31ab146ee8dd91bd0fa20b3c3e951bd85b60b9c41451bb90860ea416687e0a3732764173899ca36f46dc1d48a3505b623228dbd1b705ce0b3c46951b795160b3448151b591ca0b9c56451b38ab6156473851b185de23928d7d1af17fe075c5e551af83de07546d651ad914a26ec16989a6a357128c25b51a98eee0b128d3c8a513b211b44e851a5826a0c7a8cac06103850ad65dc81d7178d017e02f82b498870f5c6215123815e4652359c50322461acc28c50778caa05cc83b51918c8218ec8c8512d8b1644b281bd03716053cbe0518f2e90df1f8c237886ea3471564753519f8ab6467a8d0c26b22dd467e2ac8d3ea33b18ec32185e09d97364c1458d708e0716ac27e41ad9d9606b235cc6b90e063be215ac2b5038946662ad9198a3370f2c1f051998ab2364283bd04b20ee0d628cbc66d071d46560448246a327140c28c40d982ca03628c8c4a70c2d463e0bb8f12a31b18ec32185d89b97372c0ea8c20a31702ac1235189a312462c17082df1205462e1d482ed119146265648a4f05ce23928c3c9bb13b20bb44524c45988a36041e58c42988b0f641e28c44a30b0f3c1ea8c42a307360c1ec8c46a27b05640b180d88ecf00b40259123227a019a380c66f0b96147a37cc04b0df21c0437d8ec90cfe19bc3b3476580ba1d9279dd0731e7541b67b2906c82af12b40ab43998b7e0e628c0c02f220544be275912e82fb139c0be510f89c6443a8bfc43722e944fe274913ea22700bc0c950f78a06444a871c4e321c5232e13088caa0070294801447b825611ea0cec18503393ba60158ee8a0c3077487b4f9b8a8e0fba5cbc033172d119e2df84668abf0cb4830452782de157a1c3c65d1f350db61b68386830306042935081888a42028becddf046e371a8bdc15902c6037a6dfc5010a0636fa8bcd05103be07b45e3517781021494106517589e20dfa8b9c47d0775136e02180fe8733) (ReplayFast.packedGroup 6 0x28b4135855f244a1b9431891fa861714ec8dd884306161f7c3e987cb0fa21f543f18653068a16cc13585e70c6b157c37286e30db618d40a9916e8617210c18587eb105221140b58f6b107e46ac41e430b908646ec42688351046212c185887e909b14ec4218653096e14dc2d9883910de213c25185e910f5210e94f83a910861fec4268881199f05ac96b41a7a506190475990db13de0b6c0d39099199e11bc50384a721a63cbc55a4ccf834e426417e928321b605c475989ef05b608e41908641140e124466792e725aa19342c584a31e5e4b0c8ff8ac29e5f095491f8097125d333e0b8826104b24adc96192bd09463dac5064b518dae1b8482582371fad069e94190db1d6608e419081c908de069c50384a725b9281e31d84b0834f481c4f782db256a042c95892510b1614dc950885910461bbc83b868d0da61d8c0d3812305423bcc826423982864a0c7a18eb321b627bc16d82fd047242645038b5108de4bac0808ccf15692d460a192831e863acc86d89ef05fa08e484c8a0705b649cc63b80c31ca9281e7a186410c760984961846f21a6281c97192bc9533056c25a4a0785b60cd404b8c7684734a0c7a189ef02163acc16d83450c824ac495a9207140e4a8442c87f910461bbc375832f0db641dc5a891d5234208e43398269024a0c6a503d2831e863acc2378a9925d6281a54cd2831e8614dc9284a07a5b6214a4f7c9ef256527d6194832b12cd1dfe2368a4a8b4b0cc41958a98841700d404e4145866a3daa0a1c5631e5a4a0c95690db028a050c31d864321d611b425c84b11446056c25384a514fa118c916842082874a0c31d92ad21b6025495a92c504164ac490387f910b24a8419786f30d3212c4248814284174a0c956814521b64b2422c846f2435051694190db0c764ab4105909905ce025432190eb028a178c97392e50b164ba496a846d097212c4511815b094629f42318f25087a10ec73683c51cc5082e941925121b618ec956820b012a190c87592b10bc6162c23684b909623ddc0ad8a7d08c648b42aa85a90ab6169421d83cf1a51169695892b524a21fe4939885910d60b840b7922f093e4992105c20b25b24a0c956820b254e436c0b8877f012a14ec321929908de11b451192ed0642089c19d85a513ea409408c8edf07120e443bb82c125524b0c5078a971556049c7f7925d027127d617e89f48b4b05c429d864304c2096486992c313f60e1c2d2812702b6482409c8465140e1a441c48f2ea5db4bb494190db0c764ab484c82e7012a190491f92e315694bb697590d2a54f4a0c956820b258a4ad495890db012a190c237846d1eee486c3fc885910d60e1c92f815b025202f443c521ba5063ddc95690eb0bc64b1495a809524364a9c8128edf0fde214c28383910812129c4288f1d10ae0eac24b8d36a4374a0c962921aa5d7190431d92e3894e186a90dc2fd243549be86992e31569481e0b9816b0fdd082e796820aa3a315648b2420ba506436c956926f21320b9c04a81c90c8643ac2f192e5028a4b9c2c592e925aa11b4511811923a2481c5288a7d099214a42d4820b1cda2b0c1d58aaaa5d3025486d9099028a4b9c939817108de11b451192a925862ad45288f6b15854aa612a92a9125d05161738261257a051496152e7a57a095451552e5a506436c956909905ce025432082fd247e27d495e92c3044e0cd467f52e384aa287295bc26104b24ada937cf2d24dd4b860b59294828b12840a252dda5ba214a937d283255a436c96292cf08da3ddc92892b10b164b849378edf204a3b8c1c885830aaa16a4686526fa5064b1496792b10c8227d4113819904460274043831d24dd4b8694192ad21b64b3c2368f7724a24ac42c582fd204a0e4491685550b5235020a2c33502894b7e73885cb1ce54b7643592db84ae2072956ceb3255a4b6619e8f42a55b3acc1a8929f25b240dc12c92aca5b30ea43fd888102d60dac7a182f3066e210c42692d784d612dc2489032a55f0f1474b5251a55e21724fac20703fe015c92849ef93de09844fa4f079e0e032a96ac101225a16ac68652d39156096446452d184b227da81cc2e721b5333e1308255125e0cbc67f420b82e2025413082550caa24bc197922f24be33fc377814b024e0894113868d199e32b40918525041613bc0159038a59f43ac2f1523f84c2095432a892f24be11bc0928129143a289c251923f09154b3691792cb84ae1f9a964c46d25394b1e07c8420a58b4b14963885b05ce1f5a963c2df05c21f82962c3a9105a0bb43e849ef93de29ea961c9632583096449252bfa01e4a1a95ecacb04b2284a95dc4a120dd4ace41d92b3108142ce95d90b305da0b6c41d52bb90b61f84169884293df09644f752b9a5720cc419987e8a5731ff41978838a56f11bc50452b58caa194c42c49f584aa27d2959c257102d4ac69588814a1334264130825913c14ac641a825710594abe413825710fd4ab629b8a2ca55714dc4f5430b8b160c2a954c25513ce1954163846f08da0bf450e8a2324be29440948a26a54f095c3f38815103a207c528925f02522082952c53714254a765118f779eee207a511ca2304b2095455e4a23941609845114f7790aa095c4394eb3a53a3acc564825514513ace7598f76a53b4a7443e52a391a60964456529f920622dc12c87e0a1b74a7c86d87d704ae)) (q (ReplayFast.packedGroup 6 0x2c941c5808b079e2d7c02284af013a2e2405c8557073e0fec58891f90e350e2e5b483cf16be022c1c58b4a897f0f4c5c3438b808a12bc25584ad097e12ec270838b1f5e1c1c21284430ce210045c14b4b879e2d7c022809d017212bc5c48b4b0aba078c1fd90dd0e331c643a3520387f61c6435551ff8cbe0d920d2c4f5034947f60148066a3f31ac4774423d814a08f2767cfc1098e3b3a8f9c177247547c61a685bd0c9144160489104a3ab3ad40e351c599620a4467951ab82e2025c0a086950d2e1a34342812302a2032a7ebcfff05011b9e0938fd70dce41ba843c4f3210d46a62c491fc8af715fc2bd8648a34302bc3d851958806078c35586c904c542c68588262892709ac249517f8aea15cc324515389f216ba367c56f01ce454c3678372a2df16e42db84de81a305d406841198b8e046289fc1790cd63c4a869c4a70961431e2dd85d894fb0e4453e8fc582ca0fba068cfc501a14136130876ca0970e441d250478bde17ac31f91550b42167c8ec83971e4540de2d091548c2f196430b5001872241027f7c02107753f962208fae80db16ec232406b80da00040354fa58cc612c23ffc7ff1322203c12a89ba954749bc96e41cd954607340f381db1a9d3e6628586489e5f132426b8f2e9e1b480c7864f7783f63d424c5d09925611ffe4c5826104ae1ffa4c5c98b04b2201a7b5c66309693cbe2f692849e3b41cc0128f9d00ae0932786c3a9139a163c4ee4dad937a204413089d88d87072c0ef8dac8a8305d41ad423d8a824004361823c9e0315dc20d49f393e633a277bc3f71fc92a8e6fd8aa31abd1d0619886510e82410a5f3cbeb07922f9a08cc119204a3b7c5a891a89cbb431c1154da1831a08ca6c5c6370c7e17626c4ceb71c09356632086370ac1355611d90010d871ba43614d438cc612e268bc1ed03ae36a2544c37715112526121894898f305c49034bd58b7e488a5e9c02d22fd2f2e015913e979313bc8894bc78cc63de25dcc5c723892d46287919488cf044c233476982be1da2350c4af0d4107366d081cd1ad92a8e0e88d98953f0f541e08c7c951b044c7fc4a898a0e137a528cf0d144f0f3c1ea83c11911288e51183cf07aa31e2511cc7f07b2397a506c3c11cb9281e2e785d11c55281666f843719d9280e29483b48d1f1a3c1aa494980ae25224ffc161091527e62b68d1693e733b421c8cde915f093c12e8a1c81b705e406d45098a12070215ac2b5115d27b621d8f8693bf2f846fd81dd1b311d9e11b8766856b47cc8fc82b492ab26344db8257139524b66c581dd1aa907660ec892d178e2ee40ed8bbc925b24b40f381cd17a924b64968bfe83b325540f881d903ca35624aac9551aa207746bd495583d2073c6d649498a12070a496c1d117951d9e0ee8766924715bc2cb4921807a10fc7d248af92422fb44578bba9243248477b8d4e924307a40e78da0923f2fb40f38bba915f07a40e88bc8910b361c6a981dd177d22062b6859690f726c4192891890870c94421486f97a621bc0ee81e91aad21be6c881cf1b8d213e1f28f1c8b07160c963484d89da3622422c3c1079e3832421c12721dd20fe1f99002907b350c2188d248edb195c1ae417d886e05f239ec213013208b2391c0f908a91b8e108833b04551b660b9816f1129191e077858489270ca478086e70925023e3279257066a4b0a046c6470a56087c047808d02d1052e8b7814b0619193e9738261257918d6093809724bd17a62368ac0861706240c2822885b7217419a882c827b158c09e42398eee411a0d3c051035d050e861822c827b04f40a182f306d5050e9418eb321b60b6c0d392350472050a0d3c2db2506436c75981a70286095411c923c85b74a0c86d8eb3034e050c11c92b682874a0c86d81a702e23acc09e814321320c2c97392730b1617a49618f6b08da2b0c16d8a228bd305c412a892f08da11bc7b58a23143a2944513430ba1b63acc84c817104c2096495e92c30b160cd42368f6b1446283416dca510bd1069e94190db1d664ad416d92c5034e4a843fc86f30d3248dc9418859061618d4425430b86764baa0d3d28321b63acc0d391f105b608e62538a06834f4a0c16d830b034e08e495892c51d664ad496686f30d3218d67cc8491140d0c2e86d8eb306760c2c19d8eb304ae4bac237881c86174bac8f842dba506436c9038eb3027a494495885370ff249cc237886b1ed611b443c8a511eed08e696587ee834f3ae4423413d82864a0c29d82390642069c19b833d061620f409e92d325460d142d982cf05b6224c46c890504d6179c326863485b7096444288af117209ac2f3855f096e1b84248876c827b05c416d813d146a2524546858b1ed62a248d585e9820216ac90b413d82e2096449089df13da27e4173812713e646ac4f8849f0c9e04f216dc53b068a0b6c2d985e9107e1c8c4c089550c9a09ac2f391d50db21b6c371873d029e0c32391c1710e462a8c2378f6b153a46ac54f472382160b6c391483f9282279c5208a75024e2d4434892ba8bd316cc29d865304b220fc48f892308de24a48d585e9125920fe12c82db02e220fc23788431ed612dc248864f027a049c4fe84a313fd210e12c92aa907f042c16d89eb140a1c8e1358127244a475431687230db120f694f883d25a22a2a41ec3a906a220f412c9036907b042c1668a031262) (ReplayFast.packedGroup 6 0x2cc2266c15501fe0e2c25784ad0e021f242c484cd096212e4252815d15be23d41f644cd87161f242c4870102aa03fc25784ad0cce197456f84cd1e9223d64b687688f93055425784ad0f922b3c25184b10966199c0bc8adb07f221823e4c70102aa03fc47a84a30e5a491425884b31fb6199c0ac815d02f20ec420783ef095a285c1fc87c91e21285e25688770a6e21ca47ac155095a23d4333865d15da14dc57748f5895a3cb4558814f0292189c2588f7909221294434897315de025c47a833305da4852380c5c902aa0e2c256863b09623de425284a30cc2151c38084cd8b92162426683f915fd25b62128faf008a10d4597847d08562cb2431c0451f5d1efe09780248ed310dc21a842b16b611f45ac4747802a44aa393d15907d20fbc1d881651f1a137a38cc16102ca455c247437b88c2117c0b2864307dd05561bd815506f312b4255837915f51a5e6a185bb245505561bd8155095e12ac34b846302b612e433387190d2e055490f469782aa18e425c815b08c212c42488f790b760dec7968391095e12ac0a781490c4e2aa44b6886311da2b8c57282ed0666149e837900f06b1108e7f784de86f71cb40c781011661055625584ad02aa0dec57d872d0cba10744bd8f79002e007c0778871013a025c589437b82aa0de61bc84ad0956199c29b8af686f33cb425684ab157612c47bc849110e225ec19983790d261bb429382610ac62bda1bcc14f20dd05561c584af09560de41c8872715a20554572858f14b1055625584af071603fc211837907221efc7968aa908ba0dec0a7814902aa189c32e8f2312da12c47bc84b90922218c0af864911da0fe404b8ae10276152434b8693142e1a143768255019204841ae472787160de41c884af09561c9c572872d8cba434a393c4af071603fc2118379072212ac4b68f2d15520ccc393817910c6057420587bf08ba0dec0a7862707f2025c2508ae121de199c7c982550ed23d7c50b4727895e0e442558f61070e1c66570853715c90de61bc8719096610ec1d047199e5a12bc255814f0292056c0ae817908ca01b431c86430962434c1f7849115ca2aa457188ed12da218c19982ed257e41ba1bcc4af09560de40ad815d08ca01b432183ef15a22b8c23788ec86f3350c25c86390c7619742328fc506f1108e2698719097218e4211841b072e4762211c719097218ec259843b08460e5c1d0442389a6134425784ab095a2b642118393003e0eec1f44719895e12ac256815b02ba3e3c56c83930a9e0fba1bcc4af09560de45684717826a3fb2330c4af095a1982380c86907f22bb21bcc4af09560de21e6c3cd08620f441df8b6f163a2ca44908b6c8be717cc2fb84de8cc32b3c56e858915bd13c62788b68899b21dc2c4887487f70054849437995c61624572418f87160f3c2ab84e501fe063c1e083fb07a6133459e8b5316c210ec1bc803b074913362728b3d16cd0fee0c7838b079e1334330870107f5198621a8660831f0e2c1e7818f099a1c5c1e983fa899b12b45ac85cb085613342384717831e1c0238ac041166d1c0607f838b0e021a2e215868a8e030e2c07f8b070e4e1c74200868b9f622cb21fdcb7f08560fea0c7c3c1079e0f4c1ea818f16aa2d6c58c847d2146135c21f8b2688e700fc766418f87aa0f4c2ab83c1071613942398b21163a10ec23e8f870b062c5458b8291031d11ce1e9838b0b96155c27280ff00823ebc1cf843b08e61c645a346618e0219b438e867108022d92319c67116222c1a1fdc3fb16fd1336592840088e710945878b0708761c9c5c18b0c880f172c56a43fb88021c7c3948b0684c7197425840ff8ac603fa0a9c661218d03fe07f838b0b961c5c2ab8407098e054c02083a504c646345e38d430cc605742ec809d215216ec045908e84c712bc2568ae720962bf211fc663218d054e1c584e109921c5c27d80ff080e054c2e58557099e13341e08b431e363c2c0458041095a0274056807101ae2f1c7f58b05151a2bf20a9c55707f62c6c0f186330c6205240a981550c4e12b42e5851f0e861d2c3a687471d921cb435886cb0e9e2c1c23981930322000414b82990522163c09185390d161a3426085250d821b5c37782ab06b206bc11f826287f7155c02084af0b961c64584871507f60f0405c8b39166f022c04e47158e2a19b4338839f166d1c6625780c503de0fec38c851e963712bc06292031dd12c1e256910a880f13ec20383d51629101e27083d50702101c0228b128e0312b4393910a880f155c203818f96362c1c01581e90e02063a203c40716252c6e1cf8b1b167b140433885cb164719b489b4407852204140768b1681ff03fc1ea8b2281ff1c5c02084c9071612bc25584ad1692156c59e809d01720fec38a871d16620f4c1e08b8516e211248518b810ada101c07280fe967b022c1e08b708e2f0f3c5ae838b079e2e1c1ea8b1909920f045aa90a316b2022c59e871f0e2e12bc2ab84fd07f600fc86b47018e021aa25c3c3cf07a62d6a5c1c71d08012dce02c83a0887f10fc7c14b6988620dfc77d8401895612b42b6840096bf035c8b04b3d8ada12ac2568b3c9697022c0124b3d8856100259ac08900492c9638e872687170e2c59a4b118e561c1a38dc08501160fb2338c4af095a429225fc0ef00490e2e1e78b5f07822dcc1c58b3d09f63ec425f438b87aa)))) (q (q (ReplayFast.packedGroup 6 0x9341848f3d11ce097445381b11fbe235446d83a905fa28dc140895704d638b2184c78522b60d5c055824d0f0a1b64481878d114e06c446a83210f62082447386571fbe236c1d48a37112a09ac9178127207a0c222f5c7850cba1e142f586d912060d5c1a787c50fc20984473833d22fe18623e2c34f06ae1e142f580ab0f6245fc30c82250f1f05e406f478d84ba0cf44734785920e1f1436cc3570cce159a1abc5491206217c1ab88e7067a219a1abc85f06421524481855311e214ec32b83570fc209841fb80a30f0a150437986e923350d5e9198549120621c448383a90cae217c190878f0f1a097416e83570de61a648c888f90676225436c88db093a4882438c5490f89217e2a4890310be219e29b890690bf3d0c2a988f10a9a22547bf84a5094e24041da83ab10be0404689485f91ce1f2619783a88f8b14dc48147c3888e12fe27b8fae828f426c48140d3806e12fa066c0cd028e034a3dfc65102521264877478581463bda314c2f503390c36314830c8cd319a41b247838be23d123b4c33d23fd1d06025867989ce19e2393c4c709a616ba0a5c32b02951c6617a85bd0bc1189e3138c91079e327a316c4e90321189e1ec83d51d19169e1ec83d51d15068612781a08a4f471469444cd89ea13a473044bd85d646c2243c90305d22b22242cedf1d7d11468128b5117710a7e17083310b160a7a138c5bd0581068616881a11b31076e28182a503b6146c3a18ec901c606bc005827087630b344f7438b8ada10120d6c041013904be09780fa82ab055425e84bb031f06b410641558326055435384c10d7a08320aad0ed0325053e243848508a1052e167826b0bce162c0a586d122b9052e36b86e1029505260ad8f12820f16ec22f40ff8b46166c26f406d80da03fc0a481070d2e13dc25984b102b2198c39385770882169a083c0ff020e01b20a4c0ff00da0524083c6df099903fe08380ff0f923c942934149895e03fc2558f2d155212c447686630cce2b8c57082ed031d041e08384c901fe1c640aa41078d2e3cb407f806d0c5a12bc0a781490c4e12b408385750aee1d04553896b0716128c1d8438b95be2b3c2c3838a8e8301b42b985770aea135c07f846302c2123c38ccf1b0a4d041e34b810709462e1a34bc65d094a12c2083c4ad0c4e05240a784af0c5a01b407f81070b4e198c258847d0f91041e38c81591e5a161c08387270946169c34b8acf154e2b7c1c5896a8e4f122c31b84b0820f12940834719897212cc6a1860f0946169a37ac3a7006a289a099c1330f7d19ae01a8b4a8c6319942f0458989ae16ba293c3d5079e2c6207fc58901fe18dc0368527094612cc0ac848b08822e1a293c0ff0cba198c293458981fe19ac31886f5079a1622345c17706c518c637a84ad01fe199c255868b15ee19ac55d818f80da161c31881490c4e155c2ad818e8deb03fc34584ab095a198c57c468b879a03fa246c17909650ec6245815909650de62f984df0762123207fc4b10d1603fc251872d06f103fe34580ff095a3b7457683f91ef221a2345c4b902b605747e34589895612b455d82ed11f5149e2d5806c899b01b41ea83cf1626427c593439b826a17ec18d40ff81fe12ac0a48627095a3cb42588f7909220e6c47d8abb12f621c45348097082b0b7c933439b892203fc03685870c5a053c31384ad094a10541cd889111c21f741998f6720dd0e6e07f806d0b0e18b40a781490c4e12b41cd895f0e8224fa20ac4ad10ee0fe476e8afe8737161c30383350666292a1c5c3330c0d03fe2b280fe86f70e8484283a4831f0d7437a85d282a7133c26e85a681ff01b407f8153031e15dc1c8837a831f190c212839123b103fe07f815387220fba07fc06d01fe13dc0aa83e5074103fe03681530aee190c7e4854b0a9e03fc26f415580da13dc3e441538c860dec23183e50e3103fe21280191f5e406a036c38b01fe05540c784cd09720574036815311ea3f3a0a9c06d099a12e40af815d02b6055425884a31ef2063c07f81530f0a1e0c1cd85270c86456420a84628a4f17cc32483ed0b7e0ec426f415380da133425c815d02aa12c425184a50922063c79683f90b121a2c0a9852715e91a2e2938ab48b1325d4293c3911f35054e0a786270666025c8778edd200249ba036c155099a12c42518f79095e01b442f83f90ac62b4a036c4cd0972056c0aa84b1094a12447bc818f1e5a0e2c2578153204a01b4393852715d611bc4794527895e053c0a486270b122ab44b888f115060ccc169852682a71da41c580ff02aa1334258868b0972057c0ad8159094a063c257837702a63e3c3e185f3091e105422e88668f871f0c2c487c482a7054c0c748679f2619223b4c4cd02aa12c42528f79031e0e2c25790c70e4e0fe4433468b88fa1a2c3b4470187f2217a266c155031e18e438084cd0cba199c257896d15ae14dc569496d899a19743338663071612bc433853715d6163452f486795d2162457347c987820f3c5aa472790ce16244324701894602f4330c15b096513360c783cd8c7618e453e439b89a613541cd8726831f12b4266818f0cc6199c32e8b010a6e2bf20c7c155071612bc25684b11ef21294251818f0cc221841fc906715b5063e0aa84b109463de4256818f10d20fe476e8aec831f0554258818f01fe0e2c3808769079a0f045aa47019f62) (q (ReplayFast.packedGroup 6 0x14d652883d90ea214d464c452382a6086c2ac81cb09ce147c00284370e863b2435e839f1b9200246f0820d0c4d00163a586ff0e863b241bb8059030a00e4012821b02a6139c0e583d906fe0f142918f05192a0014048823718ad148e1bb8059030a00e4012866b011237046ee8237000908360c4805906ee00d459a415382a60e7c10681890a46360c3c383c11b0108360e5821b0ab2054c3a784e30a0614643a186bd1d9200241cf85231ab5002611b852522ce00241064787873e360c02c83770cd64612291c21b0396156427181530e9e140c28c87430d7a0e7c02c8377030a00e4012807f0f0e19ac04485230f1a0f044c887c08f1b3a0c89d8dd88f0f156427185030a321d0c35e878719161e345468dd88f0f01fc3c38a8d812229423c3c55909c6140c28c87430d7a1e1c1ea8c55132308dc10647878a4a0f5462a474f873e01641bb8db51aa606141e08db30cd62a3229cc1fb20f9054e10d855909c6072c1cf805906ee1e1c4c881930d4e1aac354871d0e9e19bc28f85190b92130428185391b6a0f041e985ff0b9636cc6dc8dbd0cd6022c29a84d90316054c1dd8db71b46109423a827293230ddc02c839f0396086c3c38991155234824c8c37700b20e7c0e5821b0f0e00d44c880fd19892aa601a80fc93230e7c28190df0e863b2400283c1046e1f040c485e320e91f0601a805906ee19ac01280891bad1e1e27187870806064c6278c8b004e140c86f87431d9200141e0823719122aa462a47878ab2138c354866f0a32140c5468db484370e7c2d3839f043613bc0e5805906ee00d4568802515ae43540c485631d1626442ad9211133e1e1c1fa87c095af062456b8249048e18ec2b24ad7884a26441e781051a7d26460c485631d1636ec6ed855b046e1eba10dcad71322086a56ecf2d21b526467ad919e84370ddc02c8185007200942b181cb073e086c4c885a78b4e2b7464e49918112448c04589910c6245f210dc39f06ee01640c28039004a2b7c0fd821b15a3022c31892af1d1518c61e78ad084374a342b186310436232457083a9236e11b45dc8a6a95c30ddc0c2802515c2467479d90988437158c318819b06ee06140128ae315c2086c5dc919d1e760ec61d890da84373d6410d83b38cc6178210dc3770c86142c8b7839d04360ecc2994ae39e5a46d412a82df05c20c2445b4ae1833606141bb90530cca05640ae83650bc2088428585bb22de024c1d9839c8c631f7c41a82cd05ce0b7c420887d10b216f43184adf86ee00e40c2807b00b200942b181cb073e3fac52880911f4626448be8add8b4e0f3c6474ad7873e2b566c383cf1b21072e1cf8a1723ee0f3c0e54aa9831202440124a1783922aa40f681d715aa36ac50b8cc895532aa456b8ad9879e371a56bcad516f2074c73881c91f82131c01c805900fa34fc7ad80ef01d603a40768a8395060bfc18186bf02ee45841ce4ad5879e2aa60e4839f1552074c0eb8e61142e349a568c3c11d092aa61cf81c91b76345c50b8cc4951b0f546274a178072016403e8f5b01d203b450b4a8391ea0e748b0817705f616f41624a7d8b9636f252cc3770492267c12386b50c864a041cb8f9c915f22bc50482531569289e5138251049e214a513ca0904b6207250bcf2d178e3de41808639058925ee23e84548397072c6a981d71b0d072e0f181cb1b751ad626b86b48d9b1b344bd8251049e21624bdc82304b6283a20cc0ad014e0ee21cbc377072e044c231841909bd25c63618d5103ae35ea361c1e30d8525b66bd85cb1af925ae31c922a91bf08cc044822a860f3cb446f400d860e003410748fb96a23afc4cf8ee31f3d1ede71285cb1c4d159e2b38563149d159e2b38fc109f223ec01c80590f6e1ee65e3807c8f6f266c1d485131c56173c1818dfa8acf25ac524872d14a601643dc87b70336159c29b8a4e8acf3d84333815b1fc6159c5ea8547250123ee47d899a92d707ec45f846f08d60ea452589578cc6250e2dd85e0927f196430c89378c7e4552480ce27086e383a47dc563149e097c129882d0e0e278247ac5bb08c51c1e45f8943149e2f1c1d4846f14921cb4363c53714a5076e2b7828b03b51afe2e391ee8d6b08543ae45918a064442242c4851f3d068e0d183d907aa38da29ac43d11e10b5635f86c704c906ae0eb85590a06138c3c682370d7e1ad433786c70356145c16a8a42898b14b424083ba86e744144cf83b6834723d41ea83cb07b6391c67c8e411f62112436f84e10996392c72481a300163912007c4490201002e22d850106de172c215856d06e6003c005838f0e0e19b4382873f0e86131429a859091eb0f541ed83cb1c92138c7238cf91c8238f47d886df08920e7c26584fb1c962fc46b881e90b962f2435686a90e7e19bc28f85370ec210ac0d18e4486e715b428084eb08b6172c1b9871f0e3a19bc88348f389ee16ba478c57711db11f421048db85220a6467848d59a3a0a3467e4891864a299243bc127065a04fa11cc2391dc51626264858890e30984418486783d2471a42fc85f102609844df485f84ba097c42e47c5888e482a3c6c23722ed1e1649b895913ea253236cc50314ed17ae23e908086af0cf41b443098db2240c3c285eb06121f84130825f11ce229c4f48711067a225446d88d507520a04194826b0ab238ca184c5eb0db2240c3c283570156) (ReplayFast.packedGroup 6 0x19ac285852395ae46ca285c0f7028607fc0cf807b021e0e443b28f2d0ac60e7c29191b70e7a142c42087df20ee216239ec8ef150241dc555452395ce051c43e850b87ea397c106c3c51ccd050e07b810f0722050c2428ebf1dc603e45a880590eee08341088fa9045908364d480f700b20ddc03b81f38e7a00920a1c10f0eca3cb402c81cb000a2ee400b807d0226158c16c91b313b20834237874e821f1d9479689a900b20ddc08786432502154c09e8b510396001400b801f150d043e3b28f2d135203dc02c8377021e072c00281ff002e007c0f98ad514b20d347f885230222142c13b80f5073a40845af814295ab07cc08780f703fe072c79685630ffe4084545ced7049107ce0878005003e005c07b81ff03961d9479689a90ac601641bb81f3073a142c543cff114b3158c47ec2d907cf46cc8d341f3a0420fb405687fe821f3e7c0878ed114b22d42087cf9f021e2d444cf8091073e03dc0f983e711fa35d41e78d7891fb078c73083cf1ce10f9e07b839f03da077c56a41f39d7e01643b289a90ac60ddc8d381f3004a3b048cf80ed058201f4184c6391ef1043e7cf83e7033e1d94796856300f629640d88ad72366043c47e846d061229aa47ec7df11ca234c47e8175055a1b5c7ee86eb24b24a1a184c46d08de2a1c55e8aed20ee1cb4929410f86120ea443e8ac915162bf47ee817108d6043a56bc7651e5a28da52cc07b0eca3cb42b18ae48ecb2b5c03c8a59233a3d6402c83770eca198c8f88f3b2159086e10d8ae105a60b34527476595d6177c52c850f215e46747ac89a906ee350c331815902b605742f0917f23e212c42dd90ad0eca1ec429880ff20fe03ec108828095d7177c0808663089612c2574c42502012b7e1e78e9e95af29648ce8f591d7e198c8f84ad18fbe096c4724aa18f9a227c13088a494b3016407b81ff000a005c3dc4a17881a23d24d4c1870046001247ac11311e923ee2f086590b5d1c661db8a508e0f024411644ed89de13b42718d868d7716642cf84de8acf15642d38ea312423a7a2aac5590ab63a2a195c6650e3107ce01b919e81ef3cb42b3832b0aaa158c1cf80f711ca083450b889302de067c0c680631192451416e832f0bbe240c94386ef0d7607cc2e58e63079e39ca07bc567065601ec2aa85630e0e3f0427c85df01ee072c00289d9234e11bc089874f93963de420682b98c72118a07bc07b16a202ac07b88fb04461e3a07bc07b16a23afc1cf82b901ee288a383c07b1f8213e42ef91b9142e0ba4171870716a1159e195807b0aaa46cc2b385df15a20ea44d4874f05c60b7c4de49a9875201ec01c818506ee1a2c0bb918f044e18e406f8f3f014e2d447f881cb13520b34453474f91ce09744534567865601ec83e432b8aaa06142b183770e9e07dc0028f2d154246cc56b8a370bbe13e41958adf13de1ad48b783b2865700e42aa8aa123663cb43a78059030a07dc0028ad7146e177c27c856306ee436c52c86b5044208448b788f10bc20d4c32c856711d20cac46b4ad786ee148c076919e95433cb43a781f7000a007c2aa8039030a158c02c837715ae2a845dc8ff10a160e748108ae59d664b2486d4aa18ac62b5c8db874f03ee001400f855500720e7c04e8a22821f2bcc550872d021e2c0a571ceb321b611bc5514ad79e5a1d3c0fb8005003e155401c839f0bbe2b5c08988f50b7615dc20685e10cb2454a570c8c90592239256fc2cd05a6159a56bc5df0ac6350c33184b102ba178432185bd049a27bc86d898b253a0b342358aa3013a112c7ae49f7859a27da3a7c0390e9d2b468d985d10b9e156c7534aa984b6267254dcdad1536097c12e885a953721f412d8ac8951b3afc126455580b200e40fd855500f928d64358a35139529ee8108ed6946b096c55a47c184be09844db45558aaa1f040fd850f00be03dc055878e93230cd454d40f780b202ac1a78039030a0ddc06b924b02d2009407b84850446267a478ceb724fd1f062aa80ab0a7207ec8c5824d0442190c31d85d91e720c0a2aac1fb0aaa3f023c3c40d08a915560fd803900b201f40fd8555178e0c0a2aac177069201640fd8b51000a007c29c8039030a0e7c1bb87870aaa18e43328361203a0bfc11782c501aa473a2aad15b02ee131c1b48227066e1f042aa839d0b76171c17f47c18f82037c0bb833f045d15561a48023003e005c2b183770bb240742aa87c11ff23d2c32483e514a11f061f38a508aab131c26584c9073a15542318649082e17f23c3c1fb1f8213242638005003e016411182210f0e489c8bd8f391e7e05dc06f80ad0c7218dc1ce927924c51e3600b807c8f0f001400b874f80b201f229ac65f21f1148e011801f002e3f2a10dca3511a60b7c53d420d80f622920a9c66f232500160a983cf000a086c0a984e703960e7c2ac85231aae140c28c87430d7a3b240048d5d041a460a291c55909ce00cc0c983c507ae1abc35486ff0cde0dfc28c8425085210dc2818dc31b9237044788dc4800b054c1e7821b000a148c2e885cb1b5614e46e44523800a086c2ac837700b2061401c802502a6139c0e585030a321d0c35e8ec9001217442e5852319ae378488b8dd28a470e7c1068a8c800b086c2ac81cb02a6139c28f8005084a1d0c76486bd06ee01640c28039004a0e7c21485230a6a02243a780091d5a335a3a7cead1991))) (q (q (ReplayFast.packedGroup 6 0x8a404a878b061b00443d1816f02721a4c376835905be1e72155c0110f46062c0c483211f2a1e84191879c802305ec00883570f6900463c8879d0f1605ac155879f00224b5c3d042ab8f16062c0c386bf0f560aac17a846d0f650aae0c5818702930afc15e8639029109b60c281890455008618682aa8023062c0c483371f2a0c5c0ac8163063218dc1b380210f6a1f040c381610c7e0b143cf87910f3a0cd409a87ad09320042010c349003215a2008c79d0efa13740c58185099e00840c380191a3234746788caf198613142d487c304de09b468982f91a1e0eb41d78797006613d400847c18f221e7419a818b0046061400c80fd11b632ba09ac1350f812b5668384291a01299e2a9924c926f168449b4a3581163f9a4bcc50309d2074428d45118b7214423ffc291210d0cb61968a528f83062c0c485fb063d1b3636687fe825f04bc198832f12f104be53383331279017e51a87c100be202a02cc12f00b11f661fc83f30fb12b461118206955316f416146738ce61a4409c4aa18cca0cdc1b24a8b8d160272543c2ed02e64132541c2e305de0ea252cc32d1f2d1b968fd86e486af197c1ab49a393461182522c233045a0cdc10f49a9866640d480790428277025c09d477b87561dea4d1c15b14b125c62de83b292b316f415f49498bbe0ea246ac14102da3c1a2f9c6651e71169e2f985a690f719941b245dd8c7e18dc2ee41a78a0a069a1bbc63f0c31073628581cc86eb0dd41bb83a09013236c46a47998ca6028c1fb853d04be144c784478d88da0ea23b2c64304911cf67e9900b0e71187e05b861e8e330bd41b2470385ea16f4160815b1e2d1bd626384d31fc51b9e2bf841a8d873afc81045f386661e122d3c78512b22912149ce731b260a4c73e45678ace0a6446a4567997e0a3c655450b8d8646f44b843418682266a27ec79b0f2e095c3cc448585be0b344d14341933a095c4c243019336200412a898483e7225c12c87cc828713d486a40f787f20fcc40440d381a603da097caa104be09743eb410f8aee16ba07bca4f155220d2069c0d3105a097c4cd40d384ba0984400407790fe096c565405f84ba214a02ccad11149001602c837701ee26a40a1800500ee017c0f940c79da2121202fc01f018e001403d8143021e034c2878f2700be0c040978485061f0dcc768430181a6043c2878f7d056e050c00280ab00f60d3c4d480f706ee41140bb80d70606072c7e18fdd0466085438c41cb848608b2069c143000a02ac03d8077021e0164810824d25021cf418040c782860014055807b069e043c4d480f700b2031c07780ed01d203ac069824d0a0e2a0a069c07b069e0e7c1bb850f1efa121415b8ed1133e2d7c2988f3f0606040407f85d909fa18dc2c28f8a818f001403b80fc800b043c1cf80d3018e15740e5807903f2001487485a68397016403e80d3018e15741cf80350b4d031e08780c701ee050c02c803700fa07e40028f2d003e0274119822d04220404396833e818f034c2b181cb0eca031c3ef41cb80b2142c0e480d3073e072c37a807c8397072c0e489a901ee01641bb830f1f3e121476b822d0cd6105c792430f821e050c16385630aa602dc4cf8fdd0412441479686970ace21643fc884b10fe0c3c1a0456784b62a5c565896324da1284373450b81a6050c08785630a1607e440783f513860f4c7968553016e3b444cf89bb1fba441410489b10d2e276c48c887b0dcd142e0698143073e001400f813702d30f3c1e08d1e826f40849268a8a81a7050c11a810f13520e7c07b84ed026e07240fc800502d2034c65b8d3f1a4200cc0c986a90cde14642818cc881a7007c1cf805906ee034c276850b21d6460a285c50b0e861d3476486b1032600040198db522ce3a2a285c50b1b6a464c745450ba1aa10a456f91931b8505a627691990aaa467c86a84330852159a09bc0590f1a142c0a1810f13520e7c07b805906ee0014287807d1f0a0054013813702d2169c2e48cb709da078c8cf81931ff6147a0b4c23306be0c0a0a7c4c9219d04de7c28f7d056e017c1a78233045a08541088241129205a454382f5067a0d8409b86490be6053c3814a8784660c0c38cc71922aa0cfa38cc6bb067d142e02c8fa8828703dc2859199073e15540878143000a007c0e589a909da01641bb90d5085210cc8cf80d30ace157456f450b821e050c002801700b2142c38c830180fa3cb45e383008e333cb438c47b98ff209544974719821e01ec2b187b9253a142c17e810f028600141c8807b003e0e7c47a841721d61c623dcc07b021e050c00280f70ac60e7c3dc82f921b611ac3318aa30962128c8758a81845a441452847b980f6158c56e846d1e5a3aca3b2c17302e23cb442c450b821e050c00285630e7a142c03d82f305ee2b92285c10f028600140e5856300b2142a39ec6bf0a4703e476f450b8222005c28580f91dbe1ee48d3450b858a1afc2de91a6828707e45a8410f873e03dc27685631e5a1d940878143039201e403d81ff0a16436c75990ad1dc6262c173846f224e32b486a8d008a1703dc0a181ff0362148c087873d0226007c1c8850b06e63b5c92684170f62118c0ae8a598c7212e23a7c15d0c761ec2285c73d003e050c07b81ff036201ec03c850b06420274119473d86ee01640a180791352009407b81ff0362237c1098321045a) (ReplayFast.packedGroup 6 0x277a6aec12d0f81356e17c833e9aaf19342c585d293234a4c1d4432d865a28ea24cc49913211bd685682008cb71b84231456184463d4c8a943758cb61bd42b0854306e9354e48a833313a5351e0f08d949a470bb490045c38b86192268bd29104fd0c4e18982808727180c60d437987260de2683d0ab1ef533e62728b5c993706fc13b8024970704cc244409382c2024c3da4b4d863a04b45a68318923f247c82842eb95060bac16e82e511cd0bae1d482ef05d622fa451cd611c260a446f347ad910622a444f87ad11452d760ee8b5c925b24b45e049f79b6a0f146e048a78772294244cc3c91ac90f4644c889f05c2229a1bac37523190efe59e83d1077e318a45bc12117410e6665b82971a810b3e2e082c482bf057c16782e713ed0b3e16788b6872f0e641cb8466920b01c47f048d391a62414481814b11b117d618f85f51705148e2918ee2992b17d418f45338c7e14ca456caeb0bb10b3e16788ac8a6714cc2e04c898bf64692642c5b9038d320e40182cd0f9931667d081c698ab15ec7b94b378cca2cda627c2f3040d312e75a81be96cb2d941004c3f9ef647525bfc60d16fd2f561a782490f62016c5c24b898cb247c25c3c00507412e167bd81c48b8740142e184de905320b43e882d310512e0e2fc84de80bb0d3c35d805c970331f41e48c8096ff184c32445c5985e0f1461945c18b8a170426f4551846a00442a8854d01fe4632296c52d0c912df63e185de96f717542eb864896ef320c2e58c8496eb03ec26a4b7182422e9a5b5cb6b0ba2173c7404b6fa3c231fa5b6c36306ca05747f44b6b9cb6172c72c41db8b9a13940ed4b6983f60e9a5b3cb67190d176e2ed907096cf030c05f8c0696cb42b41d14b638cb218625a1c0ff1f5d1bee5e985cb16861bea3ddcaeb0f751bf62e584370dfa2f4a5b0d17f09bd2d7e15790ac96bb012c28190e096b701ec1034b5981da0092087c4f70882043a0b3c4ef09c6312a0afc3a9247222aa06fc15f02ce037a0a3d09b23b6051a5abc25104b627825aad06521851186370846096a709741298a12931f09544c74b4d9ffe0a0a5a5c25104b6282a5a4cd05051233e25a3c131025a00925a2c75b168719bc25d4b3f896612c40ad906a967b317c70783c31c192cee4228f188223044407d4b39901232ba10ec21d02623fda41ec3110eed1be62728ec6887313dc7f2442f83de140c37c442d907a10b46a384391a4510b6216842f1a5120f641e8d4a966f16f48f34b3582de0b7c091448b87720edc296848a966313bc0c8491f858e415c8bc891e965f093c1288854801713940054b2d8d522cae33790dc9653134c2d641cf839e064a593c42902852c96009901e9643010c225853e963f1f4c16487d6963b00dc89341058892041258dc45b162a42dc8454b19846608b410c833e962f00dc07e4b1588b63be2491c4f30522248a34fd1f90e9912ae09484ab01461a7c2d34b138ffe2be23acc0151935165e32884a1012e1052006c56f09d6180c29285970eb21af4071800c8dfb1bf437d873f0cde1d82588cde91c4e0a446b34b0f987e31641488c6c81a3195c06845478a8e41c2586c447074d2c2e5dd903117bd2c266768cd9052232a2583c29707511b7604b86dc816b02d40124b058c2a15dc8e48f7485ab0b548bb4b0381d603f22edc6430c76176a580c4a3096a056c05e4aff808a2bee077844302051ae635c81a68a3f15e427c90290502005c0d88ecc8a3b1574062806b0cfe1d3425dc51f0976147235dc5071f310dd61ba86ba8deb0dd437a4af986ea408a35ac3750d6903fe1ba80fe8cd70dd4335437986ea0de2099c37502652bde1ba8f1c95df0dd48234aeb86ea45ba570c3751fe12b7e1ba900c95bb0dd48ac459d86ea167256bc3751e7527d61ba906291b70dd483647ff86ea3d923e0c3751fd51efe1ba8f928ebb0dd43ae47bb86ea3cd23dac3751d811b861ba8ec280df0dd4037402586ea009226fc37509bd008637786eb0db61b8401047b39dae0dcc50191a08f5f15bc3ff477b9e920e722d3c4950ef513f61a885a6875b0eb427e45678642159a3d6c3330f7d069601981a48f57018c8b447a9811249ea38cc6650e311e9e0ba904c8f4707dc767406d80da2caa3d0c06d16891e7e0368b568f3b01b4585479780da2dea3c8c06d16ed1e2e0368b3e8efb01b45a6474580da2cea39ec06d163d1a0e0368b6a8ccf01b45ba462580da2df226cc06d16c513561ba823500223e7220ac17308290d160f48ef282af0d140ab4499864627d2211c99f237d0ebe0d18c6e86bb05d434086850d821bc43a2862504aa0d721d6c011049e094c3dd43678cba1a0a1abc6f306a90c3617c887a861718ec8094139848e18ec0ae8f128023004409ad211055500661d5873c802309b40088375055604e47db866709ba062c0118185099e136426a8019094e18542528edd0f5204147d7879d0f5a108c21087a70a4e0eac69d84311a6900463da879100221e7419f830b026a1eb2155d29924d104e615580110f6a1e443ce830d0de61a6418587ad026a1e8419f8138861700443d18129093226a43c5413980221e8c199816f024e04e404a830a861b00443d190430f150aae3d7879106ae0cec3d0812700221e8c15586570f160c3404a926886af1e440c581891f2a1e8409387af055600443d18657030a)) (q (ReplayFast.packedGroup 6 0x5c43cc46c39da63ab2228ce7117f607a46bc434185323952171c2691dc50b5e171834085a339cc1488d7881bf037c16b88bf05a222ea16bc2e905ae28c208bc451037e2d440e081171f191ae61ed8c86825f04bc6e98a488c7b0f6461c45b588b61ae2285c751079e142a2b3c8690fb611b4436450b87a60f5464644bd87e61c02247c42b197111862358afc875b0eb4230846908da0c1a230c8e708d62ada1d6cabf11c211bc558434d957a2b2423688e486133a341488e3685bb159c59c424ba30a460a0e6c46d15e504ce099848e80a7014c5e388fc80fb01f45e38052818f031c5a840539e5a014a038c2cb140e0ea2029c05311fa01c47d98955039a0eb412587c106060b7431e8f7885bb014c06b80d505ba0b647d98099075a0e7c01a9045236611848d38f510a150b761a6928f2055092e47e8fb3039a014c038830305ba0b642da824b0d8608441128ed72366496425e8e5485bb014c06b80d520f23ecc1d689a4839b014c47e80d501ae01c47d98955073e00d418182dd13ce0c2416c8dfb1bee37cc6cc8a5b039a06147c387c1084a41149478e851bf10c2604c830915c1296e2ab90e3234e1d0c22c913293cf0c0c16e805311fa035406b8071030e1f0476989e705b2336a4f3c05311fa035c06a818700e226963e0928f013200d41848e328a67190c2994955970e25524bdc63906c9255647e8eed06060bac6d948fd80a600d4854807c91370c0c17d86630b7a17621a0c89b0592227a02ac0550681121629580fe85c70b8c24245c58b8a0f2c1ec8d1e91db14dc48e48cf89d23ff23acc22d12aa08ca383c33d04651a8e0f18142876b14a41da44658af2375c140437ba2e6135c47642dd85d62d02165c6a319b5094e66f83d9184d037e17182dd0596233a029c0df17123d4438380df17123d4402989e725160ee2029c0df17123d442b180530eb200ec116853100fa015c129813712f5014e0298b89073e389470b8c650076037c1ed8e230f86389c0058e21087610847d742538eb2296c1dc405588ca097412989e080a7158c06f837b17123d4401d805300aa4a2c47e40558eb201f402b813706d61b32029c37b00a6326c7734053971200ec1cf8f5106f601f402b81cd06d6316c5c48f5106f60e7c01d807d00ae073402980550ac60bac729919d15520fbc4d2899707ee320a64dc36b178e0baa5c4cb871bb507ce0f988a4948b15e42d749e78a6208b24bdc22d0a6229121bdcf2d13ce2f1c1bd44c592f6115a1bdc9e705f616f41a680df0eb2350c33184b102ba3adc26291f107ca0e8401d837a94b7001482086cc93cf3cb41814979866e430a296d22d22fd14a6294852c91fb3b5c116427b84f60b12417c03b0f851c8e39185848f1f1e3c1fc83f3105d1e3e41a83f514b51a8e654829719d91196527824f13cd0f464bc83c389d24402175c2eb07a2348c92089bc81bf0f0c06f917b244e05e43c78f79178e3cb435180a7015618e432e8c63000a11942b1830307423d4401d8233067e2e2428582c311f92e260c385b519360b0258bcb8905f52be63058d8a95ef47c45c2495584220cfa391c0ef162d0f9e07687228787158c4aa83c3000a2be401d807d00aa015c7968af70c86119476080d300b22a6c18182e70a160f9a70cce19133a200412c89849c333864128825f13cd386641a825310292be65c383c2811b0fac1f4904102ba059404642859bae0a124aac0391ea225521e1c563077e00ec7968af91c323cb418183c3258a121c1fc8ce49d833cb470cc66309621f0c6c5918d1c32177a295c52f0a562dea41ec83d08a92be657c8b169c3347c417d4c9785ba0b8c18343b787aa0f0464b437b8cc612c43e1918d07de0ee41db84c909460dea631ce1907aa0f046314e1998ca0f2c70c4e5b8066396a2fbd24d07720edc2fb8b7a81a3028406846c38d86410275bd24d098a1922729c05500ae2aa40e691ac897b0f047294487a30e12f42434c5b98b637dc6fd8df32302357a742cb1b1bc53a066fb8e638aae37ea5b9d0411dad25565b9807c915f22bc4aa4e618062308a72dc02f185d3966882839b218526d632186410b0a2b724d2c8a1134a0b4c4da4e41937e095c4ca43ad826a0eb257bc75915f22bdc3664cfb842e0092503ca071bf6172c6fe498784b2261a59ecb3d04a6097c4134b3d90fe094451540b381662b5a125d07900ae16d4055824a960b17045704af9802e3e02508cd1b051a33ea505c25b04a22844505846d11610036147800c8a3b07bc28e4adf887a2c121aec25506b9236e8398af88d6b132435a475d826a236a189c1350eb908762c08312815f02bc10e477187ee1dc2210c47d087613241dd801f09961082513c07900e601ec15580248c0f05ac30346538ca63dba359c1dd0d650f1e0c58ade87870f0c6fb43bf877e2cf470c83c718c908361e7820c9017289c40589b687330e64682480b901609544c6414582d6051271ecb51074938ce160921d0f6938b6644833e9c1b08b46eb821e9bcf49dc4b24ddb9bb63eec6324ddb87aa0f647074db39b6637da6ebc22d062208ca1e1cdf50786316a6e9cab9066a2572570d21d15c136e61738ab69b6f0b8416f88f89b670f3c6f84dad8442493a6d5c217063d361e441890b05be243a6c0c57922a51ade02585030d6d35f61ec8bf69ae30f2c73449dfa35e) (ReplayFast.packedGroup 6 0x445405a8cdd0ecf02e43b3467993e619e2700c22701b937fe253861c831f381c7008e090016382a028c23700a2063a607c503035d2e460d18b908c8f191c17e46198c76190430c4427884e10d47504c09981210ac6074d8991e236226cdc5f10cba186247dc8fb0bbd14ae27b85d70a562d8235fc6bf20ba0e725b1c5f116c52cfe6758b3f174135262ac8d4897e7061c03080249653131c5944be3801a2fca33ccbe31b36012c6ff8be30cf23822726cc1b17860a445f84b49969232da508ca11197924de49b8b6289cb139489a4c1f930e307a4f5c9eb14ea095c5294c21a3be30826cacd951d520a447264c4b869244f477e8c4a9c1b375c8728e0c9313203c29b8812902b26c44c4825910090c06180881497bf046417f4bd997b22f8c5f7800d17bd24b61e2892c9a6f0f6461d4c4d87b23092217c42f23ad122e1eb83c51a6d103600f840d0cb512261468cd8849b122c244405d80ba09325c7cb8f03ba3132779d15f1119351e28090b48e472c743914c599de6316260fcd47183d3bde60d8c9f017e389a0b0c1611ee93bce9028fae9dbb341c0e34ed3885232e26d8c07903f90db6273836c981b30340ea8db0965f2cbc40f4df9940e39ac1d44b57878e29ea180cb5706012056400882d049e2052549cdf90751266605f8c3488a3078c0f78b9c83e32e9c68d81e9195d079622881e51832079c5e141e583e207946c8432793322684193899a9347257c1948a9284ef09dc4d1412f820204ba35bc1d50d6d0db6016836c8013075c0044cf1a15233c21dbc3d3076d3b46225920a8a6b0ce429a46b5826a1ad25acc18b16b11f1e1558fb30f8d1e6e1558fb30f350e5e26583968ac3089c2b046b78ab21ada255c16d09551d3e1b2874f06c53b3e5cc81e91939057e0af91b704b246ea763c1f9074d0a0e0908bae81eb0a0c14080f51ed93b0e0d88bb89d8306c412344d589aa3ade3ff87b08b87096442343418c72170a149c34105260a5414b8d7e9d5b35f496f4e8580a6247a1a0c293068235e26bec5cf0ba23a9a370c65b0dc235f2735ce6b19b52afe1d48a99957e33fa15ec2bf057a18e454c4e6d812e24f26fec04322e10a3e6f78dfd051e378a735cced052a3372729d0391d6537e649c82ed110d0cb619683a8958f2b1c6fc8966891f123c65f4e2fa2d60272708c26125812cfe0ee8cc095b739ec2e58e7c8c3f3a942e58ea280b73afc30f805a90c32184236886590ca0fe41fa8ae690cb21f41f9886490c321841fc83f515b5218643983f310c12b1e24b84a1158d268e3c0802488bf117c21d8b3e88bf268c22f4df9892a258242fccb7005e30d203bc85f00ee276a56bc1b315ad37ae1488dea8b6b16d471048d5812e235268ec0e91a391de681087789be7172c37c4de79c22050c6b648c5918a0ea2184c3091b05374e03c8a2714cf084c5eb47798ef2299a6bec639168115be2b782911a2d347617e912724e1345e850819099e30aac875866a80f701ec0294b3d83f2014a569c3170169265646487d104b222aa3eecb3d132a276c12c88128c9f193c928427d862609f45eb44bd897a21ac1fa8ad28c8b1914447446188de1182234c4690fb90c2e123830b0491296e5588a5a811b430c04641658826059253dca7b218509168648fd7048a345a64dc34905e6475410044138626104c5eb44678626119c5ebc4d5048d2f166cf8e2503ba2fa25dfc1d703de2f5a4c3c1ef03c62f1237ac2f30de9113e4c389a6885f07bc0f18bbe86db10bc1b642db88ae113c0778f5a811f262c04782da915b198c4564c8d9f7a12e23bcced70ef1320e0168b9c8f7706240da82430f75316e22c838e97f3080417b90ac90e3298c4388a48862f00f42f1912701d60c5a296c52d0b592436191890c8ecf33446878d1b174e1d9c6614a9194922a44194895c97130adc17e457f808642ec284442d808614fa097c12f016a15fc2164b75836208025b3d0191eb603a41624765838e0bdc0e142cf829e0b3c17e4165848e058c0b28b7484f71d9413d49838aa209223c2cb510745191e6c5831e8a13092418982470c86190426a80ed0c8d13f68e98d671c4a07a45f444998aa213543d843f19ad638a40f48bea84f70c4c123816504f613521f1c38907c50cb64c18de6816b02d43c284fd0931016e5a881bf0a12016c1f840b589fa0cb43c240b1816202d25a0c5c308c529f653e8dba918b11a423788c48f6b1ed41624977927a125c53046e78bde1b9a473c01d21f5126e24e849b123915fe88a858306320c5c2bf91c8819b025c066464591ce25da018c031188d170e31f86430c8a170a59cc99912160c944cd4b1f8b9e17446534afda1d63ab255fcd1d051633c2558cb67018603145ca4a5b98ba38140608be2941b0d2c62a871691f323e418382e11185279e58f88289373309c0608ce4934b08dc3594997878a2fe216dd2b905b61fba4c7cd7d1725024e0b2809292e70a3c67744c5898a3caa44fd24b0139225e4ac80de85af0b5c3e6457b931e26e22a4c57b083502ce2a480b285af227c12a889681bf037c16b4955a13a064a106c20d141a397a47ece6b0b9639b245bc3cb1ccd0b5e16b89968bfb22dc66d452f862a14bc2fe48e788da25ca168c2d11c5d1d463a88d0091c3155c25d48bb8a0642f23ccc5c1057d1d4621b8d0c818f031c1d2470180ca))))) (q (q (q (ReplayFast.packedGroup 6 0x185a2dcc5b90bc118ae33185e112e2321209dc0a302520eac09d86910e161cbc1f0862b0e712cce2509294965b05ac0b6816f0fad2ca617e8b7506052c0614e82fa9217242c4df89a1065e24723b7c18920ca430c5c1468f8e8e2d622edc173065e1a3c59a45a58b46177a07dc0fb165a34a207dcb29187a03ec5db807b0b4903ee6768b29187a03ec2d2cd4107821c5469d40fb9a8235345948c3d00c60e9403192290ede1564271804103de2ccc28e8d0d053a1e6c1e083d31a76352c2d28f871f5e32fc21080fa8b4b15640f78b3300c60a743cd92290ede138c1c0843b01f611cc65f40fb9602169479380fa809b01342ed4b2d879e3502034c1e900d12ca61ea8d40868b0724029415389d200ac0ee804b068a054c8904b018056350466681dd0a0603ac67641538d520fe40a94af78512019a272c73f09c925ae1b1896b06c925ee6f28e0b051637ba401c74720320bcc4bd8e328bdb0a544a4454d8a9a17b2227c44f10050a3e1478287052a019a479c9631c221fba3dac07b03f9087e862821e8e4307743909060858b1ed4162809b01b1058e1a5815902c637f2070c0ab01c11d0622388f2899b13345de8d7b1aea1d046a844cd899a050c5fb87531b512a7e14e8302916f0a7410348a1805e219e0e883d08e77002c737467f953e22dc63f42b78c7e18e468382b68cef405439d45339eb2467457b4093812614cc161451d8242174428e45db83c23bd22d2c0b90f82012477a43c387e62282033c5a51ae6176c6d38e4b1ca20744281806717ea00ac1e140678b4a35cc33b802f18ea00cc71d80670bb6369c728850303a213a472585570a321d0c336839f1c7e449458046778bb6369c72885030b4a35cc0e883c31c95019e03d8066878737b4075c3c321bd019e05c85db1b4e394428185a51ae607442748b4f17ea00ac02580670cee19fc764874d2076146c2c882a30b9238c407582fe8bb7219c05c8ded0bb6392c0618c7507822c0638a8e4290cf176c2d28d731bda39440f18b4f0ac62c045948bf5040e3ba44338345053a1abc35586a91c7e012433e86c90cde143c0358e4b0aba33f413284bb08da08d443981c715fe3b7a594cb010ac639446f6807b03f2392c71885df0aba174443e4b018ac616946b98ded1ca2078c5808bf500f62d944074b018b4a35cc6f68e5103c63ba443386ab1c7e1b245a88e4b046a1574132466989d207a45968ee88b4b16941138b008b4b39442d285db965238ea2d2cb611c62068c63a8ded0ab219a471a835304462efc6ac8f910bb60c642e883a90b4a2b325dfc4fb16c238c43348e351bda0d4c67e8fb11c9e18743028aca8cd319a41b1887b06ca056c31c82c1236d2d962ae8e4a96c328bc5fa8e5109c62ca471d8f51228207246f68da70ab2140c02586b3221e08dc3a58dd10cfa088c8688c7496530f3c7254b01834631d2520c47d220928be0fd8052933707ec14e490b92160cd4199899a9217242c198890e93e72efc6e5498183ea0c0a4b9c9731a1908e65dc8b51047125b651d8fb51499255651782d3117917b62f68fbe91f323e44aa8db71b7125561d482ed14910dde31c837691ff05d406448e7878a35da46cc4ef12a9225e59484f916c1122e2458d250792347a449ccf7078a33ca43bc1c91d09213e4b685d10b9e365a038c5df00e11ea626584c711ce43ca3b8ced319611a1e77f906520590e463d483908acb0eac340870b0ee10f361d5877087230e441e6856507dd033e37986870dd2466c06747a9872218ec646477b9fb2014c06e40e180a603821a4c34920b616ac075420f8a4a083a3b3c89705d51afe72d8e608b2b13cc68b450589e60644356873f0b2a420c2b68e4480a31414028455f84d64574894855e87630ec44c544b58946102458084b50c7e477233cc64905663f5a325c33f09521c5c76b8c888c8f33ac0f48ba0856f0adc0e0413b82da04ea1c3cc0d03de075c5e6429d978e03ae07580dc849b05e41c3412b8c920adc92440eb81d604ac01e85e3164a449c07783a5053a07d4126429d8ede0804115850f053a0bf45ba8edf0f5239643bd424d9e863de417e863916cd03ae09581010bc61d1c07780eb01d2089c323833722b60d840bb91611e420bcc100829d187e3d34126844916c9191e77781010bc603ac11281791ef20e1c31b924e882f105c254412b8256037214ec76f02ee3c8464d412b9fe604ac33c812b04020a745e38788863f42b41d2429d82560a74136807504021dbc7a1831f16ea06dc3e081110ede12347bc863706360e9c32584c91cb90c7e5e382fc853b1dbc112864705e60cfc14e831e8c8f04ac32386799e421bd41d246478c8e0cfa283c507109d192e21d8fae882b19041128fc2869b1564132412f8b764552095ce011e861dbc0978e0101ba088c6ff834d016a337406e8e0104461dbc095834d863a0a7631b8f788257380447880dd007e06140fa812f044637fc8c592290ede02540c682c71f6605e45e38f7901c2458448282fd0c9618e424683a513ea1afc24884a3081a09a41a6812b02e60d643798699053a27ac4a0887714810a760b983590dde1b4c20a829d1302162c4bf412b9f66224c46488ff11b204ac80b434d9f660d32097ce011e86380406e81f5039227cc30e80b904463e1c09787670cf127ce70080dd03ea3fcc11184a91f0e) (q (ReplayFast.packedGroup 6 0x36d423b82bb037206dc74184df04ee14a2075c3c7036e17ca037cb691f5900a671b83211cbe0d4c14385630086293c401830d236d002668d8d1500120f4c68c40099a2a00241ea8c2c80133454004802903e2155c5d38caf02a6343c84f80fb0b961a7c25d402982a6343c1cf8d1502a6343c01d8009195e01bc688802921c607240e88f89198500a6280836f02a6343c3a1802919a20f5435283c107a630b46898d19213e0dec4fc80fa80531d0c3368009195e00a40f18cdc805314040048caf19ba03ac1e0823b000d002668d8d1502a6343c27d80291f8200a40fd8cff19ba06cc66181d70ac6156427181531a1e13ec023826d23261d0c3a686bd1d921b2c00483c119a2344c0488531160a01bc1118c2d0186099c42082c9106900a666e81b3198615642718ba7018a26945ae8cd100520a9a0d9ccdd0ab201bc31f8ba703de031436781f5036518fe0a98d0f03ee3d4228ec5cb01f50dce8c9874306631af47648008854f088c616423b87ba3b5c689406f80de343c0a9c3cf1a2901be68d806f1a260f0468a406f80de30b41ea8d1480df026404d8d1507a6346403783b91e4a13242518fae80df34541e98153015a346404c806f1fa106ce28e8cfe80df42ac84f826d00a6035c03781f9251e2dac2ef8abe82a706cc6618cdd0172054c35b8caf044633420d9c07b174d06862e583d081d3011489340ab86a2068405582e912160bb41d482d306620d4c163807b040e03a42fe40ab86a202aa0d0c8cd0666221a055c0ab1f6614dc93040ab9f66498405a8321128a06840b781b30eda1bcc37586e90d8202ac92d8373222a082411d82a686e729c441f82a794be091e03d8fd0815702ac8b682110cee02bc1238a7106e6267c157900714bd06ce7d99261016a09744f5890b0156084476041a19f66498405a832104da068412e89eb121602ac10887b1048e06cc32080251aba0c720d0c331119a042c4a2816f1f66498405a83210eda1bbc36d81a10156084433b824704d2067c15341a1928a05bc7d992610eda1bac36086f30dd202d4190925b03423f5452f823b107e082488a8a7083430cc448582fb00a606845f0819d0f550cc6198863f14620ccc51c463f866a0cbc53f4331928e24d4198894a84fb084413e45f38432085c582450d8676366a20ccab90a6e2ad218fcca90ab232f200cc497003108a62818720825b42ac020889e804b09b410880af063a08a40968199004a0b160d98bd681ab237c105823281530574054803f01aa427c25940d596d241ea054d0ab01aa0a747a883a6814f42ac0c2803f13ea03b406a80a702ba02a418f829d1d9a089c263878306c60bec54f85bd05890d8e2f98f3905fe18e4162431f81523eb436f8b68815302ac0c2803f13ea03b405480d5015a029c0ae822706c60c7c1028ecd0ece3d44264841904190c7e2868e33063d143685586390c7e14349248ee3248d0a3e147897a970712fc1d345238a462fca5bcc4fb1d5d2cb65968c791de52d962e588a0969f0ca44234b318c12183c68343eb9b26306c7538e950ab219a2058c0b107d52c6e2bc874095a708847a14a138882483249bc44d0b5521be83d801720511ea605f804b0b9647f47b881dc8e3b3ecc45246cf8ac6203a0eec1dd0df1133e01f8f2501163f4404e441f942626fc128885c880b3a641e58c9e84e3168449b40e99eb64064074827087f7140487a88cf0e8600048cb40e581ca0e2e66f83cf19c9039627d8ca901ca07240f4838580a62e82072c38509ee03ec1fd8ce50b96133c26483d30aae0f541e08ce90976309c67187432146022c785871d19ce009423a842b01ca0e2a1fdc38109ee03ec264801b07f633841ca8ce507720f0467143fb803a01242e584cb09c2140400590f519ce1d0c7b9866d18b509ce0fb805283cb0eec1ea81e50dbe34fa0f2c3bb07aa0f6c3188ea71a7e01141fd80631d463ec422484fb0842364474f842b04e613ac1ea91131dca07240f2886f05221ea40d142738d4e1ab438e873f0a7e068c1398eeb12450fee749839f18310eee1be83bb1d8a2b4c65283d319390dee210843b1f5e005400b837a877730ec1dd8c93008a1b7c64e83d3194a11247d88631084214fc6398ca1098e329c5b2842b083e2c6c8a883a50d9e314c39282a300ae071435881c916610eee64e83d3194a18c436f8ca7008a11245b28fb10842328429f8c7301ce15b4264839f173600ac2158197080a11d41fd83ba832f13bc39286b1032d040e07680450205107e22c845b1942110c20f84cb10c518c631883c507962d346478b4f001e30ea5b2c2910a7e31ca5a6c631078a0f0474580c78c620f045a780c7089234fa063c63107822d3c84f8b4d09de34fc49080c7183201ec57e40c796f206340318afd01721d4c45b80c71b8d2d8646f809c969b2d345a7c63107920f047514b4d8c620f041e28e8b0c620f046c884fb1f6234fa59ac8f521f92b4e7d88c3a910310ac44047bb86a622fa318ce9707820f4c74d8631001e34e21cbc4d7072d1e0e0708faa881b005c206473985ee014a19cc3390f051afe1be86be826304c46d546f586fa2cea269c1c509a6061c2638eb7037d0b3e8a682ce8d230c8456946178dea081a1a7c34f0f7513765fc820686970d2c5a6439789ba0e5a26ac13509a915be279856e848b432c12245e18b42) (ReplayFast.packedGroup 6 0xe9a256c1d90999122630a8611096111fe58a8c3688e3225444682e1110d070e68381c2887f3ecc15587be880f12fc00b90d8823708d400887fe805b00b408d4401805a1a7205dc02d01750e1e308860b08110b2e10382010d4a2e2210fcca90066337a0eeccdd091232a20e7ccdf078a338a0cbc241043d03ce58482af0595029e17c820680db156464e402d80da03cc053802d00d9029e0368797007a065c0538744832f199c21486a30f4100f61be83a6805b00b40cb803d2111062e01581ce82c708844cf40bd896a18e405e40eba23e15e4384818b09f23eb4021915302c63d0417b80eb20bd065e46d873c817b18dc05e40f3805a1b7c3cf40d789ce0dfa016c06d11b61cf401681dd0c4a10ac4908666805b077446d873d0c4a00b43cf80d70cce248c200871f0e0a1c9435880411f0e1d143cb867100da13641cf853f0f3a42fc3be40d7805a1e7c0ee88db0e7a1e5c21d8625095e12b406b8acf047e101a06bc43b1dc20e4420d8f73113e11fc07981790ad100b60ee862511b61cf4016874501ae199c1e2868308fa428c26b843f00d9035e0198401032e01b41488eef0ef900b60ee88db0e7a189406b879d005a0e1c2788666870f0f14341847d099d035e03680a791b61cf401f92cf014e035c29e41dd8f2207741eb879e83bb1e4445b86250c02236c39e81dd1f0e25120eec3810f2e07741cf863309b107763ce87970c0212b41d285cb125211c43a2872b0e5206143a4875b03ba44bc3b083c90f1615ac0e486830e2a088c1c38b50928b1e5c3a28633125213641cf879c9253172c25681e908e21cac39487490eb61d8226dc0ef09b5236e1ec879f07b61e4446d8923889201b246dc10100d922de21a86249167138c0db90c0915f07840c9489fa1d63dca41fc601086a248a40ecd7907aa3102405c3d91ae9106e82c841a8c5310a46a240758fde2d3c416405f915e017c11a80748a8f207441f88b30a8e227c4c6880b00a601940db810113c62ed464b81e3174a18a45ce489f8a8e197c44f85631545151e4598547116e282416f89e2916f151c44f898d192e278a44fd219107d151e2a38f2d1411151e41f865f103a22cc0b8889f06aa1bcc2a388b711a312447d248b79252197c36e881c8a8f20fc32f881d07f20fd450e85471429227e4f1832f125120fe2b188b31e5a282450e8a1f0cbe207417683f9019e11b450a839114351ec62c580fa8ecf045c0db465f80ea3ecc50e8ff30a6e288203ac0750a5b014c79943498692234416488c28a2701ec14e434985be0b4c519407594de2f1c4598a1f1f6628740e4807507e6144a03ac8b30692287c1768fb300ea2872289c46d0f6101d603a91b31bed01d603d807517060a721a4c83f22b6144c1a488b70b5601ec3b345138202227c4c681b7116e0d2443b82ff055e287c7d98a1d0a26278c41f916522b616aa1a4c8db113e22dc50f8fb3143a20fc289898d00f647cc1b58fb306921ba432f84f90a59236e44f89e3116e287c7d98a1d107e456c2d58a210b1638ac2ad91a2916f227c41f866502ee3c5c1b489f1113e24a444f89e3060e05ac41f915b066e288459989fc913f20fc03d8f2089173c6c8a3848a912f298c8968af2907f28245e3810114de2adc47c8fb3156a26dc18185131a15200e03d8f328f631ec41c889c114de28523d8c9c914de286a188c3110cf119ce65680fb052233ba10ec2af0439046e08d86728f4f42ac5804783a15645c23b3d0ab116d1c868558a9e8d8742ac36146eba156225a374d0ab133514ce8558532853b42ac14e4679a15619e2095d0ab025514b6855852c8a5742ac2954485a15612122a4d0ab0a911b2e8558c54876b42ac1da45f7a15617da360d0ab16fd1aee8558b848d4b42ac5bd469fa1563ad233bd0ab0d7519268558fd68c7f42ac8b145f3a15645fa2b4d0ab22c114f68558568881342ac32440bd817a10244ff45298b1a03ea26ac28919e511de14b80fa882f0ca400440f581ea3e52067c17504c214f405180cf0f4d0e1e3ff8fc286df2d4c72042b5a202145a00ac015003e0ad215dc01505750d8e1769286862f07d40cd819904f90aee00f8a66856b2b5c46d42a784d21c0a143c40d082e118a13bcbe507ae2faa11dd1ed176908de92d89e081cb039467541f1851e0ea20eac43701f506de0e48053036707c41ec81b3046e06cc0f881b7084a04045da41b383e206dc21281b303de07540808cca83e306cc15a81c903e207bc0ea8f511b7507c60d982b5039207c40eb8f51179d07c615a81c91ea2304a0dbc1b3056a07240db81f1070e08dc5cd8bb51f5a27cc111901917c62f7211bc1b303e20e1c15a8185039207b40eb89df171a2e7c967901904463ecc04c83630ab20c5c92c41f183660ad40f881d7044e2e320f8c2b5044e2e6a0dbc1b303de075456c41b3856a07240d98f511eae0f3c5e241b397da0ad40e481b317de41ec01f81b7171d06ce2c381b3167d06de7a883d917c906ce0e482b517da3d445f28f0f03660f645c741b38446089c80c8bd882a7062467d406fa15a3b7c7cf40299c1e01bc0a982211cea155401441539cbe37642aa80291cea089c64583a7228a3a2c0d58db480533eb402184f9064209b40378e5f00520d4c2bc911d0e1203b459088031d1203ac6ec84d5222a42047438563215609b45078ac3046e))) (q (q (ReplayFast.packedGroup 6 0xc60188d82816349f415580b0804f46342a5854f01fd001e35f85231d56001c1cf885f0b920ee41e08fa506f632d2003c007018a00bc35f85231d56000401385c9073e30c42ef8c3b0a02079c274851b0e8619b41c7845b087230da003c6bf0a463aac00085c9000e0e7c42f83b9005e30dc61d8c3102ce116c08343b9800232f465c8cb308b6138c083c5570a022c8c1c740079d561afc291839f0d7e148c7558545020e362c00385bb0771001e35f85231d5615140838d8b000e0ee63318408800f3aac03d80271d561afc29185450c7216d4365885f003e1ce40838eff0a8617247d78007096210841f4878e800f1afc29180271f5e1324270885f19ea45942808557078214543a1866d000e0f741dc8cb5005e30ca2dac6bf0a4610ec7d241078d4a1754220810f073e17bc08386e68a8b1afc2918027087246322a1c6bf0a4641c42a185451f660aac013918d09ee2d0a2a2c54520e1148e72d8cb08a2316f4570442d9772148c82743ef80163182152c5e70eea2962118c127204d063e0798cc08207040c7bb80d580f60352081c4c70206177c2238fa48207131c03d8009089211340818b6b259e158c43286b91cf1040e263807b073e040c7bb82310012158c820844d0886177c5b5818f027a3acc80883ee8463040c01d84c707023b32081c009007603f4136803b073e131c1c0844d0886040c820807b01da43ac72c823082070fa405880ed136903ae8ce851080871494028403d99ca040c07584fb00863ebc08180eb09f63cc40e4842d054a367c01e8e27084a110c2248e211c4615b4897875b0cde1be4712442d807a1eda152c10301d613ec01e8e27217637dc2e785df07520a2c14a8de91c0a089c632842d08921c12075c0eb074d00f601e86df1c1d00f601e80eb820638945178df70dea3eb40e481f71b3e03ac70790f70e863b242da8001181e0a8c15287091bd116d60818a2f1bee1bd47d681f71b3e38940758e0f21ee1d2c37f8ae901ad03ae08186f51f5a07dc6cf81c9145e37dc075844d073e37a426d8e17054a16d2382c3db1c451bd60818a2f1bee1bd4713828b203237a237ace251c4e172c163894882071c1427e86f51ace389427487191c4e172c0818de91622420c3af875b0d6219bc5e590f517d20e7c70b41039c4a1c6471385cb0e0a13f437a8d6709d2040c22184491c42388c2b6912f0eb619bc87a8e170e3e0e7c5f4471f9c4a1c6471385cb0dea1c1408184491c46110c710856d225e1d7c3588ee91acd040e08187048e331b7c382c4fd0dea359c0a18e0e89fb072402984fc8deb1c147078901086610a471186f51c411c163828e27086a10ac7118e2106f624846314705884a011425f46f58bd61bd2141c2831a0916462c8883701ad1c0e08080c48d9f474458446bb8efe22fa351c5ab235203ea34ec29501f519c6345887b16da057a06cc7c101b1189e1b58ae48c0300cc64145f7816a00222aec36b146d147e51b82fd018902f625180bc89af23247618a6b0f1a16f48ce8a72898f040400444b787aa0eea240c29901f5117e58b830288a30a5c57b43c387862292213c04116c11056430836887d7109c74e842b1d490da63ec88ef07ea1f7a1a6c45f15c90ade1fc83f30fe10236820808c856b180473c41c5831a327c0178ea70ac647ac89085590d561b24202862707b63a940e28ef701ba0fac1a686cf04ce08d41038201045a0d448618b5f09ae003c69841c5993e00bc75391210d5219bc277839f21ba3a520dfc1e309d20ad20d9c8c90a6e23320bbc8a90a6e2292062cd0519b60f3c0628d00826f0aec09b40c59a0a03145d2807b07820f546818715185503162b18d05018a342c0f7855d07a60f546848c2b213e03ec2ef85cb13b221f46858d050aba01ec06e82071f660e9c0ce80fb0bbe172c113817719fe1a2c4bf832f1591067684f848c82ef161c68585df2119058e2d58f0d018f040407d405b8baa0e1c2cc859f0ffd006e0e4805300362cdc17a87030e3245e419b886e803706dc00d81c902ee016c0b1819c80b7006c0e481b700b6031c0bb833d0cca341c19b8f4d090221dc1af8f6a82ef006c0db81c91d7e016c33280531e7205dc1198715074505de0db81c91d7e014c8a140c7839206dc0e286651d7e014c0638f392152450c11940c78392014c00d81b70382267c0e28b25044208ea00dc665036605dc1b4845105ea10540e48053036e3afc62581bf003608941d182b70bee427c25b80c703c6261c1e48bc0896f07bc5a642b78bb246347e182b68367072402981b30392105422882f5096e3afc15580530746131c0e28b250475131e26384d1115a111c3384451882a07240299178882b07247a88053036e10542288b371f4d11467a8805313d2147c3818fa6882b3d4402987848477114411d41bf8d7610540df460f8c063a92207c6090c1e10221bcc40f074e0e941c083788d07241406e92290c720a1c3e040eb889a03aa338cb310e4d199e0e5813c8aef11dc65d4107820e15dc8ec4633895212da312c92d1109184635a8b048ad7375c19f456998460f2c65a44f191ce35d226cc02b175113364dc80c51331097e2c18ade84bb3844965407586421364266925904be097403a44d98d9a084411544d78422262a266cb39099a243c19489aa899b0cbc48644b59a4a0f6c61744af80f6) (ReplayFast.packedGroup 6 0xa3c1aa869d01890d562ef83a91d5a156c032846f11910a3e09b8100830b177c50383a91cd614fc147413789f6446c18d85df044204dc50383a91cd64064147413789f6446c18d82730442040c2b18223008e06141aa84050cfe04dc2988091220a396458284a30d0d10162ef869d07523ab42ad8f2d23110d5603d84fb223609cc1cf831b0bbe0884081856304463ec422183850cfe139c202852b06a909f605a827d011d0c6e18d8f868a7b3d3c19590968637111c7968fa5096212cc396863702b23d3c2da8dad06350d562df83550a7a051a2dfc3d507a632022dac33f0b6916762128ae30b3a193c32c84b08b3b10947d2859c8a9f153c4fd85c30a9e2a5a29ec3f9216514d62ef8a3714ba177c7568eb28603177c75681070751015602a8fb3060111c60ea852688d3109c11942d389b247fc8a6413982720922164c2c91272221c1698934859311a444682c9111111a616f82cd128d0fa6549847105ce0fa2200c4690fc108c64058c40829f45340a78230870b2dcc291435788d611bc43a4355896212cc31c929685d316a405a85750635096e36e835684af0c6429e42318f3228da0a8c90f04a21fba063c64f09420972050c33b20110196118806501b6031c19e836680cb298c010805b04622bcc17280db02a225d45788129039a21ac0b688f70e06019417f833d098e0ca454e853513d20ce412f8485068e0284200810d1dbe2bb2118c02100b6073443585bf11ee0404032838482a318cc06dc1cd156a008402d815111ed00860108ab501b64b6457a40db84ae008490c8ab48043036c010823104af17fc063c8970b56031a118c02115e619540e6886b12ea2bd4531832f098e0cec31a8a9c804308c457a870311ee25d417b8a6302022a14197802100120cec54e423191ee25d40e6886b0b2e298a06dc0db11ed07361188aed11ee2f1c0e6423180f61f1c0bc848d1ef23fcc34140db85be298a056c0ad02f21b0c3c1803701b505464ba886b012e0ba4435825b02ea054434286f106aa0cbc531415190d6096c03288ff02a2095c5314021824e0b7c0b7832f021609ac01083590c42188c37282308b7f006c02f45b5816a040a13cc27919290fc660f83f08b3b17fc3514591866a0022243c19f036d117e27c8472854f068c638405b80b60a9c4dd405b80b622944ce848708be203a0bdc487101e229402d899d02f626ec22fc597123105ee0bd8f170b224794452405b854e16444ed8101114a272c4dd899d05be031418182fb0b3a1e6c19d846b13a22bbc08c845f00b646322cec2a7137624642c8899d065e131a153c2a71231164648c872d13b62674243880f054e26ec2cb88a4854f3d0c452833d0b22267419b89b113b605ec243880f02da3dac24892e120660a9c4d34591933a276c0828163028a11b44ea80bd13a1121e38e8487137616444ed891902d616745e3902f1e8604144d88321054a26722cec487238626ea2c8c48722b626ea243c48d123216444e5835100a62f1c7e884a70946121c4e189db13aa47043b985a68b231c745e3846f02090976479825d0f71153e75c8a0104aa212a1c7c38f114d152e18c853e8a8f0fe496245459b26071401e452d844e3d0a295c05303f60daa205ca5d042618421a0c07b0e4104d65b88cfe80470d043708023081604d2273c5870b9e17b2168c2f712e1041e16881071d9505a633980fb052e05a21c3c4e71531004611a80110b3a0e1a24dcfd11381125624d8543092214ac48e84950a5a245a295c49b0a86128424b852b13ad126e2a1849b122612844e7452b892214ac296c8831f4a14b2295c5430922128445484750a5611b47d281048a8719747dc42ed85da033a296c4750a5a11b4082452d922a02f448b452b93ae02f44e9429d853a3bb4181452396aa441228dc5cb0532165228ac4a70bc108c6194823084bf10f412f40cf87e6033a162c013058904ee1fa813a89cf1a744b943978b7e0e5a270c6bf0a45059e2fc8166880f110420344db805622ba26cc489229900ce01984d886c705cc1b1440d89ee284a011c0230819111622284da890b197c2a34017802e347221ccfc31c5d0a2e0c286ea8277125c09d425785be176a0c4c1890a55091e5a58b2e826b04d4589420d831212120b4c28b195504160b489dd020a05ec7b0853713b105a696c81058ac627644de810504ae264c2968a9a820b158c082891b137a1f244de891b02de05a42b189d90cae0d6c3798ff310221b7424e872d139905a62b189d907f20fcc4088247138904164ec853713b9022659283190d1d010e021807f80f633c2021cb4d00f6010c03f92cf039d01fe03f807b0416022402184e900a6072408281f913ee05a43a1874d06621ac482a8dd882d315648c989f6820b010c106407f80f6010c9678168808701ec02183c1073e082c04484e900a6072403f81f9007a36fc96788b30e861d3476486b10326000466b9119199101fe10587470189010e1cf80350086022403d809c808701ec029820b00fe010c0e48e671bba3a440fc8525007a01446e04043841601fc02981c9020a07e49678cd51a56331c0218ce2820b43ac01a83d3018a0414734442189ce16420b8c17502e223921f4c89505be25921dcc805135609844d8438f8a62294218cc037008a0e9a0b3c2190631041e22882d0806300c4019802f1915)) (q (ReplayFast.packedGroup 6 0xbc84f84490206306c5fd8283052a1eea017c07b009201845e18f8700d6020c60b8495005e02ac229408380520df4257406b8ef6012404d806a80c31dec04d804900c201ae03d806b000a1ef44908bae80d701ec57d8bae80c301ec0248baf00f601243bd8c1500d6020c014802100c1020e60d818d0862429c5d78eef1c9901ae0c6803d00f6474c03d8049182a2c9c00286df175d0186603811f00c1012e113809901363c0c0548a8a809301ec1d380ab009200bc0c5803d06fa00a403d8fb30172144c2ef8283120601ac33d86c91192099c1708d04805f0df4014877b0dbe0084028804b0a26020c345802f04461a420c5d19f007902ae0ce877a80970df401486df00420144289804b0d1600bc14980ab14a50126401877b0132026c024837d00523ecc02d8f51196e1b7c0288eed01060dbc01e404986fa00a403d80b909de1d4c77a80491c7a33245ac86df00a236946e48dc70b9615ba0c3c33f0bed060692a823682f70cec5b141558a6e2b320a3cc4907b23612099c43501f5040e2898f5081d309bc53b4083800a0084025c00f0c3900be0178e550096020c0818c070242241c2e789371cf9012e041802f1caa158c6c491ff231100be73d8103180e00bc73d84e30206301c27d90bb007a36246d781470096464c6ea874b044619f46438a5b23f900be6bf802f007902b62718ed511b100be01584e311e2136c01788d88107020c13881008107020c6bf8103180e172473d802b119e13046c488d881071b7c08185df221a3d44374803d1b124b3c558887e80a3020c00280210dbe014415a8e7c8107001401084491f0e09b42ff8233089201147d884c909522bf47bc80ad12421dac31b8f1b0265018660d8c19182a15b428d40518c0a183a017c6a9098219bc8874021800a00a401086df005e3ab401785c922822cf4080844d053a4b3c1d285450712172c0f2402f805e0e94017805122822bfc080844d001e03a4030829d0ac600f404191c316523aca030c04501fa1d1c28780611606003c57f818711ea1d947cf8379061d0146017815500a2041443184fb040d05560aa8443089211347d284b10966041431c863702b605740748585058242b41c0875c82ab00bc1d240839d4a020c6c74081840e0412017cb3d005d014636f85de805f04dc36f8b1d0601008601480050042371c36f8dc90b962bfc6e1842b15fe370c2b68dc7001e371401e912f0ab22d12010c05100422bfc0178d8d0ada10ac04085cb09c6140c01e91990a2e003c3a48d8f0e7e44ba017c08100a2172c2718045007a15642818517037e1d0c3a68001005e3b24358911903220a448938dcf044a31c2041c3eb1c8e0a4428240518102008436f8d93007a158c2a2855900a2016a040c6df1d4e00846c88081044a32745e486ad0e7e020c724883f001e3a8a041cd911d4e32740178bc90d5a1cfc57f8e9f085615b4041854b08920f6c30f40838f5e44bc7248ea30892152a040c03d1b2208b46ef917d00a23a9c279808100a63064025802b0316055435380831d923a5c0d4871505463bb43d340819d4e39c42ef8ead160d01460ff834d0401008636f82211ea2089c57f803d0ac600840bd83bb1bbe0204292805103c905ee01e8137028e378462b87a917b5051e2ac84e306e500866e38dc91b8631442ac842b07b600842248dc4823f0e4c6034029800a44c427e40058ac600f42aa80291d16047c645800509c63a2a002c005039208d401e81471b0605ec72f81810442376416a81ab017e36d40fb8c108303397c01e8e7506a6119c527871110f646da0a3c1c9046a100c8ca86ab0d520d44364866f04ca464c28c84bb017e36d427f85c9182206c47be81471cbd047e745803d00521554002811f058e138c11a817b06a900161d0803d000a016c0f78c1082f707ec0fa8c110d6636d208fc03d0052155472f811f044e088c73a874f06a6119c527411f9a42360c01e8e8b1cbe07b4014811f052e0a247468e370af23af42aa91e902f5047e18c8d83007a3a2c72f81ed005218b435386bd030212bc04e40299a4200a408f88df046612bc7f3411f863600a46c183a1095e00f408f850b14a208b428390c31bae0c5471b898b05120c246908e5f0d4a3b4208fc029065a047c16383559d8e360c0218200823f0c6c0148d83007a12bc72f898b0512047c690431b80520cb41d08617063607e41b5431b865a0d4401e855503923a2c6da831b1bb23d0c4bc822514a100a601e8555065a0724745802906a20dac0fa8db506362b4c6ec431b94860cc43624029865a00f42aa8e8b095e262c0148e75044e08846458dd90636397c1aa8c11017e216416f90da863707ec0fa8c11063636d2014c32d007a12bc4c584671cbe07ec0fa8db51a42304401e85551d1612bc967802919163ca474680bf19f1119e14a8e8d00523482196c3a1007a2d440db832c86ab00f43d18227044236d47458c8b035637620c0c2350426022c6ec81811d050d361638042865b155402d411f9dde38da016c11f00590c6e05f86b6851f0fd47fa41378ac63cb427d911b0636177c7c38137008e09cc029807b073e0a3c1aa834d140e1cb41968103044e3b9c202c54723110d56810846708290a3e2ef8ead007a14d47598e731cca39c4209873a830b46cc7404137863613ec88d80470442158c0818137030a) (ReplayFast.packedGroup 6 0x144f3414f80f6053a234c00508d113d60028b6082a300140a844f3800a189a275c0050b3909f6002827c835b00140d640c7800a031a011c07b004510b603d842c877300141dc402780f6009a273c00515c5109e0028426882b001420a42b7800a0ada03ac00500e90da60028368850f01ec14344e5800a2cb2096c0050259107e002841e89bf01ec5a3444f800a113a12ec00504b901de0028076812701ec04943b1800a0ec226dc0051029133e0028988899301ec3cc4247800a091a0afc00502bd130e0028ae48983001443244bd800a12f2257c0051ca512b6002864e893f00144ca420b800a082a0f9c00503e5126e00287dc859f01ec167448d80f62d02233c00510e1023e002808e888b001496742d7800a0b5a221c07b0be905fe002817e886f00143c74435800a3862218c07b0cb510860028828882f01ec2e0440b800a28d2200c005153503de00280f680b3001402c40d3800a034a07fc07b01fd0fae03d866a87a3001438a43c380f62baa1ddc0050d990e4e03d8a88871300144f74379800a2a8a1bac00513150dce00290a886df001486d436d800a3aca1adc07b15b90d5e00290ea813b001404e4355800a1f6a1a9c0050fbd0d360028818869300144184341800a20aa198c00510710cb6002882c863700144194315800a1f42187c00510190c260028800860f00143f24301800a201a178c00510950bbe002884685cf001442442e1800a1f5216cc07b09bd0b560028820858700143f342c1800a205a15fc005104d0ad6002881a85570014428429d800a1f8a14ac0050fe50a3e002886c851700144294283800a21a2138c00510e509be002885884db001441a4267800a1f32132c0050fed0936002881e846f00143e74217800a2092101c0050fd107f600287d283f7001440941ed800a20ea0efc0050fdd076e00287f883b300143f641d3800a1f2a0e6c0050fd506fe00287fa835f001443e41ab800a21020d4c0051045069600287d6833b001442a4179800a216a08ac0050fe9038600287f081bb00143fe40d9800a217205cc00510f102a6002885680f70aac002cff31e5a0014246406f8aae12da002cbc7000a01ec1a08b0d0b55001625780051ea201ec1d2807b01ba3de431d848d00f605e478f800509f627b475784a3099e3d240378204800b2d6c002817901c22d440544005978e045405c87b500f63f4408280051f6611bc1e140b981721ed45e3913f05b23de431c921d01b102e63bd913f022a3ecc03d820300b646cc0ce8095049a02e424684a3095a1eb422485fc833b3ecc0328115000a01ec1f981fd0935045603d81d881b301ec15f82c3022a03c406c4195a54a283a0c8c05b0a6e268206dc3ad01b6033c85c88ea82ff159c1ab817e83172e041ed8d7082ff10043ed417d84ba105c2a740ab818a02ac07d416f8ac64622090c56300b5047e603811f079e300a08fcc0707a60f546058b95213e301c04c83cf1806155c1e983c1181630141bd808b181200247f384491f660732081cfb305560dd203ec03500f9035e24f81408157330467581db19b102a603d83a481370d241838a79059a292204cc009013239ec1e9800f1cfd026673b83cf1cf501b617580df1eb247c2028c4f709b100c604c81c900a200c4623837d02862c9c21b8f150a16326464f85eb186900c6028837d00620e9a030ced9051500c664e809903ee314428181fb18fe00e40e4803d00a20df42e88f690e86158c018806d0662018462b4031813207ec63f81f7007a00c42b1806d231246dc481876902923d3c5b74099807a3274028837d015207bc5c38b988063327404d846f0062172c2e88c9f18fe02647d68c34813301440fd81f51732327401e836d18a100c604d805106fa311c01884f5013231fc17782e7032a1abc37f846f02fd026662380ab0392035c04c8c9e81af02ac028837d0062311c04d85c9193a08cc08181f9007a31440d2850b0d5e482c37f842501ad040e055805106fa3b1c10040ab988e014c76780a9807a158c036805a813701441be809b193e02a463f83a70a7201441be8031188e327459e81b707a23142054c09b193e01441be8c350152111464c803d0852158c285806d08960192054c09b193e0144623803d03be050c0908b99186a00dc02884292112326204dc09b18fe02a4623829700a200f40ef817d193902a604d8c7f02422e6402884370b0e09cc628803d03a632742ef850321ee10843a180011d92484c0d7409b813607240298b99193a07bc01e409b8132311c04d8a2f1731026e028837d00c60e9a04cc051086e050a028cc3519161b7c0288c8b005200846438c9f09d6026463f85cf052a02a409b8b990242026c2c9875f0cea0bc41a9803c813715b404d40a98042321c04c8c7f052a173c0288029188e165426190b5193902660288c8b005200842758c870132311c14c81910d5a1cfc440809b95fe326204cc0510052322c27d90bb193a314457f8df319321d242b6842b09c9020e04b828e80d705bc192835a80c3088c1108a5118fe21ec04885110435012e706822d042e439a024c199033606c4205402f865202ea006c42b01f5001603d877b009201845e182270446301c5ed806b182a00bc00287bd001a306c84a8bae801b10c40068bf120322eba017c07b00921dec0308bc3044e301c025803d1f0e)))) (q (q (q (ReplayFast.packedGroup 6 0xb64290820d1f1616842e4821504320a040a2887b01be03a40e3805715a202d408340e98b9216842d1859b1f16083416c8521042a0864140814510f6037c0ff8205044604dc1df40df80a607040db80df1bc637ec5f08d991bea37bc0c184e30a060dc419380e9045105162d1859b05b208342d0822504420dac58c408382da020a09ec01d0589046600d8400822f04f4015411382260a1a08ac04716f900661f98018821b171c21641079c060f2c62e40ff8a6e2392075c375095a162c1b640dd8bbe281c0f840bb81d603fa04fcb1f16ed01d6083854b0731015621084fd05be0b340f6402fa33e04b4675402b80563d0c2b183ba805700ac017898500aa00bc12c812080ab00bc0158308805f00ac00d8055066e0ea40178251062a027c236831a805f00ac02a801b075222ac236802f13c9015602a802b9e5a00aa017c33702320bfc3b3402b805600bc00d83030ece006c505402f8056006c03a80bb042e0b9406e82bf0c9a00bc19b82b5245e1bbc36d8763021a045416085b31aae075c0db82ad022e091a08ac01b042e0b9415f82b50c9a48bc377810d0da608dc236829f05c6091a086c01b060500be15f8321005d0376015801b25b20cec06e83030036085c11c824d08da08da06ec21705ca4b6415a8655245e1bbc36d833b069a0b042d9826b090e0aa205dc02b049e02ec06e81a525b20a7206ec02b00362a0c12780bb01ba4b64181872d0e050376796841e817700ac127801b01763cb40bc40bb8056093c03a8321017603740b5846d048e0cdc17384a105490376015824f1e5a05f205dc02b017605f419b82e1029604640fe40bb80560b9403a801b028a02ec19b83030e0602f405440bb8bfe006c19f809f97be0daa03ac02b0586093c0a883370586093c0a892d901ba006c0df81d9029607340e9846d02320452017c34d0bce049c11b864d0b16051430382d508da121405e824c805700ac7968909121e0954183402b805e0dac00d8105005600bc16b82eb08da031404f831900ea1d1c8348430805f006c0178302813f15ec187402f80360bfc163832125b20cdc01788a903f626cc05d810d0232274a017c33725b2006c082802f113a051423689af02c602f44d6402f803604140178321092a0a92017c16b02da099a015c01b020a0c841dd833d066e126c26d81f302d6470c152401b8ac600ac1dd836b0ac600ac1dd8435003608ec16382f5089e00bc2c3809f06420cf419b849b0abe136a04fc56300563d0c1dd402f8ac600ac1dd817b1e86158c01583bb02020c6407e8a17003607cc17a844f02160b1c11d816b086a0d7c19b825709b6027c135802f024e055c187417b8ac600ac1dd801b03e60bd4227823b086a05ec19e83370936333c26d417b8ac600ac1dd8435003608ec2c8800909360ca40bd84da8477158c01583bb0036016c4848259060d01d618c92428057014c1d3827704f20bd47a885630b7a01d402f90370eb200ac213407580ea09dc13c87391ea21094080823a80eb01d413b827905ea3d443ac8f51034301ec21340758ac6016c13b827905ea034c02c8f51058e1b8c03a84e503420ee40938543206a1a4c3769289060200bc1fc811d23550ac6561896304de12ac555427f87e60aaa13ccf2d05f609de2ef8f5904f2168c13b42798e0609e44b880de84f309e43328f1302ba46741958a8c84f33d6402985df074613dc13bd19d0cc625c41d98bd5042a0f0a120c27f0502007488441a1860e0984487417d834a0944458413185760c4c1cb81991b6102b60f48ee91ff602b2096c557007904ae120875c81ab01ec06a40338c0200cc6584123976601a469740f795220022002c00506e9010603d81ad0082109c8a582ba81b70a3467940b381b605fa03dc07b088a00ac1e88ce3078200f204ac5c9097501ee0158445071500ae015803500f5021625683750f620db2015c09d011600ac2228227058e483c02183a680f70e9c015cf2d06ae089c01581ad00f616c400a82250c86021415d81f9165102160208499228e176203dc563035a021c02083d100561114113822506ae0dcc04a825d010a0bdc1b7838902162d3403d84eb06f202cc0638af90bc102ce1638cbb0086156426e8bb30cd234ba03dc4e506420b1c24887c3028246346c586950d1a048c031820100f6184c0954085810a158c1b6802b027a11141138357016612b43d8837481670cec32e83750c7e14748b240858ac6451c220909f096612c40ad82b9098501ee19f813104f243ca015c07b00a6089c0158445047501ee2b1808507ae00ac0be822500f60cf43068613077619dc211812f060501ee02d8053088a089c1ab80b306be0cdc03d827f056204b41d340b3805614dc03b408582fa427c042402b8056021602983a680570f2413b817d00a61114112835706e606b402087c3010a0f5c0598ba101f63304675802b034102ce2698b51133e02cc02d80f700790f5e02983a48793089c2228ca884ef11141138ca9088a014c323417d80a61114113817d079209dc1e883d717ce07a431843d7913235aa13bc3f104ee0f5c6b0427784ee07a467543c9892a1114674817d82fa014c11383a700a60fc41e8863103231564090417d80a6089c24a83d7079210bc1e8863103de078c5e0407b83221b3c02d4005800a05f2024c07b00911016002840489fb) (ReplayFast.packedGroup 6 0x49e2b18445044e088c02f861900b6044c08dcf4309cd044e083824903ea06c4084ca370189041e18581f50e9d017e222852d0ac6046402f852901a5040e2b180f5811e0022070c28d00cd030660e80c1194501862f9806100b6454a064c6250c6207a40e88bd1078a2f3a05bc2211c59013e045809c808700a40548b871be100a60548137015200a402180b707a200ec02787c30b7d02de33f83d3078239a484f88fc809f0f5404f40438152014c05483c1016e013c1ea804318f9013e1e880e1039202a401d839f0ac63cb407a81af09822b241fa8171208228a41b684b711c20f543a18c7b0cda0e3437b835d009e032207ac5df0f863e92070c5570ab637ea05bc3c11aee0f4440e4029805239c46bc84e3018a00841cf8e650a0202dc1fd90b508b2116c14990cd1cdd02de36f8eac8153031405b8bf701c22ef427d84451f6202a2070c18d123e02dc5fb80e10dbe0312070cbff031a30042ef85cb01010336103891f024102de05b80c50816265a05bc37d131d02a65c983db17f9029663b83db1cad01ae00985de805b00b47d24055896a10cc31e402d884a0404331802d00d625c438183b30bbe467402a82c90b6e004c04b87410952061c052837306ae0e9c1f58a0c814b30bc2e2842908fa30da035c02d084a0404012806b0952061c2fd80a50d4a02a405b8407105e2c6c38b839b0c960f941d240b78b8a0e9c59e85630ef2141c1d040a9a13e158406a83a6814b03ec2c788e908d62b02035c02d00264554212810120d200bc472846b157900b621283910b7604043318943047e004c2548187022600b416892750736322403d864b1482043c2e2402d80260bec0298edf021e0e9a012c563149e1b1c0358a49065a24e405283dd0ac6293c1fb80a3004a025c24e84a506ce02841908a3b117e040446a8343024e30e4016807b0e0501ae05283dd0ac6293c012806b0d8d0296523856301520e447d28a4b117e0294251846b149102a61d48a4707221aea052c32d1272025c0528025149e0fe4526872d07222924080803114960d5c1fe841d1a7902963638a4e804b293c363832d149a293c52383cd0e261a2438687310d260eac49c816d012e125c0948083027e25b406983750642009200cc0a3003101b611381990f020272035c5ef00d614541d4406b917e02f43bf40258be245241088025010e08ac01f809c80b724fc009c263002618542d084c68027004c2cc859f00da10fc08d835b094a016c4438315093e2324460814b118d016e30a8f43002616642cf806d087e0d6c321805b00d6080c4a0893b0206033a035c06b08d6016c2cc859f00da10fc009811b06ea129432186150b420c9405b80a5063602a41a040b78b3e16641ad86430c2a168452b8a3d0153476412f8393166a059a052c08302761a045348a6d0e160f8c8ec405b894a004c2cf859900da0d6c5268a47127204ec19640138b32167c036843f02360d6c29d864300d602dc2728013065e0ca4252805b08d6033415a80a905560674177834702520eac052825f08c6042413783f30d410336197859f0b3201b41ad86430c2a0544070825f019a2a9a070c32f0b3e1664036835b0c86185409d81511576097c066c463166a058202dc8dd034a04ec471401380d6167c2cc806d06b610fc05b86590b421854304810102360974009805b0b92129450180cd24b225f44b7892f03b61e543c9825f07560fd469a8d55047a0ffc31884e30a4a1b62066c4a50b32167c036811b087e0974272835b0c860adc08180cd0586099407081df200648c43b640cd8b3e1664036835b056e046c21f825d0b42040430a80cd12b6249c19188cb018a253c10482f701e9040e16383b2819b129430a84910b321684067870312c2249417b83ab08f635544a6820901e9016e02d890f1b0e244406783068027046c0e4864311f606dc17d82af03860774009914a816f18547a1406d8c2a1824352806d0cb20d92036c6090cb21854036859f028901b63048659081216ec08181070b3e0f0c35291f10c2a01ac2cc85a1094a3c0405b86a500da2b547c3846880db1024352806d059604541d340b7894a1244031856324b20314164806d019a0ec43ae854d016e1eca066c05507f2033434086850e5e1bc423c889112a9041e2d081008207167c3048659081216ec30a806b02060c8c197814512a611ac08341038c12196420485bb0d4a47c430a806b0b3e16840a28103134505461948a9502762a3a081c70305920ca423588d680d701ac32c81030d4a47c42d092d901361c0a081c1030b4204042448008820716842cc859f087e01941ad810325b2054414a895d12d2033c16f888e82a30c842d092d90b32167c08d843f06f201941ad8103065e2a94145836702962aca081c06b0b424b642cc859f0cb224f41a48a4902060c841928a3f028a0d6c21f8a5500ca119c1b38a61029715940414145a3e210241a582190785040e2d092d9028a040c23341458b42051453084a51f4905162b185a1127a04a423a92d914920d240328a650de61a6483785a112ed01ae2d092d90be217bc0a2893d069228fc5248d5900ca119c32b806b0de61a644bb8325024e41ba0a2c5f10c16168496c810101ee051400440f7820203da0a2c32312a1041e191832f111503a6191832f05be222a035c93d00d628fa06fc5a30b36)) (q (ReplayFast.packedGroup 6 0x176002809309f214e401c805d20fa01cc05980bb075228dc26c822f01120fa41e3800901d2264205dc0930a7241f403991450af2001427c8137007201ac8ce8f591b0202ec11780d1212e198c0a240d195520f1c078911d23e902ee11080bb012614e44b840bb8126451429c919d049202cc00281b303b502ce27c876905a62a8429e405d812600e483d8005012613e429c803900e607dc02e852b015628dc8ce8f5900d6198c2dc85f30b5e018406f822e8157256426482bd029e129c76c40619b5a137c19f405d83ee024c29c805d00c205240e3815f044204e2030c157009228da02ec1f7012614e48ce8f5912b20184796866312ae01740d94061812614e48ce81f700c20884124836b036501860fb80930a72467418681b30d6a02ec3318060813f03142e780fa812714ac055809f012604dc031827300a628bc0cd85df01a2267c0248131146e1d4405940d1839a2814503806511f2121455b828f1cc60342055c0ab044228bc7a340ab8442027c0498053145e177c6fc81cd0092147a04fc101012700e404f91270126027c1398a2f0bbe088406e8f5b003e03bc81580ab16da25ac0e940ab84e6001409b8a37015640848e640ab826e074c1c8838e813f024c11080ab026e11540028273145e177c1c380dd0752027c0a98787205610440e98b6d204228dc1de87a482a7088451780dd070e014c1398dd30a56058a055c093026e00e41f3805300e6054c8fa4093945e02ac09b80050072059422a8eff00a609cc0cd8bb9098a024a0b2c0ab0072449a055c005026e28bc0f380ab0bbe05940f8815704e605240af8a2282cb02ac51785df026e09cc0b2836b146e36ca0b2d02b1eb502ae517816504e602aa0b2c1e7145e00e402981f70336177c0b2852b02ad079e0f380fb0a56018c2e48a2f000a281c04f81f102c6060c0f641f18072014c0fb819b0a11079e0298a2f000a079c04f8a070b9204dc01c81f7033614240f880eb094e0b6a0f8c1f70072066c2848a2f00c605240af81ed87b2010a0f3ca2f026e00e422b845500a607dc0cd8413094e281c2e4836b01d5077e09e83f5024d076e0368dda83b3158c15840eb8ac603aa042c563010906562b181948167158c05941d78ac610120e9c56309e507462b1827c818f158c06340658ac601920e6c56309cd05de2b18176838f158c33841c38ac6135a0e0c56306d106fe2b18418837b158c12e40778ac601da0d9c563076106be2b184ce82bf158c0af41ab8ac6130a0d4c563098106962b184608343158c25e41838ac612ba0bec563095905ee2b1846682e3158c21b416b8ac6086a02cc56300b1034e2b180d282cf158c1c441638ac60dd20b0c56306dd055e2b1836c82a3158c1a9414b8ac6250209fc563116904f62b18aaa8277158c48141358ac609c2093c56304dd046e2b1826c8233158c4b141178ac6232208ac56314d5044e2b18ac88213158c56141078ac606ba081c563035103fe2b18a7481eb158c49740e58ac62392066c563157902e62b18aca8163158c51540af8ac629b2043d105045d02062b180b903b609b41788493035501be2228101089a112c285406d8ac601b404080af010e31b401e8c6300de0dec633842b00ca112461340af80da1b7c040808f810e309a040d09f005101b6047803d07a60f041e88e1a805300a400281a08053020401e839f00da281c1be8063005202bc1e083d11c3e387470a829703ce351a036c081007a0e7c1ea8c6307a631b4634837b00d90206057818d0bbe281c04040af816204dc01e80e50aae177c50380cd015e3e1a066c5630bfa240a058c03d01ca155c066803b1abe35bc2e685df073e02c41e98d6a8163158c6b18d6f007a32a42248065085635a41bd80ef1aca02c41ef8ae68103247c04040e59ada13ec0028c6b07b638a47d88cea815f1124222808f810e31a41e98c64810f0f5401e406d98ce0fbc635405f9bae013e1578240807f01ec035402384560016011872d0009008e11384450012158c011803f044e027429680b5015e023a011c03f009e00f401188448083158c07f88e88047158c1138f430046017c0cd8005044600fc01e83d1013a021c02084b10972111c21d815b00da0c743aa8641091a1c6c6c5841480db02d41e08e028083017c222806d030d008e2b182271e860014011813700be066c111803f088a0394020843906ae02740248551010e02bc93a82e9026a02642ac88d3036503962b182271e86111407a4023844e3d0c0118563095a0dd411384450b220972011c2270446017c083819b000a00fc2228023082607d40d885df0211008e02f8005088a114c111813d044e041c09b819b088a0e9401181f50362045428f40238446267c002803f0d6a092489180232501017e02f845f088a03ea02fc05f044e040c2b18f4301c9040e2b18f4301a5039608c858b00ed017e22280e508e50016081805f09f2088c01f8227088a02741ab811b024e016c089813b0b5a15cc2ba8005081e045c7a18bd70362147a002c5630c363d142d880048277117c02f41279b0243c47a180b48237089c22280088227016c778405f80be040e01f844516f2013c0e7405f844600fc113844500be049c089830d0206061c09e831709be177418e4113824e1114113822300be00fc08d813d020e044c320818709be06f208dc5630235) (ReplayFast.packedGroup 6 0x13bc1a291131e6e3d8a057ccdf07b2309c03f81ce815706346eb822d0b8a29ec0fc805e8153087c66f8a0506fd028e012806309aa010a044c18d0111025e71c8c6f1142368a045c5d11a4d022623881430a4d021e22282328013036c0044083836e0066796808b0112006c041801902e6003409080a31f9a1bcc0438096814700344854097923a048424a83f90db90226044808b801a06ba044c083001a0064082808b02422a1c3798261012e12541fc82ed0dba02244e34097801a0064045814d0241022e476812081130e442368d52810700340bb40779e5a01dc006819480fb025c2508335028101de03e808900ee020c161893108da24ac1c882ed124d020e03e8077001a020c045821681070034044807d1a4601dc2368083057e28941c880a281170534516408980ee003429b88b880fb022c044805b06a2060403e40a3819e2862045c08900b6020c15f40898642003403b807d0a6e0afa041c53700ed01f603b807d0a6e24ca03ec0770cae09842a086f307f202a203bc077001a02c203bc0f5027e040c2cb802480e30744004405988920e141db403d80b6196419d8648805b072c100402780da3b6a00cc027005a0034055803d00e201dc02c807d159a2b140bc8019155901f60598537015d01de29b807680e302cc5638127023202e409e81090226025c0b6864d0146169c09483ab0e661cd439b87630d0a1c3c34d808301960f8483781eb03de18bc30185d2807b009c1c8803d00e201f40bc819d08da022203ec3f90062025c4af896508da2232038c0e5019a11b4089403d80e21c6c0458553005600f2038c1ad0083082c1d34027805a0034331807106e60104258807d0952009c0d683a6804f009c38d4041803601b40388373000a010433180ab017614cc0db40bb86e6035405d83a2816703040ef40718036076a02cc1190a6e259a020c5bb005a198c1c883b5003600f60368b3a805b01041c880bd005a00f4038402d808202f4006802d037d00f605580b301120164072888d038200f446e40c187f209fa057c0d9007a2aba020c0af0082039406680c108d60192020c0af001a010429b8ac108d606fc060c4a31f4901060068040815f003403880c10a6e02ba060c0e508da033205dc39d1f3e134478d80c8816711bc032828b0e022a92057c5e911d100662f28018815704840068537137d0286240800881130224006829c811314dc0a840878a6e048201ec0830eae194a012c025010e02841308089007902a646886dc814302a4043800d01fe052c19980a10de61a6404b84a120de035c0948065015e128c05e811508da3e941d440a1801a03fc0a583330ca202a4043817506a215041b1835901a6058c1d480a102d502a600688cd022e021c0a6888681430bdc0e14087810e046a04fc1ff00720812049c2110045023602980a881130fe4043c00d010d00967968024810f14dc1984081803601b2011c023045d01d60a383db188500fe1ab80fc801b1cb434b8263012600348a38615010d0036396800d00ca00fc0498f870cba12e40ae815b0202098c24886971e5a01d41bb86191b3603dc32b808908c60234322808104c2025c421832f147d0226032858306f60b741f683a911860d241768a5480eb1cb401f8f2d001a23e403280931f0e040413184910d2e0c8404080890b0601d41c881a080eb01d48f180311cda0d22044cedf05fa0612040c8f900ca139404683ad0c8a0fe4130825a801b00fc39680931f0e197425c815b0202098c34b8f2d0112028432186190156123c2318081018a01ec00688c502fe34f41fc809f018102ae1908f870922160c1bd80ab020205a48f1807b07820f5461940ab89ca0ea4012846f022e0c5444383f904c235f412d40a1807e1cb40498f870cba12e40ae810104c61a5c79680890142106c2c1837b07da0e9422e84090d8217c416e83a9004a05c42378adb110e0c9445e40a1807e1cb40808f2d01423b7c28f40a18e5a024c7c38101091e00fc1318f2d0102031417e88c502fe120400486c1056634c407d83f9013f16340d2813a810311dc462403f80d6024c036872d02023cb407d801b05ee072404f8093007e098c02d860d0b923e1c27286970cba17fc097918d233e1524247850d0ade19e404082a7018630a204fc72d020201948cf806d012500fe01f805a812702241d3408d851e0d542368282810f08cc7c3808714a101d6002807b067a185401e807502f50226396803902023cb4131808900fe0354035805d00a620bc0eb8d328113098c34b8f2d0e5a040401c8089105e0e7c02e889b0392076c116919f01f608cc19d9105011a15a431885cb09761d34358912110be001c0d440898d2e00e4540407180e2044c0bc89650a6e2b34252865d012e00944c88089156e12740808c390012089403d8005018a33a42bb8f2f02ae267c2454089822614dc3968acc80e3044c0aa84a50141017601c8071011200e402e8cb7079e32c2044c03900ba213c2ef9199020e32dc1e080c3196a0f44611405d813e014c23b894880a703140298063008601740e4814300c6010c01c837d0462102c278405d884a1c0a01cc0930a7200e40028137144500e601c805d0b92024c27c8539228a15740a480aa807301742e48005012613e429c8137007215e483e8f4f09b201cc2d691ff045e28dc1e384a72535))) (q (q (ReplayFast.packedGroup 6 0x4662031c0031ad9017e0018d7a80bb06d403b4059842a01da02ac21300ed01460018d60809b000c65b404b800632a2022c003177500de0018d5e806b000c14d403380060a82018c0031add00ae0018d4e8053000c6b14021836201da00fc003197500760018074801f12cc7d2815b059d00261ea80079846000e0048019004a00740038003031a07840f1800f00de308200ec01d000e000c0c68025001e01bc58581e9004100760048018801f003c0f081e30061003e00186468013000c0c68207004a00240078007031a284404c806f0039003e03d800f003e01bc0048025039206344268003172e064c35786ff000e30840148bd307b2329a014c0071c720a44747401f801e01ec0048d371a4d003e03d801f00de003c0128009031a001c6ca802500520a441ed8ca68053001c0d18c728043001c01b401f80f60024277803119d630ec05f804d03c900260e4801f001206340258232803f007c014803300de01ec1a884e9004a0724001818d172e00ac010403380f607240c68003005200cc00f835109d2094c015c3a30c2e08d42ac90b08053007c0c68003189e0804014807b06be0114581869f031a0cdc11682570e8e065a014c01f06c20094028807b003e13dc0c68003014e080403686670e0e00aa00fc1c9003e00d4004cda1088a00940038003031a07744048009005200cc82a86a9028615643378425015a12ec2ff85c90b5500d600f8035009706342134035803e06340018eb104010086003818d00fd007e01a807b003e0094025829115fe01bc1be818d045a013c010800f0a460edc0e24021800e0082025c04b000e000c5c8404f801a1d62025c1c9004a007c037804b1dd21aa4337800700ce172c848404b800e0df4010c18d161e0f54010401f80f60094028818d00060804116801f16ea06d4121818905f9007e0e48003031a3aac89086a90cde1a9c071802500a2002c10084e9009e01545d08b8b009615641e5857101ce2eb4861830504ea0a8c85690dd003d01560e48003031a3aac89086a90cde0094028800b011e016402a8559012a1f1202cc18d0006080485684dd1dbe467c266816102ae11b409a405589d201a40018c3107b6048a027c007009d014603d800701f60a44027c1a31851012e0018bb0808700340218d431f4a05643a08f551ab5010e00684f70f8a1984167403180062ed2015c5f30b5100a60038003023e0a345d1401f80062eaa00ec00705320382003c01d00060634003801d008600d4018802b003e00a2015c02b13d2013c041403180a200760218035000606341038201189e009400e804b00623bbc050401d803a0152025c18d0006081c1008eb1008606340018207189e0804018c36106be0cdc122401f8062007c0414043809600c402182fa80a3063402f80828097012c0c68003040e080401280511dde028400fd14f003e06b401a40519b42012e0c68003040e01ec025401d843a0abc2bc84f7091201448a785af0bae1a9400e85511db9012e0c68003040e0804157804b045a375c10a913909961e241a78d5a80ab13dc17c82f300aa453484b8447067101567a0805b1489010e1578082806b000c1d3403180060634003c91f0031000e00380350006063427a40079b42000e00180070dbe06340018007006200940318451011a01ec0038003031a0df4010839f15fe08b402c8100806f37ac7154031807614fc076844d0bc60a142c0857d0e45001e01b807b000d002e2068013021d001e001803700160d141cf808f005e04840fc8007096e34fa003c02f068a13a4003840307aa1aa45958d2c800f13a40178345031a00c46128c312326440c3a180070cda103423f400b806e009400580fb0522010c03d8c288087009414881a2801700dc001807b073e0d140c6808f233e04840fc8dd7045a1ddc53d863101f6172c25d874d0d622f2461b800b186100de001837d004a018c0c68043051200dc5a483d5078230a41e88cf6806f000c012806306fa010c23b805109122c6c7d24003868a00dc02e8003006e0154044818d00de213459e807b004a0d140458a7d012e0a446488e8f2226156445d409780ce172c71c408b804a025c1488c911d1e22846de408980de00940c6844500ff228c1ec8b0e80ab00dc1a2805500bb2ba40a14055806e1114001802500c6023414483ae806f00dc03d818d006e000c02e84ed015e0d1427081930d5219bc03f8143084a0154090801b092a482c6a44055868a000c01b80af00ba063427084ed03261aa4337807f028610940fc80890b92482c02a4089831a138469b8867189901fe0c684ed068a349c2ac8121232607e4662405d804a0d14044403780060094031808d01460a241ec889300fe30a2001cb1d068a06340018143084a00dc03d81d5091202cc2d54037868a000c82a86a90cde050c212803700ba12242d585c9003601cc045802f097618a45a680f907d5022e8488d36800702ac03d802500c6023423b80ab006e0d140458d270ab212ec11287430e9a334c35e86b12242000c107830506ae40a2055c0ab016102ce39c8464816300dc1a28063011a30bc27791130d5219bc693808b212100de012834500c6063405780370a7e10940a180b11c260a5c0468b3d088a36746f38b6518bd02c61a280af006e14fc212814301da447c87f83051b9a02c42f18c5e8163) (ReplayFast.packedGroup 5 0x1e03d822d1b16463400386630621002e03d822d0706000404082010012175c009800b041a166c223805d0376341c059852e801300048c6807b004a020417b8007007a15aa003c00923c5000600080070022029c012401180560004031812d02dd001e00082c7004e009417580211d7500060008007011a017c00280110632009c0cf801700ea01a406080ad004a04741c880bd001a032400c8023077a472c224818a80330c8401986d10dae412403f87470219005e0088101000e005c049801100be0014029800d074e02d422480a4802f0004003805f004e00140468017009200647a881ef2519009e04f8082802f004418c9127000e017c1108b0300a6005c0cd805d0886003419f40179ea23e9a008c0c5000f004400382fd0002009c0188017005100c601183030336260417e8059082e2d9a013c01100de0c0c003819b00720bf4000822101320e9c00bcaff1dbe02b2008c011004a000400b80b10b22003405140178606001c05d800d030d004618180070332260417e819b0442025c0008b6905fa02b476f800d00160212003c0110202005c46f8233000e010200bc07b0022005c000400788d201ec00340178182013a003c00707aa0132008c011010e01ec181801100de009c9358319045a0c0c17e8089074e14c407e8417002d009e00882fd00022bfc2228edf015a013a008c01108d2237c0208232802301ec0128011045a009c18182fd045a0074044843d01220e9c8828483144e01cc03c8b3d16ae0442013c83d0a4e0f64003401185fa00041c0807b004e002c76f822d015a030c02c8010804f01ec000800d010a030a000c02700da00a4012830305fa01b400084ed020201dc00685aa8023105c00840018002009e01b8005004d0006000802b80da00a601c83a680030c0c0e482fd05461094031804b00de00c42e58045167a00ac37c87430e963b2437f81a7181e00a4000903f22ea0142022c06f0062018c18181c9008a01b402886fd0a6e1bea03bc06303920a8c079818f006208042e586f90e861d2c76486ff034e02a41cf8ce080bf0234029803700be1eac1038190809f013c03b4093812601da016c02d00ed032e0958076819308d40754085846a0212001c003091d01260248076818f08d40634011802201da061c75900ed030611a81cc802b005403b40bf80060c7a05dc31700ed02e611a862a816708d43b740b1846a06f2057c235036502b611a81aa815708d462c40a7846a060a051c23502f902864c18076813315fc03b409784f601da04ac0031969023e001824a8117000c3b840898006311203fc23502cd01d611a816080d308d40ab40678006)) (q (ReplayFast.packedGroup 4 0xa4001801c800b00040048027000e006c0058005040e015c05c80090002001c00d800b000a017c0138021017e05aa005c001000e002400580c512e202ba005c0090002002c009800d0b12003c27c83c30765003e00080070036002401380210016004c00685890006017c11685c5003a026c02a91730115003600080090006009c7d080b90002001c00d8009001a00141038079233a005404e400d800600a400580010b3600242d280070036009c001805f045a032c05781b91f161712005c0010bbe002600183a700720354047400780960014129800380060404000800308923e92001c0010006177c27b806b000e16bc2db83b2800f000400185df088e3e9400040038006001c0369141008e13ec000805b00e1001e0018f87000608848a080010102010c000800304424504050806d00ea009404082f700fe042c1908047058e4634058800704d200f4017803501461b5436986990dde01f48e08126800f00e41d280011b1608840508075004a00bc00680b1068e028c6d68061018e02dc092839513520762001c4690002009404082f7000e002401d84bf0096019c03280031dfe478c09983c1012a0dec00f4009800e002403d80010bae004c27b85af0be61c9c040820105ee02ac0164007800200941c0800b167a001c0098447001d) (ReplayFast.packedGroup 0 0x3cb40028101000a0c6401f8001000a00242ef844b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25876 : (runProg 6 (evenMask 217) (s25876,get4 s25876 0) p25876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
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
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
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
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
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
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h10 h38 h44 h54 h76 h78 h86 h88 h90 h100 h102 h104 h108 h112 h116 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s25876 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4770 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5451,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2104,Z6828,Z2104,Z2104⟩,⟨(R u54 Z3194 54),(R Z7513 u88 88),(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R u1 Z200 1),Z4903,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1283 u90 90),Z5629,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2329,Z6978,Z2329,Z2329⟩,⟨Z3392,(R Z7731 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z5049 u76 76),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R Z1445 u76 76),Z5862,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2597 49),(R Z7108 u10 10),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5191 u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1752 100),(R Z6663 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2956 113),Z7249,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4808,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1107 86),Z5493,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2134,(R Z6882 u116 116),Z2134,Z2134⟩,⟨(R u63 Z3232 63),(R (R Z7546 u88 88) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4929 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1314 u10 10),Z5705,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u38 Z2368 38),(R Z7024 u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3463,(R Z7822 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u44 Z585 44),(R Z5089 u78 78),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1500,Z6087,Z1500,Z1500⟩,⟨Z2700,(R (R Z7130 u10 10) u104 104),Z2700,Z2700⟩,Z3703⟩,⟨⟨Z922,(R Z5234 u90 90),Z922,Z922⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R Z6734 u10 10) u88 88),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨Z3003,(R (R Z7317 u88 88) u116 116),Z3003,Z3003⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,(R Z5529 u90 90),Z1167,Z1167⟩,⟨Z2170,Z6905,Z2170,Z2170⟩,⟨(R u127 Z3254 127),(R Z7605 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z366,(R (R Z4971 u76 76) u90 90),Z366,Z366⟩,⟨Z1390,Z5742,Z1390,Z1390⟩,⟨(R u49 Z2514 49),(R (R Z7054 u10 10) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3536⟩,⟨⟨(R Z696 u10 10),(R (R Z5112 u78 78) u90 90),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6354 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2826 63),(R (R Z7157 u10 10) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3773⟩,⟨⟨Z965,Z5285,Z965,Z965⟩,⟨(R u54 (R u38 Z1927 38) 54),Z6756,(R u54 (R u38 Z1927 38) 54),(R u54 (R u38 Z1927 38) 54)⟩,⟨(R u127 Z3057 127),(R Z7370 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4638⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4877,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1202,(R Z5567 u90 90),Z1202,Z1202⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6950 u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u127 Z3295 127),(R Z7649 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5006 u76 76),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1407,Z5829,Z1407,Z1407⟩,⟨Z2541,(R (R Z7086 u10 10) u88 88),Z2541,Z2541⟩,Z3589⟩,⟨⟨(R u79 Z747 79),(R Z5143 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1645,Z6571,Z1645,Z1645⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7205 u88 88),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z3854⟩,⟨⟨Z982,(R Z5420 u90 90),Z982,Z982⟩,⟨Z2001,(R Z6794 u88 88),Z2001,Z2001⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7473 u104 104),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4776,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,Z5457,Z1023,Z1023⟩,⟨Z2110,Z6833,Z2110,Z2110⟩,⟨Z3209,(R (R Z7519 u88 88) u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4908 u76 76) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1290,Z5644,Z1290,Z1290⟩,⟨(R Z2343 u111 111),Z6993,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3399,(R Z7750 u104 104),Z3399,Z3399⟩⟩,⟨⟨Z512,(R Z5058 u78 78),Z512,Z512⟩,⟨Z1468,Z5963,Z1468,Z1468⟩,⟨(R u113 Z2633 113),(R Z7114 u10 10),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5210,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,(R Z6707 u116 116),Z1765,Z1765⟩,⟨Z2977,Z7256,Z2977,Z2977⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4813 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u86 Z1123 86) u88 88),Z5506,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R u44 Z2138 44),(R Z6888 u10 10),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3237 63),(R (R Z7561 u88 88) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4936 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1363,Z5727,Z1363,Z1363⟩,⟨(R (R Z2399 u78 78) u102 102),(R (R Z7039 u10 10) u88 88),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3489,(R Z7850 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z622 15),(R Z5095 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,(R Z6139 u10 10),Z1506,Z1506⟩,⟨(R u113 Z2738 113),(R Z7136 u10 10),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3726⟩,⟨⟨Z938,Z5245,Z938,Z938⟩,⟨Z1871,(R Z6738 u10 10),Z1871,Z1871⟩,⟨(R Z3013 u90 90),Z7333,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4342⟩⟩,⟨⟨⟨Z88,Z4843,Z88,Z88⟩,⟨(R Z1177 u88 88),(R Z5535 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2180,Z6913,Z2180,Z2180⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7615 u104 104) u116 116),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z374,(R (R Z4976 u76 76) u90 90),Z374,Z374⟩,⟨Z1395,Z5750,Z1395,Z1395⟩,⟨(R u113 Z2526 113),(R (R Z7061 u10 10) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3547⟩,⟨⟨(R u15 Z730 15),(R Z5124 u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6391 u88 88) u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2841 127),(R (R Z7167 u10 10) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3797⟩,⟨⟨Z970,Z5292,Z970,Z970⟩,⟨(R u54 (R u38 Z1932 38) 54),(R Z6765 u88 88),(R u54 (R u38 Z1932 38) 54),(R u54 (R u38 Z1932 38) 54)⟩,⟨Z3071,(R Z7382 u104 104),Z3071,Z3071⟩,Z4682⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4883,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1235,(R Z5572 u90 90),Z1235,Z1235⟩,⟨(R u44 Z2245 44),(R Z6955 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3299 127),Z7663,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5011 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,Z5836,Z1411,Z1411⟩,⟨(R u49 Z2545 49),(R (R Z7091 u10 10) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3613⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5165 u78 78),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1656 u88 88),Z6599,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R (R (R Z2911 u88 88) u104 104) u116 116) u118 118),(R Z7209 u88 88),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u118 118),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u118 118)⟩,Z3866⟩,⟨⟨Z986,(R Z5429 u90 90),Z986,Z986⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z6799 u88 88) u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 Z3140 63),(R (R Z7494 u88 88) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4754 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4782,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1051 86),Z5462,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2116,(R Z6841 u104 104),Z2116,Z2116⟩,⟨Z3216,(R (R Z7528 u88 88) u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4915 u76 76) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1297,Z5656,Z1297,Z1297⟩,⟨Z2348,Z7000,Z2348,Z2348⟩,⟨Z3451,(R Z7769 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z550 79),(R Z5065 u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1478,Z6027,Z1478,Z1478⟩,⟨(R Z2645 u116 116),(R Z7119 u10 10),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3686⟩,⟨⟨(R Z886 u22 22),Z5219,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u100 Z1796 100),Z6718,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2986,(R (R Z7275 u104 104) u116 116),Z2986,Z2986⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4819 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u86 Z1127 86) u118 118),(R Z5510 u90 90),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z2144,(R Z6892 u10 10),Z2144,Z2144⟩,⟨(R u63 Z3242 63),Z7577,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4955 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,Z5732,Z1370,Z1370⟩,⟨(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R Z7043 u10 10),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112)⟩,Z3496⟩,⟨⟨(R u79 Z658 79),(R Z5100 u78 78),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1513,(R (R Z6159 u10 10) u116 116),Z1513,Z1513⟩,⟨(R u113 Z2745 113),(R Z7144 u10 10),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3735⟩,⟨⟨Z948,Z5255,Z948,Z948⟩,⟨Z1911,(R Z6742 u10 10),Z1911,Z1911⟩,⟨(R Z3017 u90 90),(R Z7350 u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z4360⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4851,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1188,(R Z5540 u90 90),Z1188,Z1188⟩,⟨(R Z2184 u108 108),(R Z6925 u104 104),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3268 63),(R Z7631 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z378,(R Z4984 u76 76),Z378,Z378⟩,⟨Z1399,Z5818,Z1399,Z1399⟩,⟨(R u113 Z2530 113),(R Z7071 u10 10),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3563⟩,⟨⟨(R u15 Z735 15),(R Z5131 u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1606,Z6451,Z1606,Z1606⟩,⟨(R u127 Z2850 127),Z7176,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3823⟩,⟨⟨Z974,Z5300,Z974,Z974⟩,⟨(R u38 Z1937 38),Z6771,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u44 Z3091 44),Z7422,(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R (R Z4737 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4889,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1259,(R Z5580 u90 90),Z1259,Z1259⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z6964 u104 104),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨Z3324,(R (R Z7670 u104 104) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z446 65),(R Z5034 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1420,Z5844,Z1420,Z1420⟩,⟨(R u49 Z2549 49),(R Z7096 u10 10),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3617⟩,⟨⟨(R u15 Z763 15),(R Z5170 u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6619 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2932 49),(R Z7220 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩,⟨⟨Z990,Z5436,Z990,Z990⟩,⟨(R Z2029 u111 111),(R Z6811 u104 104),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3154 127),(R Z7502 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4760 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1058 86),Z5487,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2125,(R (R Z6866 u104 104) u116 116),Z2125,Z2125⟩,⟨(R Z3225 u118 118),(R (R Z7539 u88 88) u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4923 u76 76) u90 90),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1306,Z5661,Z1306,Z1306⟩,⟨Z2358,(R Z7016 u104 104),Z2358,Z2358⟩,⟨Z3456,(R Z7802 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z557 79),(R Z5070 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1495,Z6063,Z1495,Z1495⟩,⟨(R Z2670 u36 36),(R Z7124 u10 10),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3691⟩,⟨⟨(R u86 Z902 86),(R Z5223 u90 90),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u100 Z1800 100),(R Z6724 u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2992,(R Z7308 u88 88),Z2992,Z2992⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4825 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1135,(R Z5520 u90 90),Z1135,Z1135⟩,⟨Z2153,(R Z6897 u10 10),Z2153,Z2153⟩,⟨(R u127 Z3249 127),(R Z7594 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z353,(R Z4965 u76 76),Z353,Z353⟩,⟨Z1381,Z5737,Z1381,Z1381⟩,⟨(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R Z7047 u10 10),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112)⟩,Z3505⟩,⟨⟨(R Z692 u10 10),(R (R Z5104 u78 78) u90 90),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1530,Z6203,Z1530,Z1530⟩,⟨(R u54 (R Z2775 u22 22) 54),(R (R Z7149 u10 10) u116 116),(R u54 (R Z2775 u22 22) 54),(R u54 (R Z2775 u22 22) 54)⟩,Z3756⟩,⟨⟨Z952,Z5262,Z952,Z952⟩,⟨(R Z1920 u102 102),Z6748,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3049 127),Z7358,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4380 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4856,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1192,(R Z5561 u90 90),Z1192,Z1192⟩,⟨Z2189,(R Z6946 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3291 127),(R Z7640 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4999 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1403,Z5823,Z1403,Z1403⟩,⟨(R u113 Z2536 113),(R (R Z7082 u10 10) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3574⟩,⟨⟨(R u79 Z742 79),(R Z5137 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1629,Z6547,Z1629,Z1629⟩,⟨(R u54 Z2872 54),(R Z7185 u116 116),(R u54 Z2872 54),(R u54 Z2872 54)⟩,Z3842⟩,⟨⟨Z978,Z5310,Z978,Z978⟩,⟨(R u54 (R u38 Z1943 38) 54),(R Z6779 u88 88),(R u54 (R u38 Z1943 38) 54),(R u54 (R u38 Z1943 38) 54)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7446 u104 104),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4895,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1274,Z5601,Z1274,Z1274⟩,⟨Z2318,Z6972,Z2318,Z2318⟩,⟨Z3352,(R Z7714 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z452 65),(R Z5040 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1438,Z5855,Z1438,Z1438⟩,⟨(R u113 Z2576 113),(R (R Z7100 u10 10) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3632⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5177 u78 78),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6642 u104 104) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2947 113),(R Z7231 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3882⟩,⟨⟨Z1004,Z5442,Z1004,Z1004⟩,⟨(R u38 Z2046 38),Z6821,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3165 127),(R Z7506 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4765 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4771,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1020 u116 116),Z5452,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2107,Z6829,Z2107,Z2107⟩,⟨(R u54 Z3195 54),(R Z7514 u88 88),(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4904 u76 76) u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1285 u90 90),Z5630,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2330,(R Z6979 u116 116),Z2330,Z2330⟩,⟨Z3393,(R Z7741 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5054 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5872,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2598 49),(R Z7110 u10 10),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5192 u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1753 100),Z6671,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2958 113),(R Z7250 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4810,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1108 86),Z5496,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2135,(R Z6884 u10 10),Z2135,Z2135⟩,⟨(R u63 Z3233 63),(R (R Z7548 u88 88) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4932 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,Z5706,Z1341,Z1341⟩,⟨(R u112 Z2375 112),Z7026,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3465,(R (R Z7827 u104 104) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R Z586 u10 10),(R Z5090 u78 78),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1501,(R Z6091 u116 116),Z1501,Z1501⟩,⟨(R u54 (R u49 Z2706 49) 54),(R Z7131 u10 10),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,Z3704⟩,⟨⟨Z925,Z5236,Z925,Z925⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z6735 u10 10),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z3005,Z7322,Z3005,Z3005⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4836,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1168,(R Z5530 u90 90),Z1168,Z1168⟩,⟨Z2171,Z6907,Z2171,Z2171⟩,⟨(R u127 Z3257 127),Z7611,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z369,(R (R Z4972 u76 76) u90 90),Z369,Z369⟩,⟨Z1392,Z5744,Z1392,Z1392⟩,⟨(R u49 Z2515 49),(R Z7057 u10 10),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3542⟩,⟨⟨(R Z697 u10 10),(R (R Z5113 u78 78) u90 90),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6371 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2834 127),(R Z7159 u10 10),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3793⟩,⟨⟨Z966,Z5289,Z966,Z966⟩,⟨(R u38 Z1928 38),(R Z6757 u104 104),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z3061 127),(R Z7377 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4642⟩⟩,⟨⟨⟨Z141,Z4878,Z141,Z141⟩,⟨(R Z1204 u22 22),(R Z5569 u90 90),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6951 u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7651,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5007 u76 76),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1408,Z5830,Z1408,Z1408⟩,⟨(R u54 (R u49 Z2542 49) 54),(R (R Z7087 u10 10) u88 88),(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,Z3591⟩,⟨⟨(R u79 Z748 79),(R Z5145 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1653 u88 88),(R Z6575 u104 104),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R (R (R Z2908 u88 88) u104 104) u116 116) u118 118),(R Z7206 u88 88),(R (R (R (R Z2908 u88 88) u104 104) u116 116) u118 118),(R (R (R (R Z2908 u88 88) u104 104) u116 116) u118 118)⟩,Z3860⟩,⟨⟨Z983,(R Z5424 u90 90),Z983,Z983⟩,⟨Z2002,(R Z6795 u88 88),Z2002,Z2002⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7489 u88 88),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4777,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1045 u22 22),Z5458,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2112,Z6835,Z2112,Z2112⟩,⟨Z3210,(R Z7521 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4909 u76 76) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1292,Z5650,Z1292,Z1292⟩,⟨(R Z2344 u111 111),(R Z6994 u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3432,(R (R Z7751 u104 104) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5059 u78 78) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1469,(R Z6003 u104 104),Z1469,Z1469⟩,⟨(R u113 Z2634 113),(R (R Z7115 u10 10) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3680⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5211,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1786 u36 36),(R Z6713 u10 10),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2978,(R Z7269 u116 116),Z2978,Z2978⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4814 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),Z5507,(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨(R u44 Z2139 44),(R Z6889 u10 10),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3238 63),(R (R Z7565 u88 88) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4952 u76 76) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,Z5729,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7040 u10 10),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3491⟩,⟨⟨(R u15 Z634 15),(R Z5096 u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1507,(R (R Z6143 u10 10) u104 104),Z1507,Z1507⟩,⟨(R u113 Z2739 113),(R Z7137 u10 10),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3729⟩,⟨⟨Z939,Z5247,Z939,Z939⟩,⟨(R u38 Z1873 38),(R Z6739 u10 10),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z3014 u90 90),(R Z7336 u104 104),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4346⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4846,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1179 u88 88),(R Z5536 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2181,(R Z6914 u116 116),Z2181,Z2181⟩,⟨Z3264,(R Z7617 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z375,(R (R Z4977 u76 76) u90 90),Z375,Z375⟩,⟨Z1396,Z5751,Z1396,Z1396⟩,⟨(R u113 Z2527 113),(R (R Z7065 u10 10) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3551⟩,⟨⟨(R u15 Z731 15),(R Z5126 u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6399 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2846 127),(R Z7169 u10 10),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3799⟩,⟨⟨Z971,Z5295,Z971,Z971⟩,⟨(R u54 (R u38 Z1934 38) 54),Z6767,(R u54 (R u38 Z1934 38) 54),(R u54 (R u38 Z1934 38) 54)⟩,⟨(R u44 Z3085 44),(R Z7396 u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩,(R (R Z4733 u76 76) u78 78)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4886,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1236,(R Z5574 u90 90),Z1236,Z1236⟩,⟨(R u44 Z2246 44),(R (R Z6956 u88 88) u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7664 u116 116),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5029 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1412,Z5837,Z1412,Z1412⟩,⟨(R u54 (R u49 Z2546 49) 54),(R (R (R Z7092 u10 10) u88 88) u116 116),(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,Z3614⟩,⟨⟨(R u15 Z759 15),(R Z5166 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1657 u88 88),(R Z6603 u104 104),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2912,(R Z7211 u88 88),Z2912,Z2912⟩,Z3868⟩,⟨⟨Z987,(R Z5430 u90 90),Z987,Z987⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6802 u88 88),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z3151 127),(R (R Z7498 u88 88) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4755 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4783,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1052 86),Z5463,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2119,(R Z6845 u116 116),Z2119,Z2119⟩,⟨Z3219,(R Z7530 u88 88),Z3219,Z3219⟩⟩,⟨⟨Z244,(R (R Z4918 u76 76) u78 78),Z244,Z244⟩,⟨Z1299,Z5657,Z1299,Z1299⟩,⟨Z2355,(R Z7006 u116 116),Z2355,Z2355⟩,⟨Z3452,(R (R Z7779 u104 104) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z551 79),(R Z5066 u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1480,(R Z6031 u10 10),Z1480,Z1480⟩,⟨Z2665,(R Z7120 u10 10),Z2665,Z2665⟩,Z3688⟩,⟨⟨(R Z887 u22 22),Z5220,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u100 Z1797 100),Z6719,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2987,(R Z7277 u104 104),Z2987,Z2987⟩,(R Z4177 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4820 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R Z5514 u90 90),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨(R u44 Z2147 44),(R Z6893 u10 10),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3244 63),(R Z7585 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4959 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,Z5733,Z1371,Z1371⟩,⟨(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R Z7044 u10 10),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112)⟩,Z3498⟩,⟨⟨(R u79 Z659 79),(R Z5101 u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,(R Z6166 u10 10),Z1516,Z1516⟩,⟨(R Z2750 u118 118),(R (R Z7145 u10 10) u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3737⟩,⟨⟨Z949,Z5257,Z949,Z949⟩,⟨Z1913,(R Z6744 u10 10),Z1913,Z1913⟩,⟨(R u63 Z3025 63),Z7354,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4852,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1189,(R Z5541 u90 90),Z1189,Z1189⟩,⟨(R Z2185 u108 108),(R Z6929 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3269 63),Z7635,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z379,(R Z4988 u76 76),Z379,Z379⟩,⟨Z1400,Z5820,Z1400,Z1400⟩,⟨(R u113 Z2531 113),(R Z7072 u10 10),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3566⟩,⟨⟨(R u15 Z737 15),(R Z5132 u78 78),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1617,Z6535,Z1617,Z1617⟩,⟨(R u127 Z2852 127),Z7178,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3830⟩,⟨⟨Z975,Z5302,Z975,Z975⟩,⟨(R u54 (R u38 Z1938 38) 54),(R Z6772 u104 104),(R u54 (R u38 Z1938 38) 54),(R u54 (R u38 Z1938 38) 54)⟩,⟨Z3093,(R Z7427 u104 104),Z3093,Z3093⟩,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4891,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1260,(R Z5584 u90 90),Z1260,Z1260⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),(R Z6968 u116 116),(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨Z3325,(R Z7672 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z447 65),(R Z5035 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1425,Z5850,Z1425,Z1425⟩,⟨(R u49 Z2550 49),(R Z7097 u10 10),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3618⟩,⟨⟨(R u15 Z764 15),(R Z5172 u78 78),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6627,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2940 113),Z7226,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3878⟩,⟨⟨Z994,Z5438,Z994,Z994⟩,⟨(R u38 Z2033 38),(R Z6815 u116 116),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3162 127),(R Z7503 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4761 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4802,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1059 86),Z5488,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2130,(R Z6868 u104 104),Z2130,Z2130⟩,⟨(R Z3227 u118 118),(R Z7542 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4924 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1309 u10 10),Z5662,(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨(R u38 Z2365 38),(R Z7018 u104 104),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3458,(R Z7812 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z573,(R Z5071 u78 78),Z573,Z573⟩,⟨Z1496,Z6067,Z1496,Z1496⟩,⟨(R Z2671 u36 36),(R (R Z7125 u10 10) u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3696⟩,⟨⟨(R u86 Z903 86),(R Z5224 u90 90),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1808,(R Z6728 u116 116),Z1808,Z1808⟩,⟨Z2994,(R Z7309 u88 88),Z2994,Z2994⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1153,(R Z5521 u90 90),Z1153,Z1153⟩,⟨Z2167,(R (R Z6898 u10 10) u116 116),Z2167,Z2167⟩,⟨(R u127 Z3250 127),Z7596,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z356,(R (R Z4966 u76 76) u90 90),Z356,Z356⟩,⟨Z1382,Z5738,Z1382,Z1382⟩,⟨(R u49 Z2509 49),(R Z7049 u10 10),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3510⟩,⟨⟨(R Z693 u10 10),(R (R Z5107 u78 78) u90 90),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u86 Z1535 86),(R Z6207 u104 104),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2806,(R Z7151 u10 10),Z2806,Z2806⟩,Z3763⟩,⟨⟨Z953,Z5265,Z953,Z953⟩,⟨(R Z1922 u102 102),(R Z6750 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3050 127),(R Z7359 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4542⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4857,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1199,(R Z5563 u90 90),Z1199,Z1199⟩,⟨(R u44 Z2191 44),(R Z6947 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3292 127),Z7642,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z5000 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1404,Z5825,Z1404,Z1404⟩,⟨(R u113 Z2537 113),(R (R Z7083 u10 10) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3575⟩,⟨⟨(R u79 Z743 79),(R Z5140 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1630,Z6555,Z1630,Z1630⟩,⟨(R u54 Z2875 54),Z7192,(R u54 Z2875 54),(R u54 Z2875 54)⟩,Z3843⟩,⟨⟨Z979,Z5311,Z979,Z979⟩,⟨(R u54 (R u38 Z1944 38) 54),(R Z6786 u104 104),(R u54 (R u38 Z1944 38) 54),(R u54 (R u38 Z1944 38) 54)⟩,⟨(R Z3119 u116 116),(R Z7450 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4897,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1277,Z5605,Z1277,Z1277⟩,⟨Z2319,Z6973,Z2319,Z2319⟩,⟨Z3353,(R (R Z7715 u104 104) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z455,(R Z5042 u76 76),Z455,Z455⟩,⟨(R (R Z1441 u76 76) u90 90),Z5856,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2577 113),(R (R Z7104 u10 10) u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3633⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5178 u78 78),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6643 u104 104) u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2952 113),(R Z7235 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3883⟩,⟨⟨Z1010,Z5443,Z1010,Z1010⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z6822 u104 104),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u127 Z3166 127),(R (R Z7509 u88 88) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4766 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4772,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5453,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2108,Z6831,Z2108,Z2108⟩,⟨(R u54 Z3197 54),(R (R Z7515 u88 88) u104 104),(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4906 u76 76) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1286 u90 90),Z5635,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2331,Z6981,Z2331,Z2331⟩,⟨Z3395,(R Z7745 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5055 u76 76),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1447,(R Z5899 u88 88),Z1447,Z1447⟩,⟨(R u49 Z2610 49),(R (R Z7111 u10 10) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5208 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1754 100),(R Z6691 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2961,Z7253,Z2961,Z2961⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4811,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1110 86),Z5498,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2136,(R Z6885 u10 10),Z2136,Z2136⟩,⟨(R u63 Z3234 63),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4934 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,Z5725,Z1343,Z1343⟩,⟨(R u112 Z2377 112),(R Z7031 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3467,(R Z7829 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z618,(R Z5091 u78 78),Z618,Z618⟩,⟨Z1503,Z6099,Z1503,Z1503⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z7133 u10 10),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,Z3706⟩,⟨⟨Z926,Z5239,Z926,Z926⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R Z6736 u10 10),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨Z3008,(R Z7325 u104 104),Z3008,Z3008⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1174,(R Z5531 u90 90),Z1174,Z1174⟩,⟨Z2172,Z6909,Z2172,Z2172⟩,⟨(R u127 Z3259 127),(R Z7612 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z372,(R (R Z4973 u76 76) u90 90),Z372,Z372⟩,⟨Z1393,Z5745,Z1393,Z1393⟩,⟨(R u49 Z2524 49),(R Z7058 u10 10),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3545⟩,⟨⟨(R u15 Z726 15),(R (R Z5114 u78 78) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6375 u88 88) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2837 127),(R (R Z7160 u10 10) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3794⟩,⟨⟨Z967,Z5290,Z967,Z967⟩,⟨(R u54 (R u38 Z1930 38) 54),Z6760,(R u54 (R u38 Z1930 38) 54),(R u54 (R u38 Z1930 38) 54)⟩,⟨(R u127 Z3062 127),(R Z7379 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4646⟩⟩,⟨⟨⟨Z158,Z4881,Z158,Z158⟩,⟨(R Z1205 u22 22),(R Z5570 u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z6952 u88 88) u104 104),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u127 Z3297 127),(R Z7653 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z406,(R Z5009 u76 76),Z406,Z406⟩,⟨Z1409,Z5831,Z1409,Z1409⟩,⟨(R u49 Z2543 49),(R (R (R Z7088 u10 10) u88 88) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3593⟩,⟨⟨(R u79 Z751 79),(R Z5146 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1654 u88 88),Z6579,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z7207 u88 88),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,Z3861⟩,⟨⟨Z984,(R Z5425 u90 90),Z984,Z984⟩,⟨Z2015,(R Z6796 u88 88),Z2015,Z2015⟩,⟨(R u63 Z3127 63),(R Z7490 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4751 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1046 u22 22),Z5459,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2113,(R Z6836 u116 116),Z2113,Z2113⟩,⟨Z3213,(R Z7523 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4910 u76 76) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1293,Z5651,Z1293,Z1293⟩,⟨(R Z2345 u111 111),Z6997,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3434,(R Z7753 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z519 15),(R Z5061 u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,Z6007,Z1470,Z1470⟩,⟨(R u113 Z2635 113),(R Z7117 u10 10),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3682⟩,⟨⟨Z864,Z5215,Z864,Z864⟩,⟨(R Z1788 u36 36),Z6715,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2981,(R Z7272 u104 104),Z2981,Z2981⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4815 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z5508,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2141,(R Z6890 u10 10),Z2141,Z2141⟩,⟨(R u63 Z3239 63),Z7567,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4953 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,Z5730,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7041 u10 10),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3493⟩,⟨⟨(R u79 Z656 79),(R Z5097 u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,(R Z6147 u10 10),Z1510,Z1510⟩,⟨(R u113 Z2743 113),(R (R Z7138 u10 10) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3730⟩,⟨⟨Z940,Z5252,Z940,Z940⟩,⟨(R u38 Z1879 38),(R Z6740 u10 10),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z3015 u90 90),(R Z7340 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4847,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1180 u88 88),(R Z5537 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2182,(R Z6918 u88 88),Z2182,Z2182⟩,⟨(R u63 Z3265 63),(R Z7627 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z376,(R (R Z4978 u76 76) u90 90),Z376,Z376⟩,⟨Z1397,Z5752,Z1397,Z1397⟩,⟨(R u113 Z2528 113),(R Z7067 u10 10),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3553⟩,⟨⟨(R u15 Z732 15),(R Z5127 u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6423 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2847 127),(R (R Z7171 u10 10) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3800⟩,⟨⟨Z972,Z5296,Z972,Z972⟩,⟨(R u38 Z1935 38),Z6768,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z3086,(R Z7401 u88 88),Z3086,Z3086⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4887,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1238,(R Z5578 u90 90),Z1238,Z1238⟩,⟨(R u44 Z2252 44),(R Z6958 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3318,Z7666,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z440 65),(R Z5031 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,Z5840,Z1413,Z1413⟩,⟨(R u54 (R u49 Z2547 49) 54),(R (R Z7094 u10 10) u88 88),(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,Z3615⟩,⟨⟨(R u15 Z760 15),(R Z5167 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6607,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2920 49),(R (R Z7212 u88 88) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3873⟩,⟨⟨Z988,Z5431,Z988,Z988⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z6803 u88 88) u116 116),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z3152 127),(R Z7500 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4756 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4799 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1053 86),Z5481,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2121,(R Z6863 u104 104),Z2121,Z2121⟩,⟨Z3222,(R Z7531 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z247,(R (R Z4919 u76 76) u78 78),Z247,Z247⟩,⟨Z1301,Z5658,Z1301,Z1301⟩,⟨(R u38 Z2356 38),(R Z7009 u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3454,(R Z7781 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z555 79),(R Z5067 u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,Z6035,Z1482,Z1482⟩,⟨(R Z2668 u36 36),(R (R Z7121 u10 10) u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3689⟩,⟨⟨Z888,Z5221,Z888,Z888⟩,⟨(R u100 Z1798 100),Z6720,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2989,(R Z7287 u116 116),Z2989,Z2989⟩,(R Z4179 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4823 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,(R Z5518 u90 90),Z1129,Z1129⟩,⟨(R u44 Z2148 44),(R (R Z6894 u10 10) u104 104),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3247 63),Z7587,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4963 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,Z5735,Z1375,Z1375⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z7045 u10 10),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,Z3500⟩,⟨⟨(R u79 Z660 79),(R (R Z5102 u78 78) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1519,(R Z6167 u10 10),Z1519,Z1519⟩,⟨(R u54 Z2755 54),(R Z7146 u10 10),(R u54 Z2755 54),(R u54 Z2755 54)⟩,Z3738⟩,⟨⟨Z950,Z5260,Z950,Z950⟩,⟨(R Z1918 u102 102),(R (R Z6745 u10 10) u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z3037 63),(R Z7355 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4366⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4853,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1190,(R Z5559 u90 90),Z1190,Z1190⟩,⟨(R Z2186 u108 108),Z6936,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3271 63),(R Z7636 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z380,(R Z4989 u76 76),Z380,Z380⟩,⟨Z1401,Z5821,Z1401,Z1401⟩,⟨(R u113 Z2533 113),(R Z7074 u10 10),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3569⟩,⟨⟨(R u15 Z739 15),(R Z5135 u78 78),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1627,Z6539,Z1627,Z1627⟩,⟨Z2855,Z7180,Z2855,Z2855⟩,Z3831⟩,⟨⟨Z976,Z5304,Z976,Z976⟩,⟨(R u54 (R u38 Z1940 38) 54),(R Z6776 u116 116),(R u54 (R u38 Z1940 38) 54),(R u54 (R u38 Z1940 38) 54)⟩,⟨Z3101,(R Z7437 u104 104),Z3101,Z3101⟩,(R Z4739 u76 76)⟩⟩,⟨⟨⟨Z179,Z4892,Z179,Z179⟩,⟨Z1261,(R Z5585 u90 90),Z1261,Z1261⟩,⟨Z2295,Z6970,Z2295,Z2295⟩,⟨Z3328,(R Z7690 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z449 65),(R Z5036 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,Z5851,Z1427,Z1427⟩,⟨(R u49 Z2551 49),(R Z7098 u10 10),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3619⟩,⟨⟨(R u15 Z766 15),(R Z5175 u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6631 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2943 113),Z7228,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3879⟩,⟨⟨Z998,Z5440,Z998,Z998⟩,⟨(R u38 Z2034 38),Z6817,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3163 127),(R Z7504 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4762 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1063,Z5491,Z1063,Z1063⟩,⟨Z2131,Z6873,Z2131,Z2131⟩,⟨(R Z3228 u118 118),(R (R Z7543 u88 88) u116 116),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4925 u76 76),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1310,Z5690,Z1310,Z1310⟩,⟨(R u38 Z2366 38),(R (R Z7019 u104 104) u116 116),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3460,(R Z7819 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u44 Z574 44),(R Z5072 u78 78),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1497,Z6071,Z1497,Z1497⟩,⟨(R Z2672 u36 36),(R Z7127 u10 10),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3697⟩,⟨⟨(R Z914 u90 90),(R Z5232 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1817,(R Z6731 u10 10),Z1817,Z1817⟩,⟨Z2997,(R Z7310 u88 88),Z2997,Z2997⟩,(R Z4314 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4831,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1154,(R Z5524 u90 90),Z1154,Z1154⟩,⟨Z2168,(R Z6900 u10 10),Z2168,Z2168⟩,⟨(R u127 Z3252 127),(R Z7598 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z359,(R (R Z4967 u76 76) u90 90),Z359,Z359⟩,⟨Z1388,Z5740,Z1388,Z1388⟩,⟨(R u49 Z2510 49),(R (R Z7050 u10 10) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3517⟩,⟨⟨(R Z694 u10 10),(R (R Z5108 u78 78) u90 90),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u86 Z1541 86),Z6231,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u63 Z2814 63),(R (R Z7152 u10 10) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3765⟩,⟨⟨Z960,Z5266,Z960,Z960⟩,⟨Z1923,Z6752,Z1923,Z1923⟩,⟨(R u127 Z3051 127),Z7361,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4544⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1200,(R Z5564 u90 90),Z1200,Z1200⟩,⟨Z2229,(R Z6948 u88 88),Z2229,Z2229⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7644,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5004 u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1405,Z5826,Z1405,Z1405⟩,⟨(R u113 Z2538 113),(R (R Z7084 u10 10) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3578⟩,⟨⟨(R u79 Z744 79),(R Z5141 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1631,(R Z6559 u116 116),Z1631,Z1631⟩,⟨Z2878,(R Z7195 u104 104),Z2878,Z2878⟩,Z3847⟩,⟨⟨Z980,Z5312,Z980,Z980⟩,⟨Z1977,(R Z6790 u116 116),Z1977,Z1977⟩,⟨(R Z3120 u108 108),(R Z7461 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4901,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1280,Z5606,Z1280,Z1280⟩,⟨Z2326,Z6974,Z2326,Z2326⟩,⟨Z3357,(R Z7717 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z5044 u76 76),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5860,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z7106 u10 10),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5184 u78 78),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1712,(R Z6651 u104 104),Z1712,Z1712⟩,⟨(R u113 Z2953 113),Z7237,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3915⟩,⟨⟨(R Z1017 u88 88),Z5447,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2084,Z6825,Z2084,Z2084⟩,⟨Z3175,(R Z7511 u88 88),Z3175,Z3175⟩,(R Z4767 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4773,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5456,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2109,(R Z6832 u104 104),Z2109,Z2109⟩,⟨Z3200,(R Z7516 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4907 u76 76) u78 78) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1289,Z5640,Z1289,Z1289⟩,⟨Z2340,(R Z6985 u104 104),Z2340,Z2340⟩,⟨Z3397,(R Z7748 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z5056 u76 76),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1452,Z5955,Z1452,Z1452⟩,⟨(R u113 Z2632 113),(R Z7112 u10 10),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3647⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5209,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1763 u102 102),Z6699,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2965,(R Z7254 u116 116),Z2965,Z2965⟩,Z4038⟩⟩,⟨⟨⟨Z35,Z4812,Z35,Z35⟩,⟨(R u86 Z1119 86),Z5500,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u44 Z2137 44),(R (R Z6887 u10 10) u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3235 63),(R (R Z7551 u88 88) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4935 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1362,Z5726,Z1362,Z1362⟩,⟨(R u112 Z2386 112),(R Z7035 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3488,(R (R Z7831 u104 104) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z621 15),(R Z5094 u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,(R Z6131 u10 10),Z1504,Z1504⟩,⟨(R u49 Z2719 49),(R (R Z7134 u10 10) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3725⟩,⟨⟨Z934,Z5244,Z934,Z934⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R Z6737 u10 10),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨Z3012,Z7331,Z3012,Z3012⟩,Z4338⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4838,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1176 u88 88),(R Z5534 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2179,(R Z6910 u104 104),Z2179,Z2179⟩,⟨(R u127 Z3261 127),(R Z7614 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z373,(R (R Z4974 u76 76) u90 90),Z373,Z373⟩,⟨Z1394,Z5746,Z1394,Z1394⟩,⟨(R u113 Z2525 113),(R Z7060 u10 10),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3546⟩,⟨⟨(R u15 Z728 15),(R Z5116 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6387 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2840 127),(R Z7162 u10 10),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3795⟩,⟨⟨Z969,Z5291,Z969,Z969⟩,⟨(R u38 Z1931 38),(R Z6761 u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z3063 127),(R (R Z7380 u104 104) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4662⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4882,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1208 u22 22),(R Z5571 u90 90),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R Z2241 u111 111),(R Z6953 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7660 u104 104),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5010 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1410,Z5835,Z1410,Z1410⟩,⟨(R u49 Z2544 49),(R (R Z7089 u10 10) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3595⟩,⟨⟨(R u79 Z754 79),(R Z5147 u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1655,Z6587,Z1655,Z1655⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z7208 u88 88) u104 104),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z3864⟩,⟨⟨Z985,(R Z5428 u90 90),Z985,Z985⟩,⟨Z2016,(R Z6798 u88 88),Z2016,Z2016⟩,⟨(R u63 Z3128 63),(R Z7491 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4753 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4781,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1048 u22 22),Z5461,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2115,Z6838,Z2115,Z2115⟩,⟨Z3215,(R (R Z7524 u88 88) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4914 u76 76) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1295,Z5655,Z1295,Z1295⟩,⟨(R Z2347 u111 111),(R Z6998 u116 116),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3437,(R Z7767 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z531 15),(R Z5062 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,Z6015,Z1471,Z1471⟩,⟨(R u113 Z2636 113),(R Z7118 u10 10),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3684⟩,⟨⟨(R Z885 u22 22),Z5216,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1789 u36 36),(R Z6717 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2984,(R Z7274 u104 104),Z2984,Z2984⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4818 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5509 u90 90),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2142,(R Z6891 u10 10),Z2142,Z2142⟩,⟨(R u63 Z3241 63),(R Z7571 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4954 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,Z5731,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7042 u10 10),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3495⟩,⟨⟨(R u79 Z657 79),(R Z5099 u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1512,(R Z6155 u10 10),Z1512,Z1512⟩,⟨(R u113 Z2744 113),(R Z7141 u10 10),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3733⟩,⟨⟨Z941,Z5253,Z941,Z941⟩,⟨(R u38 Z1880 38),(R (R Z6741 u10 10) u104 104),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z3016 u90 90),(R Z7346 u104 104),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4358⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4848,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1187,(R Z5539 u90 90),Z1187,Z1187⟩,⟨(R Z2183 u108 108),Z6922,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3266 63),Z7629,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z377,(R Z4980 u76 76),Z377,Z377⟩,⟨Z1398,Z5817,Z1398,Z1398⟩,⟨(R u113 Z2529 113),(R Z7070 u10 10),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3560⟩,⟨⟨(R u15 Z734 15),(R Z5130 u78 78),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6446,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2849 127),(R Z7174 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3813⟩,⟨⟨Z973,Z5297,Z973,Z973⟩,⟨(R u54 (R u38 Z1936 38) 54),Z6769,(R u54 (R u38 Z1936 38) 54),(R u54 (R u38 Z1936 38) 54)⟩,⟨(R u44 Z3087 44),(R Z7416 u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨Z173,Z4888,Z173,Z173⟩,⟨Z1239,(R Z5579 u90 90),Z1239,Z1239⟩,⟨(R u44 Z2258 44),Z6961,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3320,(R Z7667 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z441 65),(R Z5033 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,Z5842,Z1414,Z1414⟩,⟨(R u54 (R u49 Z2548 49) 54),(R Z7095 u10 10),(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,Z3616⟩,⟨⟨(R u15 Z761 15),(R Z5169 u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6615,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2921 49),(R Z7214 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3874⟩,⟨⟨Z989,Z5432,Z989,Z989⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6805 u88 88),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3153 127),(R Z7501 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4757 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1057 86),Z5483,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2122,(R Z6865 u104 104),Z2122,Z2122⟩,⟨(R Z3224 u118 118),(R (R Z7532 u88 88) u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4922 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1303,Z5660,Z1303,Z1303⟩,⟨(R u38 Z2357 38),Z7012,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3455,(R (R Z7800 u104 104) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z556 79),(R Z5068 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1494,Z6051,Z1494,Z1494⟩,⟨Z2669,(R Z7122 u10 10),Z2669,Z2669⟩,Z3690⟩,⟨⟨(R Z889 u22 22),(R Z5222 u90 90),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u100 Z1799 100),Z6721,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2990,(R Z7291 u116 116),Z2990,Z2990⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4824 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1130,(R Z5519 u90 90),Z1130,Z1130⟩,⟨(R u44 Z2150 44),(R Z6895 u10 10),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3248 127),(R Z7590 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4964 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,Z5736,Z1376,Z1376⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R Z7046 u10 10) u104 104),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3501⟩,⟨⟨(R Z669 u78 78),(R (R Z5103 u78 78) u90 90),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u86 Z1528 86),Z6199,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u54 (R u38 Z2767 38) 54),(R Z7148 u10 10),(R u54 (R u38 Z2767 38) 54),(R u54 (R u38 Z2767 38) 54)⟩,Z3741⟩,⟨⟨Z951,Z5261,Z951,Z951⟩,⟨(R Z1919 u102 102),(R Z6747 u10 10),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3045 127),Z7356,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4378 u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1191,(R Z5560 u90 90),Z1191,Z1191⟩,⟨(R Z2188 u108 108),(R Z6939 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3273 63),Z7639,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z390,(R Z4991 u76 76),Z390,Z390⟩,⟨Z1402,Z5822,Z1402,Z1402⟩,⟨(R u113 Z2534 113),(R (R Z7075 u10 10) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3572⟩,⟨⟨(R u15 Z741 15),(R Z5136 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1628,(R Z6543 u104 104),Z1628,Z1628⟩,⟨(R u54 Z2871 54),(R Z7181 u104 104),(R u54 Z2871 54),(R u54 Z2871 54)⟩,Z3832⟩,⟨⟨Z977,Z5306,Z977,Z977⟩,⟨(R u54 (R u38 Z1941 38) 54),Z6778,(R u54 (R u38 Z1941 38) 54),(R u54 (R u38 Z1941 38) 54)⟩,⟨Z3110,Z7445,Z3110,Z3110⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4893,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1273,(R Z5586 u90 90),Z1273,Z1273⟩,⟨Z2300,Z6971,Z2300,Z2300⟩,⟨Z3351,(R Z7694 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z450 65),(R Z5039 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1429,Z5854,Z1429,Z1429⟩,⟨(R u113 Z2575 113),(R Z7099 u10 10),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3620⟩,⟨⟨(R u79 Z792 79),(R Z5176 u78 78),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6639 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2946 113),Z7230,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3881⟩,⟨⟨Z999,Z5441,Z999,Z999⟩,⟨Z2040,Z6819,Z2040,Z2040⟩,⟨(R u127 Z3164 127),(R (R Z7505 u88 88) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4763 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4807,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1075,Z5492,Z1075,Z1075⟩,⟨Z2133,(R Z6878 u116 116),Z2133,Z2133⟩,⟨(R Z3229 u118 118),(R Z7545 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z300,(R Z4926 u76 76),Z300,Z300⟩,⟨(R Z1311 u10 10),Z5699,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2367,(R Z7021 u104 104),Z2367,Z2367⟩,⟨Z3462,(R (R Z7820 u104 104) u116 116),Z3462,Z3462⟩⟩,⟨⟨Z582,(R (R Z5088 u78 78) u90 90),Z582,Z582⟩,⟨Z1499,(R Z6075 u104 104),Z1499,Z1499⟩,⟨(R Z2673 u36 36),(R Z7129 u10 10),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3699⟩,⟨⟨Z917,(R Z5233 u90 90),Z917,Z917⟩,⟨(R u100 Z1848 100),(R Z6732 u10 10),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z3002,(R (R Z7313 u88 88) u104 104),Z3002,Z3002⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1155,(R Z5525 u90 90),Z1155,Z1155⟩,⟨Z2169,(R Z6903 u88 88),Z2169,Z2169⟩,⟨(R u127 Z3253 127),Z7604,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z365,(R (R Z4968 u76 76) u90 90),Z365,Z365⟩,⟨Z1389,Z5741,Z1389,Z1389⟩,⟨(R u49 Z2511 49),(R Z7052 u10 10),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3519⟩,⟨⟨Z695,(R (R Z5109 u78 78) u90 90),Z695,Z695⟩,⟨(R (R Z1549 u78 78) u90 90),(R Z6267 u104 104),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u63 Z2815 63),(R (R (R Z7155 u10 10) u104 104) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3767⟩,⟨⟨Z964,Z5267,Z964,Z964⟩,⟨(R u38 Z1925 38),Z6754,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z3056 127),(R Z7363 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4630⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1201,(R Z5565 u90 90),Z1201,Z1201⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6949 u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3294 127),(R Z7645 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5005 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1406,Z5827,Z1406,Z1406⟩,⟨(R u113 Z2540 113),(R (R Z7085 u10 10) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3587⟩,⟨⟨(R u79 Z745 79),(R Z5142 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1644,Z6567,Z1644,Z1644⟩,⟨Z2884,(R Z7203 u88 88),Z2884,Z2884⟩,Z3849⟩,⟨⟨Z981,(R Z5418 u90 90),Z981,Z981⟩,⟨Z1978,(R Z6793 u88 88),Z1978,Z1978⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7471 u104 104) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R Z4748 u76 76)⟩⟩,⟨⟨⟨Z194,Z4902,Z194,Z194⟩,⟨(R Z1282 u90 90),Z5607,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2328,(R Z6975 u104 104),Z2328,Z2328⟩,⟨Z3359,(R Z7727 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5048 u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5861,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2594,(R Z7107 u10 10),Z2594,Z2594⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5190 u78 78),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1736 u36 36),Z6659,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2955 113),(R Z7241 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3992⟩,⟨⟨(R (R Z1018 u88 88) u116 116),Z5449,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2089,(R Z6826 u116 116),Z2089,Z2089⟩,⟨Z3177,(R Z7512 u88 88),Z3177,Z3177⟩,Z4769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25876 ok25876)
