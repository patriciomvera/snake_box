import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s31025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 8707664934791293583398) (lf 57349)) (node (lf 6509830173) (lf 9150422813661565763608) (lf 6509830173) (lf 6509830173)) (node (lf 59929625469003) (lf 115461539381256) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943791) (lf 127556167565416) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885902347) (lf 981891930814890000) (lf 7305793462074738245692) (lf 2885902347)) (node (lf 10920940888539839889416) (lf 9150566931048665137180) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 135804116164759) (lf 1004400583371014164) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846119099) (lf 945859281344233480) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 963877534318641198) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 14630469708) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827035) (lf 1004413778718703654) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 8560136003903971360780) (lf 3260675) (lf 3260675))) (node (node (lf 10537361547) (lf 7895963147455695224848) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 1117010363385823308) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 945863679390810175) (lf 16040911047) (lf 16040911047)) (node (lf 3408183) (lf 8707745989688981749780) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 3228009) (lf 7231970447087142141994) (lf 1597575)) (node (lf 15101075617) (lf 963886878691082264) (lf 15101075617) (lf 15101075617)) (node (lf 12322920488879339913230) (lf 860268902083624972) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332403) (lf 1044912086343319560) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887580933094851559428) (lf 963877532842246168) (lf 8560235109484052758588) (lf 9887580933094851559428)) (node (lf 1053944579064422562) (lf 138549740404776) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51133398278219) (lf 990896931314827284) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653501) (lf 1062960569982205960) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1243008891927830532) (lf 14228676684) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 2039977) (lf 123159664394326) (lf 2039977) (lf 2039977)) (node (lf 942147) (lf 1004410480452206634) (lf 942147) (lf 942147)) (node (lf 3293453) (lf 8560199054298754662412) (lf 3293453) (lf 3293453))) (node (node (lf 51129237020685) (lf 7896071233846752313360) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 981902380738756694) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 909835982755938374) (lf 136904835915945) (lf 136904835915945)) (node (lf 3547567) (lf 8707908119275567382548) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3178869) (lf 7231970451485188653106) (lf 10000375941)) (node (lf 15369314469) (lf 1134990677303492632) (lf 15369314469) (lf 15369314469)) (node (lf 12470512453668770955282) (lf 882810539720867852) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147447) (lf 882795691481792520) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301723143) (lf 1135014318951071772) (lf 8707773037675025088580) (lf 5301723143)) (node (lf 7583686697) (lf 100067235512366) (lf 7583686697) (lf 7583686697)) (node (lf 68725987057755) (lf 860290893927120932) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 7453151215494289850380) (lf 2105567) (lf 2105567))) (node (node (lf 14295408773) (lf 123159530987616) (lf 14295408773) (lf 14295408773)) (node (lf 103916399583387) (lf 1008922876441264174) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990819) (lf 882803389875388466) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 8560036929110215540756) (lf 3359007) (lf 3359007))) (node (node (lf 121508719730837) (lf 8043483061248158040088) (lf 121508719730837) (lf 121508719730837)) (node (lf 98531217821735768159698950) (lf 9298167937122211463254) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 945866985240674378) (lf 15906726091) (lf 15906726091)) (node (lf 3375437) (lf 7231970443788607258660) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 8117459203021131530290) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 138548935098396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120960574963908) (lf 1044912086343999500) (lf 120960574963908) (lf 120960574963908)) (node (lf 8121131113) (lf 990885382684229640) (lf 8121131113) (lf 8121131113))) (node (node (lf 1140957193) (lf 15033720928) (lf 1044943972986585158) (lf 1140957193)) (node (lf 8929061901273685835922) (lf 12482871354) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103053766813) (lf 1044925280483532836) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 7305676342096147333132) (lf 8658034801) (lf 8658034801))) (node (node (lf 7896026202252887867526) (lf 1135030264486920288) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559227) (lf 1008922877649223744) (lf 12953559227) (lf 12953559227)) (node (lf 15638241445) (lf 1004410481660166204) (lf 15638241445) (lf 15638241445)) (node (lf 3326247) (lf 7453286327881157722132) (lf 3326247) (lf 3326247))) (node (node (lf 1564833) (lf 105563317338136) (lf 1564833) (lf 1564833)) (node (lf 58829979623499) (lf 91265840758792) (lf 58829979623499) (lf 58829979623499)) (node (lf 13429788193594314408012) (lf 1062964968028889170) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3178841) (lf 891802893958037540) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 90119) (lf 3473761) (lf 8117414160427787976742) (lf 90119)) (node (lf 4362346513) (lf 9150449835259330035736) (lf 4362346513) (lf 4362346513)) (node (lf 51132458639373) (lf 120952655151112) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856946281) (lf 129750157590623) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476770955) (lf 1135014318145765392) (lf 8560172059089269456956) (lf 11476770955)) (node (lf 15637749925) (lf 95668786282536) (lf 15637749925) (lf 15637749925)) (node (lf 1108007568553951382) (lf 882810540257738772) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727732084797) (lf 103361878130696) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12013723795) (lf 1116999921649516590) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 16912449612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 1004423674323501094) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326211) (lf 7453367388276404027404) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 100065222246416) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601568) (lf 1135026961187029068) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 990899676537126980) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 8560181044298291658772) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 8560136020396645777450) (lf 7158066364012550996100)) (node (lf 352291) (lf 8043744270026546003992) (lf 352291) (lf 352291)) (node (lf 16040714439) (lf 738667311078342668) (lf 16040714439) (lf 16040714439)) (node (lf 16846315731) (lf 747678904554258440) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887797112474236461060) (lf 1116999920173121560) (lf 990895279899902012) (lf 9887797112474236461060)) (node (lf 1433647) (lf 1134999473396219944) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357895706) (lf 1044916484390510612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606910140) (lf 115456506216456) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10537312403) (lf 13087146060) (lf 10537312403) (lf 10537312403)) (node (lf 16711688345) (lf 14630649946) (lf 16711688345) (lf 16711688345)) (node (lf 1925349) (lf 909832139498405930) (lf 1925349) (lf 1925349)) (node (lf 3391763) (lf 8707809035685718540300) (lf 3391763) (lf 3391763))) (node (node (lf 85837127663781805736280084) (lf 963886878154211344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940561512599404548) (lf 1117012568583372890) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241449) (lf 1004418178912763974) (lf 15638241449) (lf 15638241449)) (node (lf 3260741) (lf 8707610890496253411364) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 3309941) (lf 8560136024794692288562) (lf 13221666949)) (node (lf 30239724216359) (lf 8264898035527627112476) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605361361107) (lf 891789698409218060) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130803) (lf 1062939679260966920) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745239183) (lf 13087604776) (lf 945863681672626244) (lf 11745239183)) (node (lf 4362412049) (lf 14228504622) (lf 4362412049) (lf 4362412049)) (node (lf 68725718605853) (lf 1004410480049553444) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 8707529812508821061644) (lf 2056415) (lf 2056415))) (node (node (lf 5838675991) (lf 981902379597906006) (lf 5838675991) (lf 5838675991)) (node (lf 7010609527555859234970) (lf 9150548926545760272430) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 909832140035276850) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 6936741465019331723284) (lf 3490079) (lf 3490079))) (node (node (lf 8117414157133615939732) (lf 92369177608216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15503909063) (lf 9298276025712291807322) (lf 15503909063) (lf 15503909063)) (node (lf 16846250187) (lf 1004423676739420234) (lf 16846250187) (lf 16846250187)) (node (lf 3408207) (lf 8707709969688055742500) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13745036271623) (lf 3539327) (lf 8560199075189475590194) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 116558702149660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990909030104334484) (lf 76973599350796) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056315) (lf 846774590507466760) (lf 2056315) (lf 2056315))) (node (node (lf 10805715085) (lf 16643981347) (lf 8560280153176907939914) (lf 10805715085)) (node (lf 12685041829) (lf 12483166266) (lf 12685041829) (lf 12685041829)) (node (lf 139103053717661) (lf 1062939679261450276) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657969217) (lf 7231925394598193938444) (lf 8657969217) (lf 8657969217))) (node (node (lf 1677893641) (lf 83572547584016) (lf 1677893641) (lf 1677893641)) (node (lf 139100906021021) (lf 9150593972437638709312) (lf 139100906021021) (lf 139100906021021)) (node (lf 1062977070777794724) (lf 1004423675799896124) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3244331) (lf 8707664924895688933396) (lf 3244331) (lf 3244331))) (node (node (lf 1564827) (lf 117657945423896) (lf 1564827) (lf 1564827)) (node (lf 99740291233316286277107722) (lf 105015306240008) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554371817700) (lf 115456506323026) (lf 138554371817700) (lf 138554371817700)) (node (lf 3342681) (lf 8707773020082839044132) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286739) (lf 3162467) (lf 882796794214907942) (lf 286739)) (node (lf 10805813393) (lf 1008889885857775640) (lf 10805813393) (lf 10805813393)) (node (lf 12249124496039062568972) (lf 127550328922120) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8657969257) (lf 765688905285599240) (lf 8657969257) (lf 8657969257))) (node (node (lf 11476885643) (lf 878297595049787416) (lf 8117459208518689669180) (lf 11476885643)) (node (lf 10994736881380318601250) (lf 11274911784) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6510272537) (lf 891794096455729172) (lf 6510272537) (lf 6510272537)) (node (lf 68727329366077) (lf 1044942872669356040) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161436819) (lf 107214598438966) (lf 14161436819) (lf 14161436819)) (node (lf 2039991) (lf 136353267253326) (lf 2039991) (lf 2039991)) (node (lf 843877) (lf 1062954526560845862) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 8707745985290935238668) (lf 3227913) (lf 3227913))) (node (node (lf 8043618171440365453450) (lf 113259361976336) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 981901280824475726) (lf 1597507) (lf 1597507)) (node (lf 62129454243881) (lf 1044957722250641476) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178813) (lf 8560199058696801173524) (lf 3178813) (lf 3178813)))) (node (node (node (lf 2483101701) (lf 3309933) (lf 8707746001783609655338) (lf 2483101701)) (node (lf 1400995) (lf 9298122867041077215256) (lf 1400995) (lf 1400995)) (node (lf 1695889) (lf 860280996711710732) (lf 1695889) (lf 1695889)) (node (lf 68727597867123) (lf 891794094777597960) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 79174300680324) (lf 107212853313564) (lf 7453376426261984362564) (lf 79174300680324)) (node (lf 131403384971431) (lf 116559507750952) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410684874907) (lf 105013293514772) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060608667254972) (lf 1062977062656868360) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 10537345173) (lf 116562058567758) (lf 10537345173) (lf 10537345173)) (node (lf 33539064487979) (lf 138553498501216) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 1044928579018416170) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 1044912087149379596) (lf 3277077) (lf 3277077))) (node (node (lf 103914386186381) (lf 9298122862643030704144) (lf 103914386186381) (lf 103914386186381)) (node (lf 14295801989) (lf 1135030265627770976) (lf 14295801989) (lf 14295801989)) (node (lf 7315742795) (lf 1044943978019749958) (lf 7315742795) (lf 7315742795)) (node (lf 3211591) (lf 7231925407792333471780) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 7453367409167124955186) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 10469605404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043744303020015894674) (lf 1004413776973873164) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880279) (lf 1044926379994693640) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 12886237248) (lf 8707908145663846449220) (lf 11745222791)) (node (lf 1369155863667130408) (lf 138550143057966) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 68725718491165) (lf 909832139095752740) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023615) (lf 7305649320498383061004) (lf 2023615) (lf 2023615))) (node (node (lf 10268893319) (lf 1117010368419266646) (lf 10268893319) (lf 10268893319)) (node (lf 9224227823600260169882) (lf 954868686601584698) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 1004423675128807474) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 7748398204264028389396) (lf 3227941) (lf 3227941))) (node (node (lf 270363) (lf 7600815246673852039192) (lf 270363) (lf 270363)) (node (lf 15637995717) (lf 122604941836296) (lf 15637995717) (lf 15637995717)) (node (lf 1941613) (lf 1062960569982378058) (lf 1941613) (lf 1941613)) (node (lf 3539279) (lf 7748515306650433257508) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9740061023700435124228) (lf 13087408144) (lf 8707809056576439468082) (lf 9740061023700435124228)) (node (lf 57727112241189) (lf 1116978477548535836) (lf 57727112241189) (lf 57727112241189)) (node (lf 7986667603) (lf 1004392886789505044) (lf 7986667603) (lf 7986667603)) (node (lf 16980599027) (lf 945853783786012680) (lf 16980599027) (lf 16980599027))) (node (node (lf 1812111379) (lf 16912769148) (lf 1062960570519355466) (lf 1812111379)) (node (lf 1351829) (lf 113262583201856) (lf 1351829) (lf 1351829)) (node (lf 1135030266232520860) (lf 860280998456541222) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050817) (lf 8560090967907697573900) (lf 17249050817) (lf 17249050817))) (node (node (lf 10805780629) (lf 7895891089861657165840) (lf 10805780629) (lf 10805780629)) (node (lf 16980091037) (lf 981897974504865868) (lf 16980091037) (lf 16980091037)) (node (lf 7047274535) (lf 1044957721713770556) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 7748479269057321205780) (lf 3211569) (lf 3211569))) (node (node (lf 1826967) (lf 136349643374616) (lf 1826967) (lf 1826967)) (node (lf 1053962173398212802) (lf 107758515421192) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16913375460) (lf 1044957723861254236) (lf 16913375460) (lf 16913375460)) (node (lf 3473755) (lf 945846089486581796) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 7231925411090868355114) (lf 1204357)) (node (lf 12953329817) (lf 7896134288639582126104) (lf 12953329817) (lf 12953329817)) (node (lf 61028197556295) (lf 129757338238984) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255348851) (lf 891789696731021320) (lf 8255348851) (lf 8255348851))) (node (node (lf 15944059559947) (lf 107212584878104) (lf 8117477222917199183932) (lf 15944059559947)) (node (lf 129205167055019) (lf 119858042454056) (lf 129205167055019) (lf 129205167055019)) (node (lf 189122443132952) (lf 1004413777510744084) (lf 189122443132952) (lf 189122443132952)) (node (lf 139105067180253) (lf 1062958370958917640) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10182728842672787832836) (lf 1008913531397734458) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581225) (lf 1736816) (lf 1581225) (lf 1581225)) (node (lf 876647) (lf 122606687518758) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 8707754992490189996044) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 123154966773776) (lf 18143888187405) (lf 18143888187405)) (node (lf 680003) (lf 963883577471844430) (lf 680003) (lf 680003)) (node (lf 13282196222757368004648) (lf 107764958265412) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375425) (lf 945837293393559572) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3441009) (lf 8560199070791429079082) (lf 4630618117)) (node (lf 1315106069458231330) (lf 1008889886931681304) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1728595) (lf 801717705861644300) (lf 1728595) (lf 1728595)) (node (lf 1675405039932162148) (lf 81371645247496) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1171471) (lf 981891931620196380) (lf 891820486144081988) (lf 1171471)) (node (lf 1071961176664260750) (lf 9150548923247225389096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029609626) (lf 1004393987374891044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 6567707499954620760076) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14295441557) (lf 1117005970372755534) (lf 14295441557) (lf 14295441557)) (node (lf 32439015923739) (lf 954865387261345838) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 122606955954218) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 8560027921910960783380) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638221) (lf 85772107743256) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027736550504854511682) (lf 9150566962934502342742) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255266859) (lf 1062972120894373958) (lf 8255266859) (lf 8255266859)) (node (lf 3342663) (lf 8117369123332002562084) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764852231) (lf 3506557) (lf 8707746006181656166450) (lf 4764852231)) (node (lf 127004935774343) (lf 119857237147676) (lf 127004935774343) (lf 127004935774343)) (node (lf 121510330785989) (lf 990868890211549196) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 846770192460890120) (lf 2039929) (lf 2039929))) (node (node (lf 9346855575561) (lf 1597516) (lf 8707773038774536716358) (lf 9346855575561)) (node (lf 11289920815357025861650) (lf 12214730806) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 139103322218715) (lf 1004418176631062564) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067577) (lf 8560027917512914272268) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429642899) (lf 1117012567442522202) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 9298167921729048674362) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 105015306780722) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 765693308298412052) (lf 3162407) (lf 3162407))) (node (node (lf 86441664369572614215221262) (lf 9150341748868272947224) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 105014366601224) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 1004423677276291154) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277139) (lf 882795694703280164) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1138699) (lf 107212048007184) (lf 990889782341763122) (lf 1138699)) (node (lf 2751766537) (lf 1135023664799907868) (lf 2751766537) (lf 2751766537)) (node (lf 7986667543) (lf 1004396185324437524) (lf 7986667543) (lf 7986667543)) (node (lf 16846315739) (lf 97864319909896) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422773267) (lf 878307492130979886) (lf 1062970466124005468) (lf 3422773267)) (node (lf 11437260579116744491030) (lf 123158187999296) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 778331) (lf 882810541465698342) (lf 778331) (lf 778331)) (node (lf 1157563659344150720) (lf 7305757406889440149516) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 6107144219) (lf 6198808649475800924176) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 138552693194828) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 1004411581708681284) (lf 16040927463) (lf 16040927463)) (node (lf 3227955) (lf 846758101591228436) (lf 3227955) (lf 3227955))) (node (node (lf 1318945) (lf 8043564126041450856472) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 122608834625544) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 120954064461916) (lf 7584210991) (lf 7584210991)) (node (lf 3244381) (lf 8707908128071660404772) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 7231970444888118886438) (lf 90117)) (node (lf 2214797329) (lf 954868684319883288) (lf 2214797329) (lf 2214797329)) (node (lf 51132458688525) (lf 115455096930312) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911023) (lf 127551134302303) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033517067) (lf 1008913528579162128) (lf 7453367414664683094076) (lf 5033517067)) (node (lf 11342766245) (lf 9298140883638609985564) (lf 11342766245) (lf 11342766245)) (node (lf 135804116066455) (lf 846758098034458644) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 990895278289027080) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10403094675) (lf 981891932828155950) (lf 10403094675) (lf 10403094675)) (node (lf 12282388647) (lf 15033172044) (lf 12282388647) (lf 12282388647)) (node (lf 1827031) (lf 945860936248999974) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 8707709956493916209164) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 756683909751963664) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 1135024762163740748) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 945863686705791044) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 882786898610257940) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3260777) (lf 7305757423382114566186) (lf 1204363)) (node (lf 8265006124671490523280) (lf 1008922874964869144) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13893198023) (lf 666609717040283660) (lf 13893198023) (lf 13893198023)) (node (lf 7718199347) (lf 1062926485121237000) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887797105876965343236) (lf 981891931351760920) (lf 945859283626115132) (lf 9887797105876965343236)) (node (lf 1053937981793255562) (lf 8264961092519480180776) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 67626072629275) (lf 990873288258060308) (lf 67626072629275) (lf 67626072629275)) (node (lf 141304224522429) (lf 111058459639816) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86321931657363) (lf 117660831105100) (lf 86321931657363) (lf 86321931657363)) (node (lf 2039961) (lf 14362214486) (lf 2039961) (lf 2039961)) (node (lf 942115) (lf 891817740988891178) (lf 942115) (lf 942115)) (node (lf 3326221) (lf 8707773006888699510796) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569877) (lf 9298023783451228373008) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 1008923978503028822) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 1004413780866187334) (lf 15638257833) (lf 15638257833)) (node (lf 3178821) (lf 1044916485195890708) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 3195253) (lf 7305757427780161077298) (lf 11074117765)) (node (lf 15369281669) (lf 9298275989428408090648) (lf 15369281669) (lf 15369281669)) (node (lf 120410953392339) (lf 882782499154460684) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986896951) (lf 891802890870751240) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301985295) (lf 11274616867) (lf 909834884653596740) (lf 5301985295)) (node (lf 4362461201) (lf 102266258800686) (lf 4362461201) (lf 4362461201)) (node (lf 53332555816989) (lf 1004406082002976804) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 7748299120674179547148) (lf 2105535) (lf 2105535))) (node (node (lf 7822122132367603810436) (lf 14228676720) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 138001394393259) (lf 1117009267498352686) (lf 138001394393259) (lf 138001394393259)) (node (lf 1597603) (lf 1004410480989077554) (lf 1597603) (lf 1597603)) (node (lf 3408159) (lf 8707610881700160389140) (lf 3408159) (lf 3408159))) (node (node (lf 121508719730829) (lf 8264843990133075312664) (lf 121508719730829) (lf 121508719730829)) (node (lf 14430101703) (lf 1117010363386036310) (lf 14430101703) (lf 14430101703)) (node (lf 15906726059) (lf 945866978798223434) (lf 15906726059) (lf 15906726059)) (node (lf 3391821) (lf 7453331372673524531236) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 8560181060790966075442) (lf 13355901063)) (node (lf 8486322024707362447522) (lf 954865386053386268) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 990909030104334484) (lf 1044957718492545036) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130793) (lf 1044928579017981960) (lf 16712130793) (lf 16712130793))) (node (node (lf 2214731785) (lf 15033983072) (lf 1062958371496099910) (lf 2214731785)) (node (lf 1548467) (lf 113262180548666) (lf 1548467) (lf 1548467)) (node (lf 139103322218709) (lf 1044957720103157796) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034785) (lf 8560054939110678544396) (lf 8658034785) (lf 8658034785))) (node (node (lf 1253401) (lf 136352529055856) (lf 1253401) (lf 1253401)) (node (lf 139101174472891) (lf 1117009268706312256) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676933) (lf 891816085010505788) (lf 15906676933) (lf 15906676933)) (node (lf 3375401) (lf 7748434233061047418900) (lf 3375401) (lf 3375401))) (node (node (lf 1826977) (lf 10201169944) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385855918146) (lf 122606686879752) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429788191944845590604) (lf 1062972121699680338) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3211609) (lf 7748542328248197529636) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 155655) (lf 3490145) (lf 8560136018197622521894) (lf 155655)) (node (lf 6509830161) (lf 9298023787849274884120) (lf 6509830161) (lf 6509830161)) (node (lf 59928551661581) (lf 122610311200776) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211053) (lf 129757338304620) (lf 7584211053) (lf 7584211053))) (node (node (lf 13624254603) (lf 878287699444989976) (lf 8707746011679214305340) (lf 13624254603)) (node (lf 127554691580068) (lf 100066832859176) (lf 127554691580068) (lf 127554691580068)) (node (lf 1108007568553853078) (lf 882786897200971796) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889558125) (lf 909834881834975240) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161207443) (lf 1135014320159031342) (lf 14161207443) (lf 14161207443)) (node (lf 1581239) (lf 119860592590926) (lf 1581239) (lf 1581239)) (node (lf 17248821469) (lf 1044940128051331110) (lf 17248821469) (lf 17248821469)) (node (lf 3350935) (lf 7748515293456293724172) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 102264245534736) (lf 12550627467) (lf 12550627467)) (node (lf 12953559201) (lf 1117015860944044108) (lf 12953559201) (lf 12953559201)) (node (lf 9076870068535266164902) (lf 1004423676336767044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440955) (lf 8707754996888236507156) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3195245) (lf 8707709972986590625834) (lf 1089541)) (node (lf 417827) (lf 8265105198911463276568) (lf 417827) (lf 417827)) (node (lf 13893165199) (lf 1004392886252634124) (lf 13893165199) (lf 13893165199)) (node (lf 16846315699) (lf 801722100888010760) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321394720907) (lf 1135014318682636312) (lf 8707908141265799938108) (lf 86321394720907)) (node (lf 3154468903) (lf 8265069178910537269288) (lf 3154468903) (lf 3154468903)) (node (lf 121510733439179) (lf 1044957719029415956) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 1044956066809085960) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 117108525670547) (lf 136352529055820) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711491737) (lf 136354072559706) (lf 16711491737) (lf 16711491737)) (node (lf 1990885) (lf 1004413778987139114) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 8560280119092047478796) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736280076) (lf 8265105194513416765456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459221259480481796) (lf 1135026967092887642) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712016041) (lf 990900782491205702) (lf 16712016041) (lf 16712016041)) (node (lf 3293509) (lf 747687705881919524) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221798021) (lf 3342709) (lf 8707709977384637136946) (lf 13221798021)) (node (lf 30239321546759) (lf 95667980976156) (lf 30239321546759) (lf 30239321546759)) (node (lf 120410819158163) (lf 1004411577950584844) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130791) (lf 90167738400776) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892722831) (lf 11678277678) (lf 8560280149878373056580) (lf 13892722831)) (node (lf 7583834153) (lf 123156980039726) (lf 7583834153) (lf 7583834153)) (node (lf 68725987057741) (lf 891817740586237988) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056383) (lf 666609718449569804) (lf 2056383) (lf 2056383))) (node (node (lf 5838659603) (lf 1008923977362178134) (lf 5838659603) (lf 5838659603)) (node (lf 9224227824150620029098) (lf 9150566940944269787182) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 945860937054306354) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 7231889370199221420052) (lf 3522847) (lf 3522847))) (node (node (lf 8117414157133615939724) (lf 6715371531134182948888) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14430036103) (lf 1117015860944175200) (lf 14430036103) (lf 14430036103)) (node (lf 16846250155) (lf 1044946171204460618) (lf 16846250155) (lf 16846250155)) (node (lf 3440975) (lf 846766897684250660) (lf 3440975) (lf 3440975)))) (node (node (node (lf 22541666230281) (lf 878285499884830736) (lf 909824989048946738) (lf 22541666230281)) (node (lf 1384489) (lf 963856087936237596) (lf 1384489) (lf 1384489)) (node (lf 120960574849172) (lf 122604942688268) (lf 120960574849172) (lf 120960574849172)) (node (lf 8389615707) (lf 882803388063301640) (lf 8389615707) (lf 8389615707))) (node (node (lf 87970662170764) (lf 16644333688) (lf 8707854105766852788298) (lf 87970662170764)) (node (lf 12685041813) (lf 136351925076026) (lf 12685041813) (lf 12685041813)) (node (lf 1135030266232520916) (lf 105014367256612) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8657838145) (lf 7305712370893166362636) (lf 8657838145) (lf 8657838145))) (node (node (lf 2214797321) (lf 6420151563962208682000) (lf 2214797321) (lf 2214797321)) (node (lf 12953559197) (lf 1135012667536048192) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 1044938474622804028) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 801722105317441556) (lf 3309867) (lf 3309867))) (node (node (lf 1826971) (lf 119856968712216) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 122607492284424) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906717924) (lf 122609640308818) (lf 15906717924) (lf 15906717924)) (node (lf 3359067) (lf 909817292467552292) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 8560280133385698639910) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 1116976278525280280) (lf 12953329821) (lf 12953329821)) (node (lf 12249124504285601153036) (lf 127558314950664) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13577380161132323242088) (lf 801717702841434120) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624369291) (lf 878301993096364056) (lf 8560181066288524214332) (lf 13624369291)) (node (lf 10994736874783047434250) (lf 113260972589096) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8120885273) (lf 1004411578487455764) (lf 8120885273) (lf 8120885273)) (node (lf 68727329235005) (lf 1062957271447273480) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1220629) (lf 1116999922186387510) (lf 1220629) (lf 1220629)) (node (lf 12953510041) (lf 138552290541646) (lf 12953510041) (lf 12953510041)) (node (lf 876645) (lf 1062972118746890278) (lf 876645) (lf 876645)) (node (lf 3260681) (lf 882782500563746828) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 14228258832) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 1008922878588747854) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 1062957277017636932) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277117) (lf 8707773011286746021908) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630585349) (lf 3342701) (lf 8560181056392919564330) (lf 4630585349)) (node (lf 1466531) (lf 8265123213309972791320) (lf 1466531) (lf 1466531)) (node (lf 15101190289) (lf 765688908842614796) (lf 15101190289) (lf 15101190289)) (node (lf 13724936103172250681444) (lf 990873288056143880) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 85771571798154) (lf 927848736091652124) (lf 7748524331441874059332) (lf 85771571798154)) (node (lf 131403384938639) (lf 1117009267095699496) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675210) (lf 122605479559188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 127551134302216) (lf 1056891) (lf 1056891))) (node (node (lf 117108525703317) (lf 963883583041880142) (lf 117108525703317) (lf 117108525703317)) (node (lf 67624059232307) (lf 16643981424) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990887) (lf 1044957720505810986) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 1062926485658894348) (lf 3293461) (lf 3293461))) (node (node (lf 121506572230797) (lf 9150593946049359642640) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 136353669906544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742763) (lf 1044943972181205062) (lf 7315742763) (lf 7315742763)) (node (lf 3227975) (lf 7305712384087305895972) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 7748515314347014651954) (lf 2617319431)) (node (lf 100617059377319) (lf 113260167282716) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929188018558074372242) (lf 945860934504169484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 1062940778772611080) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 12885450816) (lf 1044942873474957380) (lf 13892706439)) (node (lf 1369155862459121680) (lf 105565330604086) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 12839492374438441861196) (lf 1004413778584485924) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1958111) (lf 7453223273088327909388) (lf 1958111) (lf 1958111))) (node (node (lf 12282175639) (lf 1135024766928781398) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 1135023666813173818) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 1044940128856637490) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 8117333085738890510356) (lf 3260709) (lf 3260709))) (node (node (lf 270351) (lf 954855490180153368) (lf 270351) (lf 270351)) (node (lf 1908935) (lf 105013292728328) (lf 1908935) (lf 1908935)) (node (lf 68727060930667) (lf 1062972121162809418) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162451) (lf 8117450188125295378468) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9740061028098481635332) (lf 878297594512916496) (lf 945853786067976242) (lf 9740061028098481635332)) (node (lf 2751782921) (lf 1134992876326453276) (lf 2751782921) (lf 2751782921)) (node (lf 5839151127) (lf 860278798225293332) (lf 5839151127) (lf 5839151127)) (node (lf 16980599019) (lf 990889780730806280) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422724115) (lf 16912449603) (lf 8560280157574954451026) (lf 3422724115)) (node (lf 12684927125) (lf 14228652096) (lf 12684927125) (lf 12684927125)) (node (lf 1135028616763703452) (lf 860285396503117862) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249018081) (lf 8707664920497642422284) (lf 17249018081) (lf 17249018081))) (node (node (lf 87971199107220) (lf 8264825971336519286800) (lf 87971199107220) (lf 87971199107220)) (node (lf 1135012671898730652) (lf 117661971955788) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7449927751) (lf 1062952873400721468) (lf 7449927751) (lf 7449927751)) (node (lf 3244337) (lf 8117414150532183326740) (lf 3244337) (lf 3244337))) (node (node (lf 1564815) (lf 138548666662936) (lf 1564815) (lf 1564815)) (node (lf 981897982089117834) (lf 122608700391432) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 1062970465587028060) (lf 1957999) (lf 1957999)) (node (lf 3490139) (lf 8560280132286187012132) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 8560090984400371990570) (lf 1597573)) (node (lf 15100813465) (lf 8043708241229526974488) (lf 15100813465) (lf 15100813465)) (node (lf 43435743043599) (lf 12818743304) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679251) (lf 909804095508938760) (lf 7852679251) (lf 7852679251))) (node (node (lf 42332338626571) (lf 927848735823216664) (lf 8560199080687033729084) (lf 42332338626571)) (node (lf 129204361715851) (lf 123156577386536) (lf 129204361715851) (lf 129204361715851)) (node (lf 189124053745688) (lf 945860935041040404) (lf 189124053745688) (lf 189124053745688)) (node (lf 139105067180221) (lf 108859436351496) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1243008891927830546) (lf 1116999922454822970) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1581209) (lf 16644735096) (lf 1581209) (lf 1581209)) (node (lf 942183) (lf 860285396771553322) (lf 942183) (lf 942183)) (node (lf 3195149) (lf 891789699818504204) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477269) (lf 9664593936) (lf 33537319477269) (lf 33537319477269)) (node (lf 1614019) (lf 9150548944137946316878) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044840) (lf 107759924928580) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3440961) (lf 8560280123490093989908) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 8707908131370195288106) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 9150593950447406153752) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12470512453668972421186) (lf 1004400582834143244) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1675407238955417700) (lf 747687700647411720) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 3154255887) (lf 1008913529384468508) (lf 7748542345840383574084) (lf 3154255887)) (node (lf 1071961176664227982) (lf 1008898683024703528) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956382669815962) (lf 860280998322323492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 6936642381429482881036) (lf 2105595) (lf 2105595))) (node (node (lf 10537312389) (lf 1135020368882270286) (lf 10537312389) (lf 10537312389)) (node (lf 67623924949035) (lf 1116988373153185838) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 846774590708875314) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 8707601874500905631764) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682637) (lf 7084252369413516525592) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027664488512300269574) (lf 9298140915524447191126) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7181262891) (lf 108864469893190) (lf 7181262891) (lf 7181262891)) (node (lf 3162443) (lf 8560090981101837107236) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 882803391284674610) (lf 4765048839)) (node (lf 100617059360903) (lf 123155772080156) (lf 100617059360903) (lf 100617059360903)) (node (lf 121510330785941) (lf 1004423672578670604) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528440393833) (lf 882798990016725000) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1140973581) (lf 1736899) (lf 8560235114981610897478) (lf 1140973581)) (node (lf 12550856883) (lf 136351656640566) (lf 12550856883) (lf 12550856883)) (node (lf 123709890977949) (lf 990896932388569124) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067569) (lf 8707601870102859120652) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159239) (lf 1135026965952036954) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 963875879145537600) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778560549) (lf 122607492825138) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 6936777493816350752788) (lf 3211559) (lf 3211559))) (node (node (lf 1319067) (lf 95667712540696) (lf 1319067) (lf 1319067)) (node (lf 50033081294923) (lf 90166329114632) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623630630988) (lf 1044950575089516626) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3293523) (lf 7453376408669798318116) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2885787659) (lf 927848735286345744) (lf 8707908135768241799218) (lf 2885787659)) (node (lf 7046766629) (lf 8043744272225569259548) (lf 7046766629) (lf 7046766629)) (node (lf 103367511432038389123694614) (lf 801722101760671764) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846315707) (lf 882808885621522440) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570256915) (lf 107214061273134) (lf 1062977063193772136) (lf 5570256915)) (node (lf 11437512784544503578662) (lf 12885819456) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 778327) (lf 1004410480183771174) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 7453331359479384997900) (lf 3162371) (lf 3162371))) (node (node (lf 3959644179) (lf 85771570872336) (lf 3959644179) (lf 3959644179)) (node (lf 516151) (lf 981902372551442508) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 909834889686761540) (lf 16577798375) (lf 16577798375)) (node (lf 3309875) (lf 7453367392674450538516) (lf 3309875) (lf 3309875))) (node (node (lf 2214830105) (lf 8264925054926368129048) (lf 2214830105) (lf 2214830105)) (node (lf 51132458688581) (lf 111063492804616) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449927759) (lf 122610311397468) (lf 7449927759) (lf 7449927759)) (node (lf 3277149) (lf 1044925281288912932) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 7305757421183091310630) (lf 155653)) (node (lf 4362346521) (lf 7896071238244798824472) (lf 4362346521) (lf 4362346521)) (node (lf 59928551710733) (lf 122609640030216) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040714415) (lf 127558315049064) (lf 16040714415) (lf 16040714415))) (node (node (lf 9597722763) (lf 107212048302096) (lf 7748515319844572790844) (lf 9597722763)) (node (lf 128104447402149) (lf 9298167905236374257692) (lf 128104447402149) (lf 128104447402149)) (node (lf 1108007568553951430) (lf 846758100181942292) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 1044938474622779400) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 1008913530592428078) (lf 12013707411) (lf 12013707411)) (node (lf 12282290327) (lf 917580) (lf 12282290327) (lf 12282290327)) (node (lf 1827023) (lf 1004418176765280294) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 846753703544717324) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 9297915697060171284496) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 1008926169741606988) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 945863680263340100) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 7453376399873705295892) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597579) (lf 3309929) (lf 7748479281151949111338) (lf 1597579)) (node (lf 303139) (lf 116558434009112) (lf 303139) (lf 303139)) (node (lf 16040714443) (lf 1004384090159480844) (lf 16040714443) (lf 16040714443)) (node (lf 16577880275) (lf 76973598670856) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887797112474236461066) (lf 1008913529116033048) (lf 8560280145480326545468) (lf 9887797112474236461066)) (node (lf 1053944578863022218) (lf 954865386858692648) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 104575551798932480008470554) (lf 1004423673115541524) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139104127525053) (lf 1044950569250865160) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10268876947) (lf 119859854393420) (lf 10268876947) (lf 10268876947)) (node (lf 12953395353) (lf 136353804124246) (lf 12953395353) (lf 12953395353)) (node (lf 106994141370981130044981282) (lf 891806191083634730) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408145) (lf 909804098328018956) (lf 3408145) (lf 3408145))) (node (node (lf 51131384569869) (lf 1116971880478769168) (lf 51131384569869) (lf 51131384569869)) (node (lf 1459221259950268482) (lf 1117010369560117334) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16712016101) (lf 945864786217418822) (lf 16712016101) (lf 16712016101)) (node (lf 3195205) (lf 1062930883705405460) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3228021) (lf 7748479285549995622450) (lf 13221601413)) (node (lf 1026913085091496068) (lf 92369446043676) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 133605092925651) (lf 1004410478438940684) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986798647) (lf 990882084149297160) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956875) (lf 11275624488) (lf 8560235113882099269700) (lf 9731956875)) (node (lf 7583834159) (lf 105564793733166) (lf 7583834159) (lf 7583834159)) (node (lf 68725718605901) (lf 882810541331480612) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056439) (lf 8117234002149041668108) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 136353670520952) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 8043744282121173909550) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 891817741525762098) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 747678909788897300) (lf 3440927) (lf 3440927))) (node (node (lf 6936696433977169445004) (lf 9150287705672744402968) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15503843527) (lf 9150593986731289870426) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 1004418179181199434) (lf 16040943819) (lf 16040943819)) (node (lf 3539277) (lf 8117414159328276348964) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 891810590539431986) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 9297996768450533867548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120960574963860) (lf 1062926485121916940) (lf 120960574963860) (lf 120960574963860)) (node (lf 17249018089) (lf 1062942977795899400) (lf 17249018089) (lf 17249018089))) (node (node (lf 10035172900632860393480) (lf 1335408) (lf 8560235117180634153034) (lf 10035172900632860393480)) (node (lf 1466533) (lf 119859250413626) (lf 1466533) (lf 1466533)) (node (lf 123709890928797) (lf 1062939679261188132) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658034753) (lf 8707628891700623392780) (lf 8658034753) (lf 8658034753))) (node (node (lf 1677910037) (lf 1135043458626453624) (lf 1677910037) (lf 1677910037)) (node (lf 12685107357) (lf 8265105220901695832128) (lf 12685107357) (lf 12685107357)) (node (lf 15906676901) (lf 891817742196850748) (lf 15906676901) (lf 15906676901)) (node (lf 3162411) (lf 8117369114535909539860) (lf 3162411) (lf 3162411))) (node (node (lf 1269911) (lf 113259898847256) (lf 1269911) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 105014769303560) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429788193594314358860) (lf 115456506216511) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3277145) (lf 8117477209723059650596) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 8707709970787567370278) (lf 155659)) (node (lf 6510092321) (lf 963853888912982040) (lf 6510092321) (lf 6510092321)) (node (lf 59929625468941) (lf 127550328659976) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584194665) (lf 666609712007053320) (lf 7584194665) (lf 7584194665))) (node (node (lf 11476787339) (lf 10939990040) (lf 882808888842813500) (lf 11476787339)) (node (lf 1400875) (lf 102265856147496) (lf 1400875) (lf 1400875)) (node (lf 9076798001593970114710) (lf 1004410478975811604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889558077) (lf 945863679390810120) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12013756563) (lf 116561320263734) (lf 12013756563) (lf 12013756563)) (node (lf 1499305) (lf 123159127523406) (lf 1499305) (lf 1499305)) (node (lf 15101304993) (lf 1044926379995160614) (lf 15101304993) (lf 15101304993)) (node (lf 3178761) (lf 8117450174931155845132) (lf 3178761) (lf 3178761))) (node (node (lf 14698111115) (lf 105562780467216) (lf 14698111115) (lf 14698111115)) (node (lf 17248559293) (lf 1135030259721961548) (lf 17248559293) (lf 17248559293)) (node (lf 1908841) (lf 1044942872669356095) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 891794097865015316) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3244397) (lf 7453367404769078444074) (lf 872488965)) (node (lf 1351843) (lf 963853890657894424) (lf 1351843) (lf 1351843)) (node (lf 8781650092016033906830) (lf 860278797688422412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 846758097832804360) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720901) (lf 10940022812) (lf 1044938475428446268) (lf 86321394720901)) (node (lf 91277957943849737030778894) (lf 963886879764824104) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 138003542139083) (lf 1062930883168428052) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513899808129212) (lf 1062970465587003400) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14295408787) (lf 138546787221539) (lf 14295408787) (lf 14295408787)) (node (lf 1116998272919339160) (lf 15033303136) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 1876163) (lf 945860936517435434) (lf 1876163) (lf 1876163)) (node (lf 3195157) (lf 8707854071681992327180) (lf 3195157) (lf 3195157))) (node (node (lf 86322065875085) (lf 963849492611383312) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940561512599404548) (lf 123159530307680) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117020816129425576) (lf 990900776048754758) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3342661) (lf 8560054952304818077732) (lf 3342661) (lf 3342661)))) (node (node (node (lf 882795696851353733) (lf 3252619) (lf 846774594265645106) (lf 882795696851353733)) (node (lf 56628540153895) (lf 100066027552796) (lf 56628540153895) (lf 56628540153895)) (node (lf 133605092909203) (lf 909832137485139980) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130775) (lf 846767993437601800) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222795) (lf 12215148598) (lf 8707854102468317904964) (lf 11745222795)) (node (lf 7583637521) (lf 11677859886) (lf 7583637521) (lf 7583637521)) (node (lf 53332555702301) (lf 891802892548751396) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023663) (lf 6936714439023520940044) (lf 2023663) (lf 2023663))) (node (node (lf 5838921751) (lf 117660831318102) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 9150593962542034059310) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 1004418177570586674) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 7305676346494193844244) (lf 3178789) (lf 3178789))) (node (node (lf 8117414155484147122316) (lf 6862945483724127797272) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486466157489704943750) (lf 105012755791880) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 1044957722653294666) (lf 15772246187) (lf 15772246187)) (node (lf 3457359) (lf 7305793448880598712356) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79790579942186610048679940) (lf 878287698908119056) (lf 8117513246216660074546) (lf 79790579942186610048679940)) (node (lf 2751782949) (lf 981870486714155036) (lf 2751782949) (lf 2751782949)) (node (lf 1761367) (lf 860277698713649172) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 891810587452260360) (lf 8389615675) (lf 8389615675))) (node (node (lf 1204243) (lf 16643981379) (lf 8707908148962381332554) (lf 1204243)) (node (lf 1548453) (lf 138550948364346) (lf 1548453) (lf 1548453)) (node (lf 1008927827197329564) (lf 90167738884132) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249050873) (lf 7748434228663000907788) (lf 17249050873) (lf 17249050873))) (node (node (lf 10330320810210796666888) (lf 6715299469142098378768) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16980123837) (lf 116562057609292) (lf 16980123837) (lf 16980123837)) (node (lf 7986815079) (lf 1044940129527726140) (lf 7986815079) (lf 7986815079)) (node (lf 3326251) (lf 7231970434992514236436) (lf 3326251) (lf 3326251))) (node (node (lf 1237135) (lf 123155503644696) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 103358321360904) (lf 129207314800843) (lf 129207314800843)) (node (lf 16913375466) (lf 1044956072647655516) (lf 16913375466) (lf 16913375466)) (node (lf 3391835) (lf 8560235096289913225252) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 8707908129171172032550) (lf 1106053)) (node (lf 15100813469) (lf 1134990677303197720) (lf 15100813469) (lf 15100813469)) (node (lf 12249124504285601103884) (lf 129755190755336) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1990771) (lf 846753699786227720) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 878304192119652376) (lf 891816088097570876) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 14228455464) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8120967193) (lf 909832138022010900) (lf 8120967193) (lf 8120967193)) (node (lf 68726792364093) (lf 107759924707336) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944596496403) (lf 116561320296506) (lf 15944596496403) (lf 15944596496403)) (node (lf 16711688375) (lf 14631469146) (lf 16711688375) (lf 16711688375)) (node (lf 942181) (lf 105014501474342) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 7453376395475658784780) (lf 3293449) (lf 3293449))) (node (node (lf 33537051025429) (lf 117657408552976) (lf 33537051025429) (lf 33537051025429)) (node (lf 581699) (lf 1135023668155351118) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 1062957271447494724) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309885) (lf 909808496374530068) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 8707755008982864412714) (lf 1409392645)) (node (lf 1351717) (lf 9150566928849641881624) (lf 1351717) (lf 1351717)) (node (lf 1843345) (lf 1004396184787566604) (lf 1843345) (lf 1843345)) (node (lf 13724936103172250681444) (lf 1044916484389896200) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 85771370446980) (lf 116561320050716) (lf 8117459212916736180292) (lf 85771370446980)) (node (lf 855780147877691534) (lf 1135023665605214248) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191345281055680184474) (lf 860278799299035172) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 129750157590536) (lf 1007735) (lf 1007735))) (node (node (lf 10268876933) (lf 1008919579315667022) (lf 10268876933) (lf 10268876933)) (node (lf 67624059232299) (lf 16912449648) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892547) (lf 105014769909802) (lf 1892547) (lf 1892547)) (node (lf 3326229) (lf 6125057704176870785044) (lf 3326229) (lf 3326229))) (node (node (lf 88521223348365) (lf 1134986279256981520) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 8265123247394833252438) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 1044957722384859206) (lf 7449960523) (lf 7449960523)) (node (lf 3260743) (lf 7453286336677250744356) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 8117450195821876772914) (lf 4764803079)) (node (lf 96218610196615) (lf 14228357148) (lf 96218610196615) (lf 96218610196615)) (node (lf 8929206032956583854226) (lf 945832893937762316) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577650871) (lf 91267250044936) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 13087801408) (lf 1062957271984472132) (lf 13892968591)) (node (lf 1466419) (lf 12214435894) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441861148) (lf 945860936114782244) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1958079) (lf 7748371178268217606156) (lf 1958079) (lf 1958079))) (node (node (lf 14429659287) (lf 1008926176385433690) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026781) (lf 8265123232001670463546) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 1044957721042681906) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 8560054943508725055508) (lf 3309861) (lf 3309861))) (node (node (lf 221199) (lf 7895963151853741735960) (lf 221199) (lf 221199)) (node (lf 1908933) (lf 81370235961352) (lf 1908933) (lf 1908933)) (node (lf 62129722712141) (lf 111058459811914) (lf 62129722712141) (lf 62129722712141)) (node (lf 3195219) (lf 8560172045895129923620) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9740061028098951421958) (lf 878301992559493136) (lf 8560280139982768406578) (lf 9740061028098951421958)) (node (lf 7046766631) (lf 7896134290838605381660) (lf 7046766631) (lf 7046766631)) (node (lf 7986667591) (lf 1004393986301149204) (lf 7986667591) (lf 7986667591)) (node (lf 16980599003) (lf 1044932977064558600) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570207763) (lf 16913031292) (lf 8707908158857985982556) (lf 5570207763)) (node (lf 103366039732372) (lf 117660629778496) (lf 103366039732372) (lf 103366039732372)) (node (lf 1135030266232471708) (lf 1004400584578973734) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249018049) (lf 801717707270930444) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 9150269686876188377104) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 119860995244108) (lf 1564735) (lf 1564735)) (node (lf 7986798663) (lf 1062952873400983612) (lf 7986798663) (lf 7986798663)) (node (lf 3162419) (lf 8560136008302017871892) (lf 3162419) (lf 3162419))) (node (node (lf 1826959) (lf 954858788715085848) (lf 1826959) (lf 1826959)) (node (lf 1053955576127045770) (lf 108864469516296) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211047) (lf 1062972122370768988) (lf 7584211047) (lf 7584211047)) (node (lf 3539291) (lf 8707854084876131860516) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 8707664936990316838954) (lf 1138823)) (node (lf 12953329809) (lf 8265069170114444247064) (lf 12953329809) (lf 12953329809)) (node (lf 12322920488879339946054) (lf 7785406472) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852679219) (lf 945832893064773640) (lf 7852679219) (lf 7852679219))) (node (node (lf 42333143932939) (lf 116561320017944) (lf 8707773033276978577468) (lf 42333143932939)) (node (lf 129205167022219) (lf 11275206696) (lf 129205167022219) (lf 129205167022219)) (node (lf 189124053827608) (lf 945837291984273428) (lf 189124053827608) (lf 189124053827608)) (node (lf 139105067049149) (lf 990902974870536200) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1243006692703223812) (lf 107215269527616) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 2040001) (lf 16913170556) (lf 2040001) (lf 2040001)) (node (lf 942187) (lf 882810541734133802) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 7748542315054057996300) (lf 3244301) (lf 3244301))) (node (node (lf 33537319477261) (lf 136349106503696) (lf 33537319477261) (lf 33537319477261)) (node (lf 1630403) (lf 9150566958536455831630) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860028456) (lf 122608700784708) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3506497) (lf 8707854076080038838292) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 1044928579823796266) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 9298167903037351002136) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12470404365078690807826) (lf 846753702135431180) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1675407239156768868) (lf 801730896981164040) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 5301739535) (lf 107212853608476) (lf 8117477227315245695044) (lf 5301739535)) (node (lf 4362461225) (lf 9150593959243499175976) (lf 4362461225) (lf 4362461225)) (node (lf 1810525) (lf 860285396368900132) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 7231790286609372577804) (lf 2105591) (lf 2105591))) (node (node (lf 117108525670533) (lf 117661972848726) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558541550665754) (lf 1135002771931103278) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 846774592856358962) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 738671710534139924) (lf 3490077) (lf 3490077))) (node (node (lf 103914386137229) (lf 702645109854011416) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736546106338197510) (lf 1008923971792142422) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 108859436556358) (lf 16040960235) (lf 16040960235)) (node (lf 3244363) (lf 8707664933691781955620) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 7453376416366379712562) (lf 11208351879)) (node (lf 127005875364007) (lf 10469900316) (lf 127005875364007) (lf 127005875364007)) (node (lf 117112149942421) (lf 1044912086343737356) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147509) (lf 891806189405683720) (lf 8121147509) (lf 8121147509))) (node (node (lf 1140973577) (lf 14362632278) (lf 8560280150977884684358) (lf 1140973577)) (node (lf 12550824083) (lf 138550679928886) (lf 12550824083) (lf 12550824083)) (node (lf 139103053766869) (lf 1004423674189283364) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067553) (lf 738667312487628812) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429642887) (lf 123158389456992) (lf 14429642887) (lf 14429642887)) (node (lf 1423205656064114716) (lf 1116998268757835840) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15906709733) (lf 882810542942093372) (lf 15906709733) (lf 15906709733)) (node (lf 3227943) (lf 7231925398996240449556) (lf 3227943) (lf 3227943))) (node (node (lf 1319063) (lf 100065759117336) (lf 1319063) (lf 1319063)) (node (lf 58829174317131) (lf 122606552645640) (lf 58829174317131) (lf 58829174317131)) (node (lf 13429788193594314408036) (lf 1044950569250971730) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342675) (lf 7748524313849688014884) (lf 3342675) (lf 3342675)))) (node (node (node (lf 5033271307) (lf 116561319952400) (lf 1044932977870307378) (lf 5033271307)) (node (lf 57727112224777) (lf 8265105201110486532124) (lf 57727112224777) (lf 57727112224777)) (node (lf 135804116164807) (lf 860285395295158292) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 891816085010481160) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 927848737299611694) (lf 5570453523) (lf 5570453523)) (node (lf 11437512784544503578646) (lf 136352327729216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778319) (lf 891817740720455718) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 7748479264659274694668) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 7084252365015470014480) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 1008923970718318668) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 909834883244310596) (lf 15638257863) (lf 15638257863)) (node (lf 3326259) (lf 8117450179329202356244) (lf 3326259) (lf 3326259))) (node (node (lf 2214830097) (lf 9150368770466037219352) (lf 2214830097) (lf 2214830097)) (node (lf 59928551710789) (lf 111057050353672) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927727) (lf 1062977062656868447) (lf 7449927727) (lf 7449927727)) (node (lf 3293533) (lf 1062939679798427684) (lf 3293533) (lf 3293533)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 7453331373773036159014) (lf 286725)) (node (lf 6509830169) (lf 8265006119719660945432) (lf 6509830169) (lf 6509830169)) (node (lf 59929625468997) (lf 120959097602056) (lf 59929625468997) (lf 59929625468997)) (node (lf 1076488969238724782) (lf 129755190820972) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403029131) (lf 1116999919636250640) (lf 8117450201319434911804) (lf 10403029131)) (node (lf 15637749927) (lf 9298275991627431346204) (lf 15637749927) (lf 15637749927)) (node (lf 999917328870719638) (lf 1004406080929234964) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727732084845) (lf 1062952873400696840) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161191059) (lf 107214061568046) (lf 14161191059) (lf 14161191059)) (node (lf 16577388711) (lf 16643981388) (lf 16577388711) (lf 16577388711)) (node (lf 1843297) (lf 990896932522786854) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 7305793435686459179020) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 95667175669776) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 1117012562409111628) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 1004418178778546244) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 7748524305053594992660) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3342697) (lf 8117414162626811232298) (lf 1597587)) (node (lf 319523) (lf 1117009266021957656) (lf 319523) (lf 319523)) (node (lf 13893197967) (lf 860277698176778252) (lf 13893197967) (lf 13893197967)) (node (lf 16577880243) (lf 738671705165299720) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887797112474035109892) (lf 107212585173016) (lf 8707854098070271393852) (lf 9887797112474035109892)) (node (lf 8633913991695749628042) (lf 9298023796645367906344) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 104576584825608357357961242) (lf 1044940126843371540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606910172) (lf 1062964968028782600) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 117108257235091) (lf 123158389325900) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711688361) (lf 123159932829786) (lf 16711688361) (lf 16711688361)) (node (lf 1892581) (lf 1004411579963850794) (lf 1892581) (lf 1892581)) (node (lf 3522833) (lf 8560235083095773691916) (lf 3522833) (lf 3522833))) (node (node (lf 85837127537679366701088780) (lf 1134986279256686608) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459208065340948484) (lf 1008926177526284378) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 136904835899561) (lf 945864779774967878) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227973) (lf 8560036937906308562980) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 3277173) (lf 8117414167024857743410) (lf 11074183301)) (node (lf 1368103) (lf 954855490448588828) (lf 1368103) (lf 1368103)) (node (lf 118211795902611) (lf 891817738975625228) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986667575) (lf 1044925280483049480) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 11274838056) (lf 8707809066472044118084) (lf 9731956871)) (node (lf 7583686673) (lf 11677564974) (lf 7583686673) (lf 7583686673)) (node (lf 51133398229021) (lf 882795693293994020) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056431) (lf 8559955859918876213260) (lf 2056431) (lf 2056431))) (node (node (lf 3691192343) (lf 138552693776508) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 8265105211006091182126) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 1004411580500721714) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 6567806583544469602324) (lf 3473695) (lf 3473695))) (node (node (lf 8117288054694580748428) (lf 9297861658262689251352) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13893165191) (lf 9298167939321234718810) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 990902975072010314) (lf 16040943787) (lf 16040943787)) (node (lf 3359055) (lf 8560136017098110894116) (lf 3359055) (lf 3359055)))) (node (node (node (lf 891803995751956615) (lf 3506559) (lf 8117477217419641045042) (lf 891803995751956615)) (node (lf 8486322021408760414342) (lf 8265006121918684200988) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117112082825364) (lf 1062972117002059788) (lf 117112082825364) (lf 117112082825364)) (node (lf 140754200477928) (lf 93466273333256) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 9731956877) (lf 1597552) (lf 8707809069770579001418) (lf 9731956877)) (node (lf 1466517) (lf 123157785346106) (lf 1466517) (lf 1466517)) (node (lf 139103322218653) (lf 1062954526426628132) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657969249) (lf 6936777489418304241676) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214797333) (lf 5756068777307456864272) (lf 2214797333) (lf 2214797333)) (node (lf 16980091067) (lf 9150548936441364922432) (lf 16980091067) (lf 16980091067)) (node (lf 15369543845) (lf 1004413780195098684) (lf 15369543845) (lf 15369543845)) (node (lf 3195179) (lf 8560090972305744085012) (lf 3195179) (lf 3195179))) (node (node (lf 1269903) (lf 14228324376) (lf 1269903) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 122606955347976) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 138554371817700) (lf 115461539659858) (lf 138554371817700) (lf 138554371817700)) (node (lf 3293529) (lf 8560199067492894195748) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 548875) (lf 3539297) (lf 8707745999584586399782) (lf 548875)) (node (lf 10805813401) (lf 981868287690899480) (lf 10805813401) (lf 10805813401)) (node (lf 12249124504285601153092) (lf 127556167467016) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8657969261) (lf 747674506507681800) (lf 8657969261) (lf 8657969261))) (node (node (lf 13624270987) (lf 13087473688) (lf 7453376421863937851452) (lf 13624270987)) (node (lf 10994520702000933650442) (lf 105564391079976) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8120967255) (lf 891817739512496148) (lf 8120967255) (lf 8120967255)) (node (lf 68727329366109) (lf 990899676335603720) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161240211) (lf 1008913531129298998) (lf 14161240211) (lf 14161240211)) (node (lf 1499289) (lf 13825343566) (lf 1499289) (lf 1499289)) (node (lf 1153045214564941984) (lf 1044957720237375526) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211529) (lf 8560172032700990390284) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 9664299024) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231151776) (lf 1135043453861691468) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66528037642343) (lf 1044942872669577284) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522875) (lf 8117477200926966628372) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3260781) (lf 8560172049193664806954) (lf 1409359877)) (node (lf 1368227) (lf 9150548914451132366872) (lf 1368227) (lf 1368227)) (node (lf 1843407) (lf 1004393985764278284) (lf 1843407) (lf 1843407)) (node (lf 1126035163082014898) (lf 882786895388639240) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 702640716170477700) (lf 13087506460) (lf 1062952873937961020) (lf 702640716170477700)) (node (lf 96218744414351) (lf 1008922876038610984) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733373595) (lf 1062972117538930708) (lf 121510733373595) (lf 121510733373595)) (node (lf 1139548160517701820) (lf 120954064437256) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 86321931657349) (lf 138551552344140) (lf 86321931657349) (lf 86321931657349)) (node (lf 1531963) (lf 136354475212896) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 1004423674591936554) (lf 1876131) (lf 1876131)) (node (lf 3227925) (lf 8707908114877520871436) (lf 3227925) (lf 3227925))) (node (node (lf 121506572230805) (lf 9150548910053085855760) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369674949) (lf 1117015867118256224) (lf 15369674949) (lf 15369674949)) (node (lf 1925227) (lf 1004423676470984774) (lf 1925227) (lf 1925227)) (node (lf 3162439) (lf 8707628904894762926116) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 3449251) (lf 7305793456577180106802) (lf 1105927)) (node (lf 88859811120685952419553314) (lf 105563585773596) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8929206034056162730178) (lf 909804096918732812) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130743) (lf 990883183660941320) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706443) (lf 12483584058) (lf 990899677946413124) (lf 13892706443)) (node (lf 7583834129) (lf 136351119769646) (lf 7583834129) (lf 7583834129)) (node (lf 68725987057693) (lf 1004411579561197604) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 7231862344203410636812) (lf 2023647) (lf 2023647))) (node (node (lf 10268893331) (lf 1117010363385823267) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150619963546) (lf 963870381587398710) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258149) (lf 990896933328093234) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 7453250299084138692628) (lf 3195173) (lf 3195173))) (node (node (lf 8117414157133615890572) (lf 756688305382555672) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630405) (lf 76972189384712) (lf 1630405) (lf 1630405)) (node (lf 9224444023324234301610) (lf 1062960575552520266) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490127) (lf 7453367401470543560740) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9739988966106397196292) (lf 10939924496) (lf 8560235103986494619698) (lf 9739988966106397196292)) (node (lf 22542605918217) (lf 1008892084881031196) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839151175) (lf 738671709124853780) (lf 5839151175) (lf 5839151175)) (node (lf 8255135803) (lf 909824986230177800) (lf 8255135803) (lf 8255135803))) (node (node (lf 1543675923) (lf 16644595832) (lf 1044946172009840714) (lf 1543675923)) (node (lf 1548437) (lf 12885524544) (lf 1548437) (lf 1548437)) (node (lf 9298167940976811344028) (lf 122606553301028) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249050849) (lf 8117369110137863028748) (lf 17249050849) (lf 17249050849))) (node (node (lf 10268893333) (lf 7084234350616960499728) (lf 10268893333) (lf 10268893333)) (node (lf 139101174472861) (lf 963883575726948428) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274567) (lf 1044938474623066172) (lf 7047274567) (lf 7047274567)) (node (lf 3506479) (lf 7453331363877431509012) (lf 3506479) (lf 3506479))) (node (node (lf 1564823) (lf 10201464856) (lf 1564823) (lf 1564823)) (node (lf 129207314768011) (lf 107764957872136) (lf 129207314768011) (lf 129207314768011)) (node (lf 138554371817700) (lf 1044956066809110620) (lf 138554371817700) (lf 138554371817700)) (node (lf 3440987) (lf 8707809048879858073636) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 1062940779310055462) (lf 1138821)) (node (lf 10805780625) (lf 954876380901392408) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 129749620613128) (lf 1695823) (lf 1695823)) (node (lf 7986913395) (lf 882782497342062600) (lf 7986913395) (lf 7986913395))) (node (node (lf 1155085) (lf 89620398833688) (lf 7748542341442337062972) (lf 1155085)) (node (lf 102816082649227) (lf 117659019165736) (lf 102816082649227) (lf 102816082649227)) (node (lf 189124053827670) (lf 909808494965243924) (lf 189124053827670) (lf 189124053827670)) (node (lf 114852675792889672121417788) (lf 1044943972181000200) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10182728842672787832836) (lf 963877535123947578) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12282306713) (lf 15034122336) (lf 12282306713) (lf 12282306713)) (node (lf 827459) (lf 91267250511910) (lf 827459) (lf 827459)) (node (lf 3326217) (lf 8560181039900245147660) (lf 3326217) (lf 3326217))) (node (node (lf 33537051025421) (lf 119856431841296) (lf 33537051025421) (lf 33537051025421)) (node (lf 614467) (lf 8265105228598277226574) (lf 614467) (lf 614467)) (node (lf 13282160193960349040680) (lf 1062972120760156228) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3350935) (lf 8560235087493820203028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 891806192492920874) (lf 2483134469)) (node (lf 1315073083908046852) (lf 9298140881439586730008) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 15034073232) (lf 860285394758287372) (lf 15034073232) (lf 15034073232)) (node (lf 1675407239156768882) (lf 1062930883167813640) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 85771571798148) (lf 963877533110681628) (lf 8707755023276515573828) (lf 85771571798148)) (node (lf 1071961176664260774) (lf 8265105207707556298792) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675162) (lf 747687704472633380) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 6272559594774731063308) (lf 1007727) (lf 1007727))) (node (node (lf 117108257235077) (lf 113262784806990) (lf 117108257235077) (lf 117108257235077)) (node (lf 67624059232283) (lf 138555109113976) (lf 67624059232283) (lf 67624059232283)) (node (lf 1892515) (lf 93466273767466) (lf 1892515) (lf 1892515)) (node (lf 3490073) (lf 6567779561946705330196) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682645) (lf 6198808653873847435288) (lf 121506840682645) (lf 121506840682645)) (node (lf 47834057990151) (lf 981902374027870294) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255266891) (lf 1062958370959122502) (lf 8255266891) (lf 8255266891)) (node (lf 3293511) (lf 7748434241857140441124) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 8560172053591711318066) (lf 2617368583)) (node (lf 127005338443943) (lf 117658213859356) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929206034056095482002) (lf 1004418175020449804) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 801734195516096520) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187857) (lf 1335372) (lf 8560199086184591867974) (lf 1187857)) (node (lf 11289920813158002606098) (lf 123157516910646) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709890978005) (lf 945846088077295652) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445859000902036996286) (lf 8117306059743079727116) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159251) (lf 119859854573658) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 9298140900131284402234) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 1062954527366152242) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 8707628896098669903892) (lf 3326245) (lf 3326245))) (node (node (lf 188431) (lf 8264898033328603856920) (lf 188431) (lf 188431)) (node (lf 15570878660) (lf 122605478772744) (lf 15570878660) (lf 15570878660)) (node (lf 68726792478797) (lf 122609103437898) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227987) (lf 8707745998485074772004) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9740061028098951421956) (lf 878307490117713936) (lf 8707854092572713254962) (lf 9740061028098951421956)) (node (lf 57727112241161) (lf 1008922875233304604) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839052823) (lf 860280997248581652) (lf 5839052823) (lf 5839052823)) (node (lf 16980598971) (lf 1062947375842476040) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422740499) (lf 878301994572759086) (lf 1044956067614490716) (lf 3422740499)) (node (lf 1499191) (lf 119859653066816) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 860290894061338662) (lf 794719) (lf 794719)) (node (lf 17248821441) (lf 7231970430594467725324) (lf 17248821441) (lf 17248821441))) (node (node (lf 3959660571) (lf 9297843639466133225488) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 123159530176588) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 891820484734795844) (lf 6912794663) (lf 6912794663)) (node (lf 3195187) (lf 8707709960891962720276) (lf 3195187) (lf 3195187))) (node (node (lf 8191210140627507527822) (lf 7895990173451506008088) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173196812426) (lf 108858027065352) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 120959097798748) (lf 7584211023) (lf 7584211023)) (node (lf 3178845) (lf 990882085760368676) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 801734199945347114) (lf 1204359)) (node (lf 15100813457) (lf 9150512885654113337368) (lf 15100813457) (lf 15100813457)) (node (lf 12322920488879339945998) (lf 14966226952) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896947) (lf 990868890009567240) (lf 7986896947) (lf 7986896947))) (node (node (lf 42333143965709) (lf 963859940656201752) (lf 909830486607085628) (lf 42333143965709)) (node (lf 837765199679471754) (lf 136350717116456) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1794139) (lf 1004418175557320724) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 1044946171204288520) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1243008891726479364) (lf 113262784528460) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1384601) (lf 119861129461846) (lf 1384601) (lf 1384601)) (node (lf 876579) (lf 882798991828877354) (lf 876579) (lf 876579)) (node (lf 3260685) (lf 8117477196528920117260) (lf 3260685) (lf 3260685))) (node (node (lf 33537050976269) (lf 138548129792016) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 9298276019115222040654) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 909835989198389318) (lf 16712016103) (lf 16712016103)) (node (lf 3522881) (lf 990873289667346452) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 3506545) (lf 1062942978333311018) (lf 4630814725)) (node (lf 1315106069256880132) (lf 1116976278525575192) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12470512451469747699730) (lf 1004406080392364044) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023543) (lf 846766893925957640) (lf 2023543) (lf 2023543))) (node (node (lf 5301723147) (lf 1116999920441557020) (lf 8560199085085080240196) (lf 5301723147)) (node (lf 3154452497) (lf 1134999473396514856) (lf 3154452497) (lf 3154452497)) (node (lf 53332555817037) (lf 1004400584444756004) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105583) (lf 7305577262904345001996) (lf 2105583) (lf 2105583))) (node (node (lf 14295474325) (lf 119860996104282) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558541550600218) (lf 9150512897748741242926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 882810542271004722) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 6936723450620822208532) (lf 3522845) (lf 3522845))) (node (node (lf 121506572181645) (lf 7600761203478323494936) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504384708614) (lf 9150593984532266614870) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846266603) (lf 122608835002438) (lf 16846266603) (lf 16846266603)) (node (lf 3342667) (lf 801730901410463780) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 7748524321546269409330) (lf 13355835527)) (node (lf 127005338427527) (lf 136349911810076) (lf 127005338427527) (lf 127005338427527)) (node (lf 121510330671253) (lf 1044940126306500620) (lf 121510330671253) (lf 121510330671253)) (node (lf 8658034805) (lf 909820588183601160) (lf 8658034805) (lf 8658034805))) (node (node (lf 18143082815497) (lf 14362894422) (lf 8707854103567829532742) (lf 18143082815497)) (node (lf 16308986035) (lf 105565599039546) (lf 16308986035) (lf 16308986035)) (node (lf 121510733455517) (lf 1044940127917113380) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067521) (lf 6936723446222775697420) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429905047) (lf 1117015865977405536) (lf 14429905047) (lf 14429905047)) (node (lf 1423205656265465884) (lf 1135012667535753280) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 15638241477) (lf 882808887433527356) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 7305712375291212873748) (lf 3309863) (lf 3309863))) (node (node (lf 1319055) (lf 102264782405656) (lf 1319055) (lf 1319055)) (node (lf 43435877294091) (lf 105014500835336) (lf 43435877294091) (lf 43435877294091)) (node (lf 13429734148749317144652) (lf 1044957723190165586) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3539287) (lf 8560181053094384680996) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2885804043) (lf 963877532305375248) (lf 1062947376379822130) (lf 2885804043)) (node (lf 7046766601) (lf 8265123215508996046876) (lf 7046766601) (lf 7046766601)) (node (lf 118211661586583) (lf 801722103908155412) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 909830483788398600) (lf 16846250171) (lf 16846250171))) (node (node (lf 82814444134824463330082835) (lf 116561320198190) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11437512784544503480342) (lf 138551351017536) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843423) (lf 909832139229970470) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 8117414146134136815628) (lf 3219847) (lf 3219847))) (node (node (lf 10537361555) (lf 92368640737296) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 117655261069388) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 1004413780731969604) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 8560172037099036901396) (lf 3359031) (lf 3359031))) (node (node (lf 4362346525) (lf 9150404799263056248856) (lf 4362346525) (lf 4362346525)) (node (lf 42336231399437) (lf 122609103093768) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 1062977070374420584) (lf 7449731119) (lf 7449731119)) (node (lf 3342685) (lf 7231925408891845099558) (lf 3342685) (lf 3342685)))))))
set_option maxRecDepth 524288 in
private def p31025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xada216c50508590a7e118829e854708c415142a184620a82902c39f21fd12ce28084b287670e6c1d943f9873e0fe21f9c39f07e50fc61cf83f086130e0c184435187020d421a5c38106950d261c0834884cf08bc1334263845e098a134c22f04d10a9611882a4923b023448e44578742115a228c3a108a109861178260891b140c246448b8a06122a244c50309110b8611982e0854f08c415343cd873a0f321fac39f07e90fde1cf83f688ab0e8422a44858a061212243c503090d143e27f850e8977140425d44b78a0212da25ac501096912e628084b8a3d70e7490251d38aca462a227c3a1089d150e11891d286df150c8f5421384260dba89bc503226d179611785e4a44703cc16b91a3023d0ae613082670b060ae2910d10504ce15fc1eb47438e86076290fc03d0755487608f884fa3720eaa3c1c84f0f05486e02e81f6a433449416b52178c7248561d592138f562122908c0f323e9483e109838ea41b1ccc424520b8ac60eca904c06507ad481e36b82b303ed481603285890799480e11986770ce20b82900c0d1019a00a21d5c393075547fe271850e88a70e8422951fd845a15fc8c7801504cd1cfe3d0873ea3f319dc1a54e33a3f238cc0d181a51c1938ce719819f1c3d47ee2bf85aca3f338b470a81a11d053c961fe840b1e4946de2b391b6a3ef1af436286a6a3eb0e4c01e811d23720eaa229c62d08a547ce1d0839b08cd47b68f68a5ea3e3140c32983c90915114e0888452a3df0e7c2e68544a3db2bf41aa8aeaa3d714d401082669c5313fc10d86ef0a1d0d361c0834c8edb1e5c3b64e0f9c9a38a40cf8e0ea3d3012c1d951e7820e11528f2c2e100520a5c0c5834e889f1404281844ea3c7161c2c186d685af08ac16b51e18742041c22951df8cee0d328a9c5b30452454a8eec3a108a5476e2b780550b3201cc8ecc8250e2b200438a51d7845e15fc131434f87020d3a8eac1830395474e2e6809505490aee1c282baa3a308a403d828ea39f0adc8e6c6030c0215121d3c393074d472e114807b05293c8e1eb842907993c7e78f8f231e1a0ff47964f239e3e3c8c1fd8f10a39315341d54f2388023c7e7918f1f080e3c228e3ce5304ea3ac28e2c1550911433620183ff2199470e01c91bca383076c0f28172a37f08a40418294a37b154c1d647ab90021eaa8ddd13502391cce4008732a3731eb439ac7970e6946de02580b6a36b14a42958682a20b162488251b38dee08841c7436f86de46c6378838e8dbf1b7c1c451af89ee1b9c28451ad843a0e3a8d5c5510062452a8d4c5510d22178a8d3c5550b6608a403d914f0526448c3a651a58c3a03cc08e82d723471dd439551a1848a1bb436b519f873a141428183cc8ccb198c33286d6a33b05a408e519b81060a4a8ccc61d01e618ec89282d88eeb21443ba5197960617645985195a32a15642aa90d4a32b3f5c2a88fd8a327044422b42fd86f60bf28c8c70f0f49463e2b080b6875300cc1d4518d8ac2462e02180b6a313022c1f95187830a06041f951858a0617b4014817f03ed460e27b8509034e201439dc8570e75091633986710a8902de1168244816702cc00b80b684cb08bc132518181160fd2882c22f220945fe0bc84a8a2fb022c1fb517b8aba45e62e085eaa2ef1e74405c80d101545d6020912b005145ce27f84e50a1d45c62cf8666839f032410e80ea839b07340ed81cea2a714948a985e2a2df03cc08f423d8a9e08f28b6c57700b60efa8b5c26f22d308ec8b3c07122cb1d3c387c8530e1d458e24f868509e54586112874d0479457e0e180b4a2bb20b43a8515b84fa08ea8acc68f081a178a8abc6a502b5455613d823aa2a720a44288810a2a31a3c31d514f844a00dc11f514d8b62177a8a5c225047d45261d491478bc645163d3882d909a20b28a1c6910c751c0e38188470c751eee3dd88510f4545063dd88510e9944fe2ab803d075944f629f852b076544ee07a811ea273156411f51378caa057c24451358ea61cc641a8730a26707643f688570e8544c60d0840d01511c1e1cf87068bcb15fc143830500c2099a2f0c5e50a261782897c5b10802178a383c5cd012a0fd237fc54b0e1e1c5437f87071086209431c851b0b313de61768f78a25b19fc1a5512b820604040fb51298abe158c7fc51258eea21444204759a24a1d6288cc38505711ac6282860508591abe35786bb0d61445e03180288ec320742cc470b8e161d823dbc8010f6d1d9688b87648f5f21443dd46fd8dfa1eba003c007000a4462893c7af224b214440e512390a21d92890c15503ed40b62d985b120591f6638187d8a23f15bc1de511d8b32207e37f881ea237166428d8632a2330cc430e82d88f631bfc3d847778cc216623adc75b10a61dda88bc85110514456429875aa22715842b3856521a10ad61c282b48ecf1d6c42987668be317c4767855f1db144464288758a21f15842b390bea21b1de43b4c84d0ed1442e2b885988be315842b38f0e8bdb05640ae802882b717c429485ec82af056c0ab8028a21305440a78028871f0dfc1c751078cea061425b510580ca099a48ec22f055e0a7a483ca13171612445c048f98816420a442c1df03ce072a11dc225047521de442891d10ee0b1c47c4885a20a241c1618884a20b0b141678872a2071b0c360910180ba01840fb50ff808a0eca87ec20d0711) (ReplayFast.packedGroup 6 0x4b56957849525a6087406481cf01124b4418c92ad06fe02b41b5815b071e0c2c1b7818303660a9429491fb160e132c87a8ead04fe2a7a957c49525a64abc599527395d60d6452f50eb95d648e452f436f86de1b0435d910303ee099c93990eaa5a74ab418e8495166d4b4615d86bf071e0d8492452cf8bda122a966c2a5259714c4964c267002a02d28bac089046245d2963c0890169465e8cb8b2ca58b2b64961c1470c820bfa939c231052e49cc1a652c189262e8a95fc78305f14af60af848ca1d714c415250bd9e3e219485e840b21d5043e24a89068217043c08581f6a577176459b4a838996133425f8a82a57327cc2ec89eea56f110c24252b5a56a132c26789bca56b285426689c6a56704fc0e252b18996133453c52af8bb22c1a956c36d23614aae18582b92553005400e80b4a54f0e040c181f6a54b060c1a752a3826605ca941c14d25054a86044929f8b860a8a91bc66f246d4a760a6864703b21e1417e529b81a2096c15d4127824e04dc014529988861222943c605250d4a5e37b850ea52b172c15252578402495a949c66b0d2d1cf639e81a8a5231f34404528f82be122a946c2cd153d4a2e3c3885ca3931b748e45289a4020aea25ac3a1073e12d2943c0d505754a160c181c8a507191c17e52818e821f4293fc85b03551cf639e878ca47305dc3369239035548ee91d81a8867f0cfc25487970f1949f640f8810a3cb03548f2527b81461c8c3d65279903e1e9293bc045241549d63cb81790cd6076423984a6a4e7042401452718fda2012923d2470755139e37784e6a4df02ac8c2c0ad230906060bf8181005146c610e91b0a4db1fb43e4526b814e178c934c7231065499e32886d6a4cb0f6c931c5ff083d189e31386d6a4c3166440f874ea4bf00e4053525d8cfe0d3a92dc67509b21ab292cc17706aa06aa92bc4cf0dba142292ac6c7069d494e0bb866d067d49462e182a0a243140c890524f825e048c014524d8f9e2062925c0130f720efa924c2b50576180415252478eae1eb2922c66f07b612a2921c6810975490625d84b9088613d291fc21701d517d63ba874b05ae19142fa8814a47b010405748598bb21b6c26881790cd60f6c34b8859095148ee39d8742a4731a5c42dc73f10b548de0be84a8a46b077c0f68172a39347242845233830a12e2918c1d5245f17dc20f48598f2e2162916c18f0d0212e2915c0c92231139e27391fea45345dc28447a18dd61e82913c08b0169488633a84b8a40f087c28751ff842a143a393c7270fe947963029118a39f1f643d451c98d2e211c40251c38eda1d228dec55d0b5946960ec8818a33b155c90b519b8cd621528ccc03d242d460e11991e4a2ff0e1490351498726452288dc54b22350ae611782b8a2e308bc910516f870a473a8b5c22b2331456611591a4a2a308048c15139806245aa898c02f2339447e01a9130a1fb15448a850cd8ab2450a434c55122b1219e27f91fe90cb101486648638816470a430c03323911b7e1bb86de90bf0e4c8de43a987260ea242bc5bb2335215627c917e90a70e5488f4851807644e2426c559229508f6112823c907b00f48b7480d8c9645c2400c6ed0d551fce2a79154846f089411b429184520a4214ac22905290a4e114829287d70e5c1f5450989ee14221dcc39507710efe1ca83be85ff0dec17f424f844e093a128c22704a10f9e1cb83e686030dec18042fb86f60bea17cc37b05f10ab61be82ac8473089411c428f84520a3a16cc22b05b11e861bb90fc87130ddc1c443a587260e921d6c393075910fe1cc843e87770e541dd43bd872a0ef21e0c395078110ee1cc843a887b0e6421e44a589f21292254c4f90951107e27e841e8e831e843a0479f8f421e7a3c7c7a10f1d1e1e3d087868e4f1e8439341d9901a076239ec80d0e791f3e40687ce8f2f20343f94737901a1cda009c79700251d5e3cb87568e471e5c39147178f2e1c5a3bec7970ef91c1640087048ffb20043fe47e790021f9a390c8010e411f6e40087da907720f441d47cd907a1f3207fc85701fd211e42b88548fdb215c3f647c390ae1f0a3c4c8570f11205642f88148e13217c38447eb90be1faa3e3c85f0f8d1dfe42f877e906b20d442347fb906a1fea3f2c8350fc91e4e41a87928ff321343fc47bd909a1ef23b9c84d0ee51c76426871c8fc7214c3f1477190a61dc23a5c8510e951bee42886fa8fa721443e946b990ca1ae242ec8690d71206e43086b89033219c35c481790c61ae240ac85d0d71149640b8524902720542924811902614923a5c8110a491d2640d85248e8f206429241d98e9207623a2c74703b11d063a581d88e531d140ec47098e82076207fc72901fd004e38480128e0b1c1400947018e02004a37dc6fb002508fe1128551047d4896024845f07650cf61bc833c867f0de419f44a789f2129a23dc4fb08f5107627e841c884313f421043e5872e0f921f4c39707d10f8e1cb83e288830e64220520b8736482a8fec28523f947e61c091f8a1ff0e6c87f51e9873647a28e2c503238947be11891eea3bf0e048ef51e78742479a105c20b235d46fe2dd91bea30f0e7c8c35189873e46228c9c62d232545f61cf917ca27f0e4c89f514f8aaa453a8b9c21522e546061cf9180a2db0e548b6513d808a44f2896c381225944a62b39128a20f138488342b7870a)) (q (ReplayFast.packedGroup 6 0x323c6658d451b4a153c079862304761104618c7db0ea92fee1c0838305c207bc3688c3117f60e5c03e8c9518be30dc6d88d23199635142a782290b7608ec245874d23ba1d2c3118da498bf0e5c1c0838305c207bc3688bd917ca303c5f482250b76153c245823b23ba1d3462f8c00992b0e5c1c0838305c207bc3688ca718da31dc63e854f044a16ec245823b23ba1d3464d8c5f8c461d2a61bc05507020e0c1708c37197632f411480f30df605a43868072986f01541c0838305c2089461b86fd0df60efc07a80f3189b11b48ee8d4a986f1d349654bfb992a367c6948bfb19a235241ca822900f601540798d07259530c662f8c21188e30dc6268bcd184e30c41ca822b01e60154041823d1a0f1c143aa4d0387060e1467fc58900ca09a267ecdf707060e143308ded19f30a1c8eb4cf787060e14679c3f107e633c62988cb5803a09a2616c5c122f92f7e5ef8cf91a2a4c048c78cb507aa342c2a786610c72212c3ab92ff185931ce00e80ae985b463c3f98cb497bf340c683930918e6463c65a86cb070207a41c2803f264e101c20483fb1a2230b467f85c10082022c8be82a7096e33c49828cf325f61d4c3c98bdf015e064c0de8cf706620d743498d1497bf463c65a8d031a0e4c9c1fd8cff081230b42038d110b8200fc97d87550e2a46042118cfd01ae2f7c02a827900e14c9e8c78cb5264b00fc2ad9323875a4c7e3d687572295340e9848c73231e32d46818d0b263e33e4990c55b26354c7e2af9224a62b108c3834d03a62a340c2c6930918e6463c65a81ef0d861b44244931d19f2117c68a8667079e198467e846f17494c762a7931aa62b463c65a854f261231cc98a922519f24c6e01f924722954c662b783b8a62b4c24639845b231e32d42a7852b23c24c5467c803f22961d543d5918f196a00fc2a783aaa62b07bc36883cf09154c2e255917ca613463c65a803b26164c543aa873326114c5e0e18372a62b2f7c8c78cb504f24b2a989c6610c714c460c9868506e54c3e1ac8adea61b0dc452753018c3a4c04679530b81ea03cc681930519e54c2608e816917bd4c1e249843ea60b0e041c19303822218b4170530187020e0c30a861b05c2044468152ff80622f7a97ec82d0bb94bee8c78cb52296156468a52eba5d6028a97bc381070a4b9a8c7c1f303c207a417682f119ee31cc8c78c2d038a067c5ef80eb01c225ea8c7c2f118e60b9467982ed19ee0e048c7831f05122f7c97b92f919e20cc40b489dea5f30e041c29250a5ef342c68a8cf70d961b0c97b518f808634541768cf70d961b0c8c791d31a164bde68886a925eb18343488b34a5e7483408e52f1823a483431c52ef8a9218342ef52ed80f6029a8e5c5b323954bae38e8750a5d3002403652e781120a7a972c11d226a08f2971c56f25c301541df52df8076047489a823aa5bb188c07e843ea5b7452c31c92d9906a1d4a96bc61d0c714b5636186d10ccd4b461bc866d10294b363bf87988c5708c411782b68c4f18ac31352cb807608da964c09f03fa06aa955c5c30bcd49ce0619262a22f05540b941d190161e5c28481d10951440e03990eba2ca08ea555c1f70216445a551c0c5018e00a2524c6f323fd27460bb866d0679273636e84c10a11272e35f9103057526de323814d05fd1e2e1ac8ae8848708741bf80c9039e090c88c82b50d7e0e3c1b583192555179626781aa86df1e0c3c5424386de090c95685e5232d0dbe1b785e5843a03240e7808925a20c644e5436f84862cb418d821d0192073c04492d106320c2c1b789cd23650dbe121831d165e0c641218a9b039e087418e808906320324968836f061626dc1c786c10b26274415285e5255a056c52445e5819208742f292a7259129262c98eb125aa0bc40b48fa093a314a42e192d6936f087406481cf01124b4418c89b6939b0dac1b092cc8f1319b41bc86db14922a8c55592530c821e221b7c243043a03240e7808925a20c64956836f147a272e8d989b786d60d8418592cc86df0c2c4db821d063a03240e7808925a20c644e5836f054a170c96d436f8486087406481cf01124b4418c837f06c246cc1c789c3015a060c1b749cb8486087406481cf01124b4418c819313960a941b091b313d9272e04492ca936f1b6c121821d0192073c04492d105620c64146831d13b2275c8d9835306d60d8418589b70a86273488289cb085a0de433692530c8227443c4c78909fa49ca121c31d063243ac18d824313914b4e3ab874884870c6c18e90eb255a090c96992d913e54b4e18d831d21d627ba121c31b063a43ac4f792d30326087406481cf01124b4418c830b06360c7487592ad2592056c121859313e14b262bf92c88487064c04492d5016a090c8c552db81120a944f885290b264b5e8c591fb25a94b4e185831b043a0c7487580c9039e02249688319255a4b4c96b838f06d626e296bc38d13e608741bf89b901120324056815b06de060c15289f10a52462c8fd92d713de4b662ec89e2a5af4b542c989eea5ab3ac413c8ff8a5a70c6c18e90eb06322722957c55b075549ce2fb881aa4730d6491c50eba5aa4abc24a92d30dba081c10e80c9039e022496882b1048e0c6404b8a5f099e43ac1b0838f0d760c2c8828adb028e2c1c2679257100e20143c187c308260f6421682f916220b541ed834d031e2caa875d27321d5) (ReplayFast.packedGroup 6 0xe141bf890716ba2cec21a82c313490c0624a8b7c855b026c5ef833d07aa1d1436181e10da20ab491287de855b0f543a286c303c21b4415691e9060211643efc6670a1e25d2180cd030fbe05a41808283139d0ab61ea87451a0625ac15693050fbe05a44ff846f1352376c13e8cd493ff05a436186d11b62199c6dd8661142526a6982805508de01cc6ed8d0719a91f7e64d846f191d0ab64b587df055925ae018802f18d91f7e1ea874506010ab668183d5135225ac6538c6d0ade153c15684930fbd25ae02a816900e61c3c3a7896b033208f467549a99b62323c6658d45005e05a413e8bfa92eb11b4483848f0926284219ecbdf07060e1467c833d0e8b07bc0f08173009225d41d9433d81361b445ef8d0303de122c506816b16e61b445ef8d0303de122c506833d0e8a0c845c0474587061b445ef8d0303de122c5a7837f16b61b0c0f086e5258612543bf8b7d0f32219c8b9838917060d6c535409b97be26a41ea897501360cf2290c0f30f1a11ee906913081372f7c4d4809b07aa25d4135874508f614845e98c0f13fe306a500c495176927fe2b7854b0cc2166440e88230fa620d43c68be9260a300423780f50c3610fa3c6c54b179914861ca89a907aa1d1413586cb0d8607840f4805525aa14846538c21196215bc2a586610b32207437e8853077e105c2378c9b260a116463e850f194208ac30e89af0e9612e42d791808a430154135802f02d201cc387874f0a4238043c68d148a4309ac017805502d201cc3898731033214849828d5901e604724b6c7d90f6920362a787dfa4c208f223dc26b17be340c623847b17e91dbe51a84bf147511ee5ef8d03191e05a46d886d103de122c36183830cce36ec3308a2f13fe191c0a6876f087211ec3ef8787136d1dbe647816906fe36ec3308a09070228041c289fd0a9600bc6d284650c361dbc319884910861c5440f8077058e16723b7c38106fe1a141ab93171ac91d164d489751a061b2c36181e103d21b44912845d0cce12dc287876f0e8a36c46dd8dab1b4a152c330861b12da09ac681884b0eae2d9c40649af8a961664411883512db18cc26584c517891d160f086c30a1e07a436584b70da2199c68181ef091626bc6f68ddb08de1d146ed846f1c0237b40f086c30a1e1b441358d0303de122c3658d15050600c4177896d0d5635b424a8693178126be02a86c30da2199c135856f135e379c23783bf0f721d5c1418ceb16cf00c411e49b396920b145b349af8ade152c3308599103a1bf442983bf082e11bc67b8dc107b628d44d5c49117891dbe0f086c30a1e07a436584b70da2199c0f7848b0edd25d60f781e112e704e40b9496d80aa01cc387874f0a4225ae7008cdf0f1b156411d452180aa01cc38686fd0ade06641df846f1bcd026e5ef809b13520f5422e922502721b0c368866703c2143c0f486cb096e340c0f7848b0a421dbe5fa8c0f1836301c600866108de1d165df84bf1771148604b81f303c203ac07086c30da2199c0f0850f1a0607bc24586cb06ea33f409f82ef0d56148495a89728a43124c24a89aa86eb26bc4ba84911365026e5ef89a907aa2f7c68181ef03c2026c6538c8f02e62f4c016805506020cf41418c6d0a9e03848b4433d8d860e0c368837f18bd0c0636183830da20dfc64a42ad996206662a5866123b5026e3688bdf03de1b0c0f0838306fe05cc04d8c0f18be340c5fa856f006a09ac1418bd90a9e08ec3a7881f0b3202763308c1a813707840f78173006a2f7c04e8169013609ac61b805500e61c3438991230dfa1cc42908d0b01e203bc090809706ea06640cf809f12d625b4156885319be354c1748d6c855b13f406185ff1a221d143b787850f1a1f34156830124c61ad419e91be92db07cc0f0838301d625b268ac28319bd344627e80c303b125ae0f981e1070a03ac4b54d0b806a0472290c0350a4130de681880d8506332a290c0f300e6145e38987310239026e681838107060e141308263009e007400f85310a660a9c1708169006a026c6d88d231a8a08a403d80f3023a1cac39986fb1092145c29093131b75026e0b48035072a203411580f3023a1cac39686fb0e1e026c037480d872a15ac01a8d531a3608a403d880d1a9611bc07a924a901b025c36181e103d211640e38d4f101a35640d08661138902766818383070a30dc131826904d6013c04e8169006a01cc683c70f0e9e08f204ec0351b6205a404e80730a2243aa61bc1ef0d8607841c186d106fe15ac61b8db102e6027464ac26b18bf199c196409d82d201541ca803500e61c3437e83bf08de376c982809d1aa530de299803504fa30dc62f87550479317e02a80350e2a314e0b48072986f09f41c0838302d22fec6a282e101da4b925fdc0f325c92f3630e9312813b0894079809d047a08ec2ac8e00813b1d343aa86fb0e66027408f49a99a0607bc1c081e107061b441c291e90766005400b801900560124022826104d209ac29885330ad6168c1538bfb07ea0fdc20b8431093e122c0b991dd135230846298c47179a05a42378a2093531b440f7848b23ba0e041c182e118be0e544d48ca717a631b463b8c7d1936153c02a822500f603f4683823a93530e548ee89a900f630dc64a8bd893530e548ee8be51a5a30dc237809b135132561ca807b046e30dc3a68c010dfa11bc1dc4c5f9b62))) (q (q (ReplayFast.packedGroup 6 0x479e1d0919294c7165c5318070a3bf312c8f58c2ea38700fc01e8c2b05e630928ddc5010a0a468e2e083f0a31f1a040c7834ea2bb16c42a98cfca287188433682d89c0f0d9c8ef4df781e6187408e8deda3460b626f3d2790b2d043e13f810e9bb7152c9894c378e661f6c61b4dcf8e621c7a6e0c7d30e5536ee21f800b077d36c633084969b57067c89d44b38cea12ca6d2c5c30bd5367e35285ee9b3317041fa4d838c6635b62ec85949acb19842ca4d578b9a0fda6a7c07d080a028a5b3c27d16cd0f9e03e85b107cd352e2b78d4980aa0ef268dcd1b0ef53516650819f10921ccc89d4d1b8e6644c268ac30304cd339e39a91308b3315bc2cc43e7880a0f9a66dd1bb229d335639a811c99a3102c1d64cc18d8a1af43544cbb812602541a74c958caa4af23aec0370062385a169c25105a61dcc3ae4c8f804602d2644c4ab23cd27fe41a876985b220f43adc3590c75093e12787470eb6156c68d475b8ab600fc923424f8e8e0a9c69f8c411912093c079809b1b3218741368cba849f34fc04d8c89049e03cc01d8d5d0eb6345428985150aaa364c6478d1d06624b2c16c82490ef21da4148475b9a7e3224079803b0eaa1ccc08e816917dd093e04d826d007603cc04d8c9513fe1d3411d85150a220b5c3ad824e93ff44443ba89fe992b4bdc64a4b5196a2347265dc03b0ab232ec11d4cbd8e121e6265dc38106fe1d543a98733106a047c988863a984f03f46134c6d8ab600fc8a54c278c4611025accd1110312d5e1fe85b10bc52d4e00682d896a30aac04d4a63858e09423a3c2a7198a309c3a38a6294cb2d5c5ac84c314c9298e65e8d4518da298c97b8cba967320d44174a6399d618742ab8cc10d960e04361833119a2001407e8cd514c618ec42487ab075a2ce40df813f0d562d4a59cccc106621b2c1c086c303c22ce422d8cdb0d56143c53284cd16b12ce604d8381070a0aac59c4a6387020dfc3498cdb037e116c531835b16a13346198861d05b21dec3bc87750fb61da4420863b0d221a4c6738cdb237e3344616849f0956110466a4d4582260bd23a4c2d90efa1d2269ac7750f212d6e1ad8aec8e8f0a9c6628cbd07020dfc1778c6d19d603cc01e861d0e8e2124399811f03262d6c1b947478aae00f41c0837f0c761a143a383729997108c0458c9b89560fca5adcceb0c3a155c01e868500ff485431d4057844e01fc02b801293ff093c28d82d6854f27fc17282a719d51d1e0c9921c854f27fc98282e51936309c66282a716b631b41c0838305c203b466a861b0e8e18e401e8ccb0f520eaa665c03d0e621f6461bd30702391d1e01e9214854f4c1466a861b0a720a9c65d874719ce30dc69a863b10821f4c220849f22fa334404185bb199534d629c852b0d0a17ba696c6fb0e5530de61b82e718d9332e89182a71976332c04d47478a720a9c65d930519aa186c04d85b30e8e003461b8c6d05d63304348863b1082448c665c2ab05251d1e29c82a7197616cc9828cd50c36332c63682eb19821a4431d8747108a1f6c41684411a5a46a2665c539260a335430d8d35109218ec3428cca9a6b186c69a4ccb87020dfc348868f19824c5c66d47478726026c11387470aee15c466583d319bd34d63ed87ab088244fc696c49f07fa45f46684d29a222094264dc9ff1936155c1728cc4993727fc1728cea93ff27fc2ad85591b3127fe4ff8c9a9a4716cc2ef4d1b807e345667b823a9a17008c00c80b09a0f006401180ae99fb0eb48a285de99f307bc0f0817293ff00fc04d826d13fd33de136809a99370b9c982809b1b06322401d8d991936186c07a874d0eaa1d4c3e98733106a10fc08e84930c7133c62d985e306b246fa650c61b2285326e136823a854f0e041c282a6847b491c11e4c9585563472647c381070a170c1534c5f847245742ef4c4d80e2311e8ec8596980f15bc2cb4bdf81ea047204dcbdf180e026a61bc0f301ea32f49828cd4986346441d54c2180660eac8c88070982b00fc4ff4c0787060e1467c4c018e061ed25fdc5bb238646fa5fac015016d2f361c08383070a0a84678829e8e531e0c3944bc195120b0c5474bbf8a62179a5a7c56f0eed026e5ef809b169d2d7629385310bd52d6e1c08383020a0b825a7cd0307ad2cee2e091809427015403949ffa48e08ea153c089054d273e298856b2302105c1de49a980f6028a4d2c41710a51f7e2e68095054d043e306859681372f7c681838107060e1404d85270a8e14a429585670abe158c131826904d6013c00e801f054e0b843ef83af021e36ec7008d5919d6381c69a83950ade08ac01885b304761d3437e874b077e188c23691dd1bcd043e1c0838305c20e14153810f1a8a32f46a98d1b1aae0e542b78225006216cc11d874d0dfa1d2c1df861b1899043e1c0838305c207bc368822b0c3a122c8ee89a9021e19841c08385054e15bc15685991976269440e49a98c3a36c466f8ddb006211bc07e823b186210fa4d2c56f072a1bf43a588530b7616cc20b83f51b9d25ae3a682388fbf306c60a8bf5181e2f645f28be90b660e542b78661044a18743a2d27d0b310cf62d9874a855b15bc2cc88270eae2d9a087cdb1199635146dd80310c3a198431c92d9047902764ba8b7d021e283204dc3d501362f7c3a2809d1a061b440f7848b0d86199c19e409d855a0f5404e8c0e867b) (ReplayFast.packedGroup 6 0xff428185010742464c6aa8975195600f407989a910bd25d69808974942325d40f881e302e62e6402385d10d921b0427f850109d613b497d850109fe13b4275804712e236442a986ad1b9a16c42e8807d007249aa4b8c4ff0a0225c45d584eb09da2dfc5084cd58d921b0427f850109d64ad42764bab92e233546ef8e05008e17443568dcd0d921b042808df10d4e12843478baa92e333546ef8e05008e17443568dcd12e21b2436084ff0d9e14043338a1108be37c435384a10d1e2f242478bc699ab25d40f881e31a6605ca023c97503e2078c0b98b99008d2efe38187a888a3149c5df40478a0614040238ddf249611442278cab003203b42958e05076636442ab91f4975313fc280927709d613b46c886850326155c31d920d1079011e0238c631bfe13fc2808e050c362ea46f8927709d613b46c88685032606fc2ab8cab007a491c0904ba98d5a37344b884a117512c5608e87310f520e9a023cdff1c0a2c546f88a1119aa4bfc6c886ad1b9a011c6718559006e35c495e52ff8ac6489295ec3ff075935c601b8559263d011e9258ddf0c361ab46e6897509fe1404023920b1b220ffc01c8557075a1ea441a863b0d0a04c42774ba989fe14045d386c10d9e199c2478ba899ab28445ccc13912e92c563568dcd00fa100c9828b1519560684053871f0e62335258ad3050d5a373420184bd1c0a01f428092ff1b22155c95e87ad0e46029c0d28d711732377c250846116294c1601a803919564bfc6c853018272492a97fc6ad1b9a100c4b88d331bbe128436084ff0d9e14043338b850a02123c5c34d3388ba492a66ac035034204825ccd24b08ba0bcc6c88ce30072155c99146ad8d5a377c53cc5030a0214141f983f1004614e422b49a999aa1eb2356c5010a0a1ab48c48c628d5b25d49808cab026225d49808cab237637fc4d48b991be21ab409c8a7905e635c253cc695034a29e2356d301195646ec5cc89a90d921b0417986ac97334c0465591bb073213fc2808d3303824bfc276868508be2e646c852ff89fe14042784d339bfe36d469985b31ae24bfc984930508be36447028863260f45148d452ff8d921b0435449a99b6a34cc03d8975260232ac8dd8dff0b6613fc2808ce30aaa00dc4d48139260e4c44276926b8d0a37fc0c992ff24d54c469838139261313fc28084eaa60f35c46ff80970d921b040f181eb1be21ab40e58695034a2982982c40d081637c422f8d9093534c0465591bb1bfe13fc28089a9081a102c6f88d910382117c27649a9806e46ec6ff85551b6a34cc03d85b313521c643918721224620cc3aa82930bbe0b0411d4db58a02141404a85cd07f126a601b91bb1bfe25c44d493051b6a3642982c39900f616cc01b855510c61e8c3d691230eae0a4c15f823aa603044c508ca2912e9270634284f08833106c20c91a492eb28444b889c11bfe4c044ba8a1d1b2211646ef8db588de0f3c6da53019382284436486c109fe140427684eb06e21aa297fc4ff0a0213ac2768dff0d921b0450e8d91143e373420292fb98c64ad60e186a8943f140428283f307e2005c29483b2943b28341fe8dcc938346ec6e689710d8213fc367850512ea199c4e083db143a123c50f49c189fe140451989710d821b3c33392b492eb25c436084ff0d9e199c4ba49bf8a0214144de89c107b626fa972c5030a02479a95ec40907594ad62478a34a4fb0474923d20d0c75451e36486c10d4d27160f181eb0a0228d426189c5144e0dc409f81c8942337c436091470d921aac1b88a110a02491c4e084cd141d491e26184bf1379284627f8501138628cc2638a10a28f37c427f914722a228f42628a10a2a3130425f8a14a28f37c427f8501146628dc2658a0e976f1b2436083710d552e66280850523120fc41f991bb18c616bc298801d1bfe467c6da83950aa628348a38862972f140c28084ff176a14145cb8b7d2312491a5c1c5030a022dec2608b8296ff1b2436092250382158c3544b73a372046253ac4990fc61e92514c1f103c605ca50cc1bf016528362808505231246ec631840b1bfd25c627f8505086e25c406b8a0d1826140c0f881e30a0a05cc50c8d9107ae00cc8f58d0f00a601bc38b87ad0756155c7024a198a06140427f8bb516f62e84099845f14f613346f84a0d92e207c427f850303c614042828a19172e2df41ed8dcd23120fc48dd8c630a5237fc206840b141a37c250cc97103e2078c0b9897114321b9c28185010a0a28a48c48dcd14ea0f6c5bf84c316e604cc5354b7f8a0a14048c48dcd14ea0f6c04b81130a0637c40df8b7f14d529d604b81130a0614145b784bf1be206fc53a8b7f82f24542514c1f503c603aa50cc1f109fe140c0f185010a0a2ef45cc8b7f176e0f6c25f8dcd1be246241f891bb18c614a46ff840b141b3644912817292e328346318971182528362828503143214045149189141a491e1ed8dcc92e3025c0fa850303c603ac0708970a38700b407090eba1d601da61dc2ab04a130ae61d8c630a9a31ac3309279242e00fc8e18c2b248e30fa93cc5030a02185430d8c5724c7041c22b52478a9a491a930c835104530ee631854d184a00f41d587ad0f521d5c41a8c6b0f1a30ec17293131856148c428524b8a0614040838450a48f0bc41728c2518d630ec01e89ff8c3a03cc1d587a30f5a1ea43ba873513fd)) (q (ReplayFast.packedGroup 6 0x3d422b8c2c9453140c280861b0c3a30b48c98a1d8a06141461f49c5807a0eac3d1877501e60b5c96191f492eb15bc2b8858d172e25d45d48c9f18ea0e945cf497592ea15bc2b88b970cc21b3c2c686c10cce28741d285db173e271418f8139190e2aca4e2ca2708be271250ec9750ade15c45cb86610d9e16343608667022629c451489c508b2289a4e2c501146a13fc51d8a1d138a4542538c56f0ae22e5c33085110a3618e44248733185a03d48988c2a92eb32042b8856f18f230b4367858d0d82199c4ba8b970cc21b242808a0d074a176c5e28b9f05de04fc63a8ba908be270450e86ab18c612845388a8109a22f2263ac6610a22146c63a4c798ade15c45cb86610a22146c2c68c81074a176c5cf8d3318f132062b785711901327e33085110a364662649c03b0239321e13e8c2a990305a4615423d807e08f263ccba918eb00fc90b4c3f9a8e47ac67a4c35a5e64c4a616c5030a0a34148f58da88dff1bfc0394c2b8a0614145fc91eb17c5309611287490e9600148b04bc58a0614148ef4bb9a2221c32138c27104fa2f8a5cfc5030a0a33ea5c5c0890545299638b87b8935f014c881494f88de2ee2409cc2b18891d1613d80468bb7011c1d28c710a9e176c646803f0e8a0eaa2edca0d184a176c6578cb3129e14046168c99074a31c40238b8b03e21b0427f850303c61b3c93b866717ae05cc1e7866104fa241c64989af19c632923a2c7ad0eae45522edca0d184a140428285db074a31c411288131966253c0238b8b0a9e0e5c408881f0e89204e2d885b3193236d463c47459716043c5eb45dba31232621d2c2f1074a010c2ed80470a021414659854b231232641cb8813195e474c172831f19022f5c1158a65191a482c3a28bc507c231d2532ccb3006619844a7854b242d204e2e882f10a0a0e942808cb32312326402386c10d9e199c33082ed1025253e28185010c361874496cc9f23ce32023a2c459236e327c1358744902732bc65986c90d8214042828c870d521a445cf8bc907b62e3a1d2c5db141a011c36086cf184a204c6338549074a312c63592790cce1984306892c874b204c633804718d6141428191eb185e0e942a48d5518ae0e6493c894f108229945d5c6610c65299627f85010d0a1a4427781c1187d0e962b885491aaa315c1cc845f188a31ac3309279129e1e8c40e88411b060e924a7c571044e15243a5833d0b6230d46da8c50925b15bc6aa8c570732140c2378595129e207437e87d317561d2a409cc2b25fe311219ec2290a920cf22edc2f114ca283402386c90d82140c2808505184a2e2c6578ca50a9232cc353868f231232641cb85b1080224b44978b890942327c8c98c810c3a204c41685da94cb0bb45069143196630940218ca50d92078c0f581c9190e02d40448c79069e0b945328c80a2870bcc36486c10d56056a532c6c90d8213fc0f181eb0a020d4c349833103921aac53251398ba61652702c73f10b90b4e15582d29bff014c89c4a0d812e07d427f81e30a0a28326f8ca9b152e12444e44ddf8ace47a26e6c0fd05b1280650087a48b2316443a54dbb8ae2014c13b82509b23153c8ad4d138a06141402a80531b7247ac6894d718b860a926aac45b249533ee2b8856f197332e48f58cce99c711645bf846f193d31d602386c109fe140c3678cb30cce19844834745971632cc30d86610e89176e30685da978b011c0f886c109fe140c0f186cf0a0205cc65986670cc22f145dc849114692e2e28185050ae215bc63a91eb192529c627f850319c6241c5c58133098629c2671c501170d32ae36086cf0ccd318e28185050ae215bc68091eb1b45304e940841e9757147428c8dba9753140c28285710ade2e6e67d91eb1af12e668f583d6972f140c2828d1923d636fa5c0c5030a02498a5bfc5030a0214145dc8b9b07b62e0250fc0492415287628185050ae215bc508cd0923d636ba506c0eb086d280640f859493831404282918887731bf43e9843f087a146c1ed83b8935714741f4497592ea13fc2818ba509222eba4bac4ff0a061ab624a92c08603016c2bb83bc808f13fc28185011c0a0c043568d91141a155c50e8dcd1bfe0fec1ff8df118c6011c27684eb032606fc3428cab007a25c46ef83a12326113c6aa8615175125c630d92472275011e0238c1312e21ab46c88c1300660c045068dcd07fe318c1fd8df11c0a155c02384ff0a02116c0df8ddf09e2186c34283ab0f5220d43198493092a2e5a356c3010a0214144e08c63231237343568dff080237c44d58cd48d5b141418085011382318c8c48dcd24ee304c35689751be1270602389c11b9a10142018dff1be24bfc65581691825270650f91bb1bfe10346f889ab92ea304a4d4c7d90e011ab602386ad02d212846558d331bbd25d6023845f12e305a4655478f83262702180c78f008e13fc28183008f1f011c0b186c109fe140c3678667120d0c06249830080af187439a8557072620f4079863b0c7207ec0bc914305b20b5c26484a706b2051c3f787f50f061e3c3a092c300ae494a356c0470d8213fc28186cf0a02199c35689ab17711ab627f85030a02124c50040478d5a373402385b112e236441fe8a111be225d46ef84a11352381430d8441001a00141f487bb10bd26a61fe85b10fae1f643de87a907d2000c42f4975808e1ab46e689711b22) (ReplayFast.packedGroup 6 0x1afc922928f2076477c9058adf066241ea7e4d0ab0ac23f227e5c2c31599395615886068e332a3c5508357151918463088e550e313bee77d83fd1ded395630682411ca93dde7bb8fcf080a3b3a7bbc40b07fa3b4a72acf77160a163429486c70d7e1aa42b48b351f961a4472a8feb080a486476e521b9f82102c1fe8ecd202e3f0a7bbc58d0d8e1afc36686a90f163dda90ccfef0515485e1ff8f029b9f022405847198c2209042c68719051534b6696811e8e3309042c685691c923f24294852706420c346e7832f24320b9c79d802f1caa3fa47f78edb01c2067c03e80a10e32448c93c91bf04d2486c7d74fef8d8e0114925865a9b9f3f242958529253a3b6c01680e1242e3ebc03d926b05c20b9c0888f3b1fde067c6d58dcf01414a762c685690a5614a429386c70da61afc3668c2f008a3ebc93582e10046007c084810d016209a4074917ea4d73ff47e48fbd06621984575511583b6079c0755007a1aa43c41ff8f328cb70d3c952818b0169184632d86110c1a2a7413f8e3f0d8e1afc3548b350d22392a7e5c58d0d7e1b347bbcfcb0cce198459946118cb64a743084bb98066014c6dd8bb900e1184636386bf0d52184272ac6c7084a32ec1fa4d73a3be2a34461c3311f79184635f865b1f9240343638aa11eee2a341a692a30c2216342b48ffd07460b9c7248aa11f921a4c34486bf201a1b1c7bb8a8d069e230c76d8d7301c225fa6b9cedb1f923cec0cf8a4519cb08440e248c3a48a3ea42b888c711862a446748ce50a52151c2f980970112105415187c10552181440a8dbb15261c1c30b91151fd20f74408465b8d8e1afc3548d730c1a39546b986c70d7e1aa430685670a522c1454e8b3504ea09fc32d900307fa102c80390171dbd196e58282f1251e477c57483790cda159c73d85290a8e17cc1fe840b24d61a2c95e8ebb187a196c77352bda02e39fa935cf05213e405e2129180a003060c9324d738d8e1afc3548d73200239563c5928f1ca9400636386bf0d5235cc815827505e2159c2c9926b202e3d0c1729001201e4a0601e861d233949ae36386bf0d5240ac16585930b1a1b34947920b0cce2bf2815c6c70d7e2a847bb8a8d24ca40365508f77151a076c0c1838f24b13dde1ab8359151e483c5224d73a5022a742b3908b0a4e0bc47bb803d0a8e0eac3d19281222214a43088d73201a49ac15482c70c0e10c44bf4d7385e23ddc8578567211635d46b985470be6091c922928f2056477c546904b0676196e30e803d233a196c94589c4a56b1dd416c52a3953a4a7613f8e48a52f187407982d8a51f14a41729218a50309fc7434de79bce0eb293cc2a90562215c7d7526b9b763a1a922c5290a4e4912932c2e50699498e10880eaa38f03cc53e4e558b1a1b1c35f82e5069a076c0c1838f24b209d413f91c725ea395292ccaa1148a0d6c547525385922bea925c2b117151e2e59a8ae90f160d5c9078afa94c7014c3d187ad0f4a444438b881f14c5491615882652437007415152198d8e0d2c1a682b101220a8a90bc2b10541482e1c7920f0f160b3410e91e992f6262c1ac899e8f1729743c58b34a3bf14ac29383031a2a007c1704c5f8aaa317a66dc03719b52fee1cb8bfaa38713ec94e51498aa64522684c6511a1108f62a6823ca2bb09e48e14d458aa235128a1c3fd22b9043e2a4810e8bcb08042f24c87a28621ba2bcc579190d466601b823aa32700ec11d4dab806a36aa5abc55316ad456e1b6930c9a230df468849cb81a2272a8aac0c324c945460be92448ebb00fc3ae49d186b22742883c6ef10cd218e1c9886290c30e4c43048578452215a428c22510a1343e2809106920f241c6875143857e231289ac54d075142660229226a107183454e4da980f616cc1494d918aae0eaa6a3c4ab07ed3466924829e9a13150429f85ed00520f2c2454d018caa4a3a2bdc5790af61b5a67dc64105f9338e0448085223133562849291084132e6011801901d206ec0574caf830a12da64fc20f2545321e2de855d0a89017e02f81f699030c44190826298f3478c1338151243531d628280cb03ed2286117839d0b12091244fc89f114215124b3c1ff041208144b34c6398c6101c1fe909898c7421c2009082987f088494b4c35812612bc1fb4c2f81120a925f1c6bf0d8e1a9a5e4c6ed0ccd2f1610081aa975307fc92c4b7b859e266253ec61d05ad29ee2818501099a130c5bd4a6b89fe140c2808a6b14f612fc53e4ba1898228525cfc46f17412ab63e9843e950311bc96e4a35955a123c55749078eee0ed42c6890707ad287600083aa920f2a0468087770d821b3c2c68a0d185e241c6848667143a28d45bfd27719a9241e5408d010eee1b04367858d120e34cc6828667143a11bc5bf490797c607c40f1858d0bb605cc0b486c109fe140c36785010b1a199c50e876f120d26fe0b489be946b116451a8b7e950327045068c2e946b11bc6824a2981e6187490c878c943b198468c47b78f6e1d523bbc7770a962e5a3bbca3507362e5c514858d0eee2a041d28a1d185600bc0b48c34946b28d4615858d0eee2a041d28a1d173705a48fa4a818a06141465c4777985600c42a7915b172e30ac13e854f12ea1d3c40f877694e300c42a7810f104e1d5c6c84a358a0614145cd4a1d81ea03cc51a8c2d0c5a287251dd135192528d6281850101da)))) (q (q (q (ReplayFast.packedGroup 6 0x82c59992c513de0c3c10b8335008a1d9c637924b03ed4b1624a92c1886a2cb295ec9ed091e27a27dec999059a2a6a590c49509262c827d6c9f1165e12445924f35952a31e616689928ecf1b5436386d30d7e31e43b382668ed71c543b54e279c4e0b0416689869c970ff41d44e4993b60b044e44767802a31ba128c76704a1390e18282669c4f25fc1638a8898df021c0d880b49583278416289da856b0ad457e4763858a2b1a2afd2c3259a0e2215ac2c5159d0a067d580a905de0b8c15a831906da0c74185831b0502272416082cd13b6090c4b442818be63eb42af858d0a8e149c724860f044e0b041668fbd158219046378bdb1c9639047138e3d0c3a00f41d583d301e61e8c3d48e430dfa1dd441a849322da0b6431d828125a21d8a637c2c1059a2b04320837b0c1e09cc961878702d23cf46378f3510ba098c343824303552b06560824313113ef6567824313393eb6724860d1e774af479c4e499c923cea15ac0a91f560ad42d480a91f560bbc17182b50b4a14b429486d50d8e1b4c35f85f523d23eb4946830f042e0cd48e081730f1231e4461924b185e00ac19783671f7a176455082cb15fd3ef67fe8f3b1bee3ef27d6cfeb0bea3eb41658495254710d454d4fad8bea125421a8af8856b0bbc95182e31ff215a479c8fbb01e60ad418f92bd2432278406b82c513b609ac723828b005e0ac47d685b322621cac39691230e1e4ba414952bd82d2391a15ac20b05c63eec1778f391ff6151c2fa92bd251a0c3c10b83350bea47a406485290a4e011480b87891fce10047f981c3016a0074044826705694af6079861d02c60cb417b82d70eea21043c485d90c754a8e3068ffd1e764a8c330860d1fd60c7c4f88e4982d23922951c58d04154a7624a8b2ca51f25a416689c8a51b272416589e0a4f32b4c1658a8aa4d701e41fa524b83da442490dc089056948664f082cf12d1482e946899ca3d347a416282cb151147a654782c11589477e1238253258945de2498b22a287448c42b512993260b3c5794335866a40ae0f680eaa01b45dc3d05001a3b201c27f7c4e30d4d3fae57e82cb153d3f2657e8faf859e26727d5c2ed01513ea67d482c7058a26327d4cac5059e261a76ec1c301652c4e57f8add859e267a308c10b08ad082e35f86cd0ccd02a630880a904150dd6166897a866b14a429386d5222a03ac63a80c90c0d036e7d4898e81531b1c35f86a901b60dd476e80a9066a2cd2054c6c70d7e1aa406d83751dba02a4193832523660cd459b89f3092a2cc219ac6911f5502a636386bf0d52036c1ba8edd1f5e1a442d486c70d7e1aa419a8568814b02a400180a4866b2bfc1628ad1059e267c06486c705160ac47d6833501d64454108834f14c20d54576433595fe0b14568825315ba091c3028b1309fa0ddc30785290be63fbc5848321063e2bb495d89f3066a4b0c320928a9f5f3b747d5c5a91ff53b7635f8edd166a1e2c3488fab1f5e2bea7d5ca9d0d8e0d6c52e92a5248a3eac1398e4a9dbb1b1c35f8d6f0d223f241c7920f03b608740598edd1c9603844bf91e904e60d3c9228faa9f931afc6b58d6e86eb036c36386bf0d520dd47e3424d806609321bac5a906e93ea61678aee86eb1afc1ba8b351adf2a840d582cb235a2bfa1bac55f06ea14a490d8b0486eb17641ba4d6b8bb21e222fac5f5131a0b2c4bf43758d7e1b343c491b3071e483c10c831d03ba08740598ecd07a638fc24580e106ea25a453ec49513311e2657782cb152117d616682cf151d036e36386bf0d52090406d424d80e246441d440db85e215842b385290d8e1afc06d8fa9049a40ac1658b350f160d6c8008a5c8ba7060c1a6424da1123dd401e824d153a450c15e909b159a18148c08f0108162c12126c2cb044f2a842ec8a9081b71b1c35f838f03b6036c81592652415036e35f838f043a08642b090ad01b62a744f7899b00d63a1206dc56105e23dd42b390890d7e0e3c10e81db03f2483c8d985470be6183c0d585d90d1e1a1c89f87a30f5220d406d85d30ac240a4922900b044e1dd42b3908905e23dd41c98d6f1ad614a42a386c705ca0c2c824834d0c3a03cc2fa82a10e9618e453e82d91006181412685090f11036e1788f751ade35ac17280db209106ae55082cd133d036e079861d0b6608a4307803d072617643478687227e1e8c3d687750bea1d2c39a8a7d05b2200c39c8645107a047419c85091032051c0d581d901b626627d4cafb15fe1764577420b8c22082c12085a91ff1230e06482b484171b1c35f86a90c223f247f58ffd04162cd454e878b1f5e2bec1ad8a5d254a49144618fa89f5f46cc1c78219165a32ee4f78719863a0fe624a8b3284173f2436386bf04160e1c16582c5201a1c6492c8aa115120d3c34986051fea2a4c54a87071522137c7f483db1531082e8948fd71ff23f2435f85f307f23ea465d91b3071e086410e820b059a25a44cc85a5092a2672105caa1153625fc3468693041635ce404883b0c2532ee54788c384e639221fcc6c70d7e49147d783f9071e076c1a7920b1ae50fe69228faf0a52151c3638a8f0582392456280330c0a0eac3d1912324f23fa4461918f19760fe2461d1df11862b7a7f5c6c70d7e1aa47f58b350f160b941a681db03060e3c52e835b15f53fae2b0902b05963fac80ad01504e63ac27f5d02b0ac2) (ReplayFast.packedGroup 6 0x94c56c8afb04120ddc13585470be60c7c4f78147067213f442b82930102304a007c2350b520a2c13585290a8e3ea430282b1051e18340078e63006208ec3aa87ab230240e4725902f075e44a2007c28f0c1a09ac2d48fa90c0a08d41458253048e14a42d99181063e0de47d486050552151c2f99219001e1c1474f400f828e0dec7d482a9044a00c411d874d0eaa448c38a88570526372c007806900a10a3e2d48fa90c0a08d414582b10d7e0a3c73280b3086e47fc41c896b863e486241cc1bf02d23d5a147c26b0b523ea430282350516094c123852923020c7c1bc8fa90c0a0aa42a385f3243220e4018828f047643b48a1874c9073151c750870590ae0ce6891896a851f051c1bd8fa9055208940188b670e9a1d54891871510ae374402882cf11a601a2028c857028e0dec4c6899100e208140048051051e304c20f8339257e1f2a034c857059e080c03480dd15e2304c040870502f60a3a1bccad3059e26220e9c3791072074a463cb211f59074e0e98379118e2bec5828435165a309452e821106693096375820d099a1424407879f0f420d4c1ad8c2516692f160ff835b0dbd231e0e98379118e0b2c8f480c901d610d410b8af913c24bec3b348c786f2074c9518789066a2a3c10686e9042229142668509101e1e7c3d083530d7e3094463483ba3d22a7241cc5290a4e4ba22f2c17924fe4a4a0e9c3790a52149c0e985e50866090c30345e583a61794596831b19751e2e1fc89ee8bcb074c1bc92ad0bca0b040e980a904f60de42f9900d0486292c5688acb158e1b6c2ec8d7324ad187e064852d0a4e1b543698211015602b40d8836903ee35bc30f41d386f210d42f2837903a61e2c57d8b2d041a1bac612835307121e744058e050a111e2e04b82cb23d22be43738c2506a620e452782010f12133428488050e762f140bb836715bd074e05485e504da0de40e98afb165a2cd415e820d0dd62b343c5835307121e74405883924ae297241cc52724b11e2e375820d166a14b43c58a5d06b6133c404d22907111e2e15e8acd01921bac1068b350da61afc10880ab015a35bc5828ad909961424403880f0f061e7c4db87a116461e2c2f692a683a709b413d852d05962be457f81d3149e17cc3739257101220ec6b541d3a3d2181457886e7019217cc3668211015602b46b7878924f217642658613107220fc3c1880b0f9e26dc2848af503a617b4988461fa5e649222f2c3790c3e40342f24e058d8e1afc25e86a68bcb025c52286bf043a0e3c1a98a9d0a52149c2f992ad063a0c2c121836115422a7c5458607151a1b6c320837b02ee19b42f284331535179627b8e050bc9403635f821d06d60e3a30fca9d23d22a3c37483790a4e187c1a99259148a07fc1c4879d101640342849257097a2f8c55052598192084405581b106ca4c04924461f8c3e40368068a9a9ad735ac309500d886a0de26b7c6d50da6055c95381f7249205fc12d80288c3f1afc54e8c251ade47a41bc80c9151e1ba429686c70da608344638211015602b430f8789048e132c9248509254e060c40381570bda0d343c19279152e0b549414c258d8e1afc35448c7948a2a3c6b79259201a495a30fca9d23d20de406480a90a5a1b543698211015602b43c4861f026244248e081f68c3f025c946861f0ecf12547f5461fa3d218145498a8f041a1ba446385470d8e1afc2f983110d5249e46b781470bb2132c2848807100a202440787830f8620ec3cf82ff05f2104c30986df0ada187c1ee835718490de605483791336389c3028b0f017a13f42fa85f3261a29740fe8766a6234c44210476786360c744f78b330ece12548d98b2c86f30de471386050bea0b344c884fd04da17cc989531f897a30fa989c31b063a0c2c947920b13121b841bd8641092a4b0c4cc87832366205c1b0836d131619b40d5530d8bea1afc907c36b241d0de6986931306f14c5e42c8a9886f317d418d831d06160d841b68a9d1c4e18142f9837512fe2a4c0d58a8d13922a7c54581fd09fa02f436d837902ee19b41405313a61a0dac2fa530d8bea1afc8d9838f04324c32988c3b509154c3618e930995362724982c495153d4c0636386d30d7e1b34721917ea5f71694105525381e644c21bac3751489389e7138a9d13360afc56645f58bea2a74929899aa5eb2f2c51f8bc389222f0a979c06104cd3fa626b8c3e9db7022c0584bb39fae3b6c1ff8fe8944b28945d9521b831e0d427f7c04518dd3eae03282649c7738ec13a8e469c8701847214bdb819a486a3acc5711b761d642cb455f8dca08142af4bad8d8e1afc7f74a25944a12545d6476786c20db41b5830b15d22cd452e8ad906f205dc33686d9050319040a391a481530a047d580a90ece0c6454e85290a4e0d841b6836b063a0c2c18d8ae9166a29745998ad913de0de436c866d03f605dc320814717b6266c974c24325a310c43034bdb8be601ac15f8bdb159a21743028741017a2c3a639c01518e54b1690482668ecf0a047d580a906a62bec3b3879b86420c3418f8b3315b227bc372820507121e6c3c192c3048e16a4145476785021d9c57d524ba54e02b4925476785022a7415e8acd0592266c06480a90daa0bbc3b385a516664b144f78217086a2cb48e0848f22422c8a3b3c0a905022a7415e8acd0592266c0648fab0a5a149c36a86d30ad2)) (q (ReplayFast.packedGroup 6 0x448470384530975075e7ea82791d21069e57d8127822a17d421a81a7022a1dcc16586e903ae17d4007855d0d7e1b3454d820d0f12049c33382b2824f1814461870715260324297852d0a521b4c10b833517b630bc92580970ba214ac36a86c7148a02d426680150032142409388050f86104c1ed81d915310ace0d381151fd60b2c54d849525190a3e0a38cfa83b3063c25d912123b9069e007855d0d7e1b3433381150bea10d408a8feb0ee617d4064800f0ac6157457c848f092a0f5c57a928d15e60f2c0d341d7801e157435f86cd0cce04542fa8435248a1dcc302800f0a5e14b429486c70da61afc36681d705961ba47f58a931536056c3c48495251a085c19a8097202e076452280ad0156187c88486ab036645fa0ecc20d0ba2133428488050e761f0c5d48413151a0f6c54c918f031e1a9425c41d7822a17d421a87730192003c2b1855d1fd62be424a9209251a2bcc0d3c217024e0cd20bac6eb101104563b9800f0aba1afc3668115034e199c4cd8afb0412181458780bd0aca1574145831f04a62b64599864115f61b943028b0f09fa0ddc15886c70be627bc8ef81470f361e143c1835303b2205c0ba833705f1069e007855d0d7e1b343338773001e15942ae828b04a604541bc8605051e091c2b18fc90dc2075c167843702b6036c4b586c70d7e17cc10292c30f0a1dfc3e7879907120d4c35584d907ae265c1da81a683af04547e486e10ee6003c2b2855d0516094c1bc8605051e091c4c6843702b625ac05e864106f613f436385f30406051c96187850f061f3c0ec8817083e05d425183d915ee136425c41158ee6003c0eb84350aba1afc366866715f62cb437585650aba0a2c12a82b304a6181408a42f9869e2ba20ebc4350ee6003c2b2855d0516095415982530c0a1afc366866702b615942ae828b048e158c29685270daa188437483d71e460ed408a8ad716062c3459781d7066a29c452d81ff05f2190e18f89ec85f31b1c35f85f325862c5c3c2877f0f9e1e6420e838907b60d4c59384dd0d55075e2f986cd03ba085c4f692c3162e1e1494c87cf164e069e1ed841c822b158c2ae83d7076a149c2968f230aca0a2c12385470daa17cc10689dd066a025c538831f041a075c4f88adb11da23a45888b0714be051c266850919aa201c401880503aa1e0c3e3873b034e0bfc17c841d1752045432186450e9129c6297852d24dd27762f986cd03ba085c10881d713e22c445838a5f0ee2133494c85091656200c1ed87c70839075e24a89dd13ca278c4dc8641099a142466a880703ae1e0c17f41278ac61574297852d0a4e1b540938f228e930f743a446218aca15741458af915fa125431047738ee6276e7d4899b11a73f2c57d4839907647a457d82bd159920de4f089db058a27ba3b9c5290a4e4b420e9d001180d02a68958160801f003c29780a9046a074c2d4831f0e6e279a007c52f03a60c8429780a9046a003c0e984350b521cdc58b8771892a2c6a39bc3af0ad11886297852d0a52149c36a89e115fa085c218848f066a181c57a8af301920954093d121222e021c09345df806243aa2b6c68710290cee57c8339858a2b2a168c577078105b61fe885e80d3063c0c3845480a300c45b3805522cd003e05481d3001e01444cd80690c0a1cdc56640698a8e02a40e9826b001e01442d4899b046a0a2c12385290a4e181c58782b104a62b6416882a900d24664070874d0ea21d3c891882d103e36a47318c070b2e397428c83cf0bbe102c72d40698152074c00780510a8e08d42d4828b048e14a429386070552094c0b6826b13362c3c1588ad905a201a47088ee314e215bc77083cf0ad105b61358387064a0c9c0b642d1817a0aa42f9862104761d343a8874f22461dcc40f82d10676038475883390b2e01ec28c829286770dec27e8ee51e5e215c2cb859d083e14642b686e50f961f3414887830d720cec17d473785860c6457d4051863201422dcc03f04751046694874c80a309ac11a85290a8e3ea415486050b520a2c15880db00a218342ea85690b721d343aa91230e2a10447718e63079e00dc070807100aa40ca2dcc23b233200c471044119b52215c149926b1e4101467d48605051e09ac15485a9046a0a2c158825306f2091c27e85470be616e4208862104761d343aa91230e2a1cdc038805100aa0f3c81a47379d623ad497d86611f91188601880371c4510461d18fa90c0a0a3c15480db0a8e17cc05e92fb1f921b8432082390e9a448c208903b0cc240fa208c37b09fa215c20f87cb0f921f343c187c30d720bec208833b23a116e67d48605051e09ac15485a9046a0a2c15880db04a60de412384fd044a14a42a385f30eba08ec3a6875522461c5439087ab0b7218841d590308c43263442b80511c463a4c750807b23a210dc20483f101420cbc75684db09b20d541b98e8680a3014403b45b99f5218142f985b90672038477245b9859e234c14780bd22460dec27e8fa90552151c42b841f0f961f1c3e68783106e0c847e486e10c82184c35c82fb0b1e16e4310874a8e0b0b3c4c7428f95e20b3c4c8416d93de266c56c8b3305a2080c96181470ee21e143a78737047600c401d816c801f0a3c00743399cca0ac4729428f8d7e483c059400f83a602a411a800f0b5215a41d78b1880d316cc5668605161e02f411a85a90516) (ReplayFast.packedGroup 6 0x36c39e86e9086a1e6e5798ac90586264a39ec6e901b60c6421a8e268e4f34d41ae46e9829a2ccc0a68b2d092a1ae60a689ee86772f0458b414d8676036c0a68ac108430c7c41c433b81b6053418c831b1c91053606d833b10720c840a6433b863a05320afc3c30909053606d815f056a036c24a814d0675057e0af814d886a05320afc0db08420c640af442181b60c6424a84208c8f0e8c1eb46438fda206a222c9d106b205dc39e442195360b0456543f9858a292a18bc03122ce2d9a104cac9058a2bca0d5c5bd0bd5057e56782c1153d053606d8fa90632389a06dc00f0356036c0a6864306424b0459988e511ce473436683f913de1c9c2478b22829b181406d8b0f09fa003c47288e7239a06ac35f86cd133602f4321815f13de0c9418b8afb15b20ddc1048727164605341958b33091e2cb410d850f10ce45cc26b8b3514ba2ca41ad86df02f232f20afc6bf0d9a057c5908b3282bf191c596899b0c0a2c3c05e88e511ce47348bb8605161e13f435f85f30d9a057c222848915b212140ee837b0c820ed4287910709ae2cd459484210db219ac926464786420fe2321c0db163118be16f834c8713427490b908a824f006c01280b481b706ac1908127086a036a1bcc3650699036e0d58c2512d630947e486e1001e180c3008a71024e06ac35f8493225245cc2f580db061a0de45d68147162618bc4c6899512f6081409b835b05aa0e249668cfa8c5f1764167820315ea293c09b809f09a20b7c91c8ade891b060c703415f84a6057c89b862d061104de36386cd088a18ba093c1ab0642049c0d58643026e058c463433385da499209bc127165e1b3400786030c0206ac4708c2515f22dec09b8ad70c82051c10280c90dd20ddc3028b0d09fa1b1c2f98b1714fa11141da848903ca0774075901709762c0c59383db083a1f2c3e887cd0f061e7c35c82fd071219bc16a8332889b01040a1433386a61e6a09bc25319a9049e0d58321024e1b9c61281ab0c021b1c226848d019223bc106898713e22c9491f831715b6405c58d8b07066604dc2844333899a132c25f8a5f166e191459541378c8e0ddc27b86c70be6201c401880f0f0620543cf89b725061e8412382d506660d4c5ed8aeb069a060c8e081370169261e247831f13d123be57e848f15e912367e4848f15ea0b3c4ca444d824e1b9c61286010c06181400786cd11de03244c3848d0d8e17cc366844d13ca27841068bc114fa11141da848903ca0774075901713c612ec4f584bf07b61424948841c91df1804301800f0d9a486453887272251113610b844d247d1236477854502aa0e841ce848c964316ac3334a7196420b3c46888d50a89049e093832103551dc61d0839d0909049e0b188c7184a049c4c386010c06003c36386cd0ee229c42a28a7d088a18bc17383cf08cd33560af8309226e32ee11983a10c5a1512612c31903552f063b889e691df2234447854491c723ac477854491c323844718544962312544474773836602d20d5c1ab0bea10d40d585f50ee6085c4c380c9001e2c444738b2d239a03ac2268b23091e0c8c5994b11835617d43b98217130e032400780eb16220b2c46a8af9239a113457a832317812c463b98a9b064606ac2fa80c90ee6085c075800f1622113454b8bc1891e3faa226c6d50d9a47148909117089a021c0208d088ee706ac2fa8435035617d44c3800f0d7e1b345e0877311ce27bc59691cd092a2ccc3338c2509222c8a3b9cbc1035617d44c3800f0d7e1b3494687730596235457c91cd092a2bf43338491184a2bd23b9c6cd15362c4498286590ee637c4612c3d314f92f0658c8a9503560b2c57941ab848606aa55cc3cd07ad29c61d0839d11c61214532c49111bd261e118822f118506ae18d81aa8e4f11148e241ab8c0a1afc5388a65044246cc1a98987220e45cc61f84bd09ae2ae40d5899b161e2c1459a8a5d1652080c03580bd0cd6027c1ed88550e4e03920d5c2cd03560dd44c8898f10b2265a55cca9d15262a4455093171489299618e8ab914c92c86438886f0a892c4646288c923992ae6538849513b929f6222848494e34a3c4f74a659f7a2cb24eed20b1665261e79a8b1891db0f6c60941a78916069c24248e9811a0a8a42dd15124da4552404c85b035109b613d826d1ca11e6e1a68ae68f130d6c52d47738d7e1b343338a9e8e9312544f146e584fe09cc13c8fa68c8b13849194413882619144c682bd130d19164bf841397820b2415f8ac4822b057c184400f822a0c6c209800f13dd104e08a831b001e0454209824306323922209c00f022a0c64947433797b64922007c00f02b6045420991b3066e003a209c413165a104c38c81148827045418e84130dca0c64905864515351b962098115063212549054645859a29f2310c4911571187e02a92e314ca01c2251c36d02b5104e0078115255a056a1e5c15b066f1a9461f433586f6191c94589b685f30fe459642b383b612da0ecc4e308d5069e0ac8454824f12547e44115822a17d421a800f0aba1afc3668667024e1dcc3028b0f165a04540d385f50192003c2e8852f0a5a14a436a86c70da61afc0ad8b050f16085c19a8097202e076452e861f015a02ac3559109036607da0ecc6eb041a1b5436386bf099a1424402880f0e761f0c3cf8ba908261e8457483db06a62ca435584dd031e))) (q (q (ReplayFast.packedGroup 6 0x45a4935526f87aa011a8b4cc0b1422156c01f84ff0a0a10dc06b827922d149b64168d22875349ec1d4526b87aa362a508c5030a0a014c02a8a109bb3011c6a8c46f25c5104607a80f31aa24b946ec425181ea186c220418d80f60634289851104a20a4a0c6c23b031a1d3428c912305250ab62a7827d05590636208823a831306340c443ed8cf215141f684b8831f063c340834ca4cb01241d94189831200a21f7c4430ca24adc24386c50ca607942f6854507de12ea92cc36d071d490e0c79242a49b26cc6e146798cf219f42a2524b8ab21a4c5c2524992da0eea905c55724151b7e00b86dea48b45dc5fb5199a2ee46646d851c5a38a47a266bcb6719ad450e01c91430f760eb22ddc6390fc6210a041c4fd09f2020c2dd83ea9a830b9c6a0512987c644a48e85233803e050a914cde1136632b26d8c4fb09ee36c28a1c4fd09f2450a3c3c78705fd485e3d487e522fd485622d8c88a3a313e427b91d0a4170eac8e791e989f213ec8efc61b0875474634784d2887b13ec27b8169093210f48e2c7d30fc146663f287b487c713f427c85b107c545fe0b48498a2ef13f427d9318a2cf1f9424c514380fa0f9221ec4f909f603d421e51298f5e1fda0bdc055077502068918081052a05ec37d42d78c460b5a890c5b107d144063a68b66a1d71ee43ab8b66a17b1a442a885dc82eb08340ba464f8706193c36b50398c7e1b3417f82470575355e04a8d56a06b0dc43575033a20209a2815c3432529405e2ac92da9f3b3e747c083fb1f2540363838fcb07e9400631486250dad3fae6cc87071f97033488c4fc98afe099a325c12902764802324c64b0c9215127dec59f1f793f0e3628bc89f7b16941224fad8dda1a9a7d5c09703893e9e2f09269014901de326848a80eb01dc00080749eaf155c41e861d248d3cd61b292a49e47161436b499393262bcc1678b189e3f17241f8483f89d21aba090c6bb0d8a199a08dc121000a046a309c55d0a6216fc33285ac883f09e476641d380aa18342a4827f03a507561ed85f70db61764262866b0c2620fc3cb87cf0952075420f4ee581ea03cc8294dcd8dce1b745b54d458aa232825edc0351a89171e2e38dcc94fb156c5ed49b3837e26ca4f2c5d113c9280e33b8a0292fb080c4be46518ca229f2433c21b10cd3b860198d909d9b15548cc414d8cf60532322c6750c8916262c48faa9cbb171480b4aab873a2aaa72ac4f924e9304e27e8c12986f03d461b48c79f5a231c95e4e53895610925d7c47f08ad289e5138bae96f717141f84abd95de2dec5284ab78cc238124ebcabd156e124c4eb4e51a5b218f271dc1e5096d1fe63fc87a6974f131c2668ba69a6b34d47664e058aae00f490a863c93b3032407545838b06098a4eac4591bbd188631089d9091e2752310c4950c4135ce3738d730a1137362c18e549adf160421486068f3b1e7457c4d6b842e281c0b94b4996922bea69acfc107fe3f0a694c56303551b961558bb884db1b941368e3a8ed71dac0384d0999760cb266ac5571ff5288613c8a20997b03d48fa4cbb86060bd2647c03100de45948a54c25803e099a5edc5530a9a3fe25e5c54f0aaa156c8684bc3806646725dcc27717712f0630d861d1ce12ef630e863a9473137451c4bad801647d24d9c04108b626ca5d2c019191d2e1630d863a95af155451f462d8c5a2b5a4f2c5532329081610289e49413130c5ba4a0386ce0d3a3a4c749160d1ae65b186b91405279650489e496f70d545704b49969229725b4c55d0bd52d9648789351176249c48c89550c82131c32142fb8c820bea5b0c6a505de11aa3cec79d14b5289e5d28491144d2d261aa8ae88f3b0d5457346ad8d5a1e745114b4786aa277a597c39d07360f5a102ca09040a07fc4e148098222119a34bc66d02ee202434b4b2b85c20bd23e1c7c310092c9694c84f0884b171421283f09643137435348659e3e42f4432840d0812430258dc13f03992c5e27186aa9627136c9194aeb860a0a2a4bec20503f625f256dc3c31a012b5e08884549583136435342d180b60b4251cc45708cd28b62488b488ba712542e94a05820e11824f8c61d1b9923b627e88ec93d70fec2048f209367041c0a1498da5ea26344f88a38931b12542498bbc930f26cc4c6898713d627c62478a2c931b26cc4c68bc313e126ce4d9898713d6123c50282c513ed261e24a8493130d26ce4c689f1092226ca538c3ff1f01019e063806694cf15bc0874a3f806245a2510c03122ce08da504c20d0402081c4dd4a0783ba40aa4f8ca3f14120b144fe49eb9472281c16289fa93d31dc496749e5940e07ec5334987930e2d1a3e8c4d109922e1236ac6d50d8e1b4c35f87d0932b17141fa498d97962da41628b4c930f2ef41628b6492d7021c04281f68ee7021c3b948ef8b8e0a8a469c0eb019220e240dc09103ed1f468f182688f4306b405a479d891e288239ec3a107361182374ccbb08cd1b7e01181428d7312545b045d389262d1a1bac36d236505361b282df0ba5036e1ba8a5c801f003c190800f01b60c7441c400f829a003c06d8420829b0c6c007c6b90dd21afc00791730f41003e374873d0f42053406d800f0d7e2b3457d88d314ba08144cd821f160a06ac5d68b3506b61b7c3ce87cf0a1e135c2198b2922aa2c3a321c4fd22a219bc32147cb95e22bbc1ed8af68f43) (ReplayFast.packedGroup 6 0x5a4037870d0e22448c37d871d1b5203b477280a1055212ac6a3819323ae13c427685391a0228e2180c3d3209e07742e885cd012a1c1c1568d470862414c243846f135a26042ec82cb13622684378838b0d510a16083840b0a460f4c8278e6b00aa0384016840d20aa1014828826b00e21c3438791230dfa1d3c20f8fb1050a3ffc68e8301012a4062291c1070816415c2ef8fff0c1a1524206905503f21014828852304d60f5c98a8e6b203203843a1859d0cc2416a3a1c5b300f600b440e88251042448c38a8721105a472c03a80a10bba05a422245df820e102c3068549081a4154202905104ea15c42cb881d22461bf468e9019012a4c54180904e8a47482482b8e6b07ae45c4070827f262a108c8f58589130644dc729922a860345b4180846f082e326c82944ad805a1d12213c4050816041c828801d012a099480c82a91b510ab62e484ad07ed052e6ab91e507e504668b387b4811f023c21383f2820f148c08c8405081a0f5408390671ec241a473792250ace41ac7da86610559041e1ea85230232041c7b38e2b0a92052c7b180111ed5052e2918055005a04642068f6518fe31ec1ca843908b212ac6ef8d571e6e3d1c112807b0b66014488090eb0df6037c06c808125c6052c07fc0ff0e85041e1ea8523076a101420680490bbe41e473990750aa20044836845d020e377c1d9852b1a7d177e1ea8523244a117c2a385290a56159c64485df150e3eec73a907d006e0154237861b0f621d3442647b18dfa1f4c1dd843b082e127c1f845df8a46177c0088fbf1cf243ac6a8401188de15bc1ca86610c361f54008800b077e1ed437e87b1106a207440891390c65177e7db8e71055a19848394523823210342ef8549079e39b47af9061244a159c8328fb30cc209f45b387530e9e20d440f859d0bb2446a08cc5230232177e1ea83cf20c5046620685df0a46046401a8549079e39b46979064938f186c80b4119823211646ae45238bbe00d42918459138e323c6b487451ce135a607a87d58c3615bc2a8846f0cc210fc3ea87d3103e21046c14c8f950e02641ea8e74950f0f5483749c78bbe148c22c9073013239e2291c40d20f21034739840d00aa271c7dc81690a45271e20681130ba2025c1ea907502d2198417686af208e07340cf8691150e0c8c4e345238aa2323a08cc3cf20bd02660b480f5073200d402a846f1ad2148c28d83bf0f721cd438b8013023202640374d6982d203d401a805508de10fc6b487dc991f21446478755013e1ccc08d4d2f8cc22a9e0b48cc48bbf10142068ddf154e34bc00c80ed00460ecc29485df02d2336c7dc8d471f6934be69785df954e377c1ea83cf0bbe41bc7dd816901ea336a2efc03502d2177c7d98fb700aa11bc97180f50f7235a639a87170232027c0374d2f9ad234bc5538ddf080a47743b2846d1ad935a66978aa7081a35ec83691dd08da35a26bdcd6908de35761e790609a7f47742368d3f0eca35747dc4d3f9a7e3ed26b6cfb507aa0f3c8348d3f9a7e41726b4cddf1f720f541e790751abb418469fd0eb25c534be29583b3002e14e430a8aa7080a103469783d5079e41d483490631a8e0fd41fb805520de105c24f80f508de49242204d2f954e05a429583b3002e14e430a8ddf080a10342ef8fb91f6a0fdc1e7849f1f6634bc6a38fb69a5f03d4220896d1aa1177e2a4803516ce09f43aa85df0e661c5404f807300160462553cddf07aa0f3c73a8e6d0ade38f42aa8e79229e19843a9874f106a207c6b6863c8ecb12ac22a425384a60aea394c1470e520a3a2f2c5e30eca46fa264c4c90bc9014613e80509347268c4c282cf154d268e16582cd134534761558da8814f01f40d28403014d33761558dba99ab140c93346278c4e0b82662c61b01ea4bc2241c4830799329610881c89133026c1398bd89037142493884a88c5f19ec31746038192230c88c81f70c064bca046c29f011a206a44bc899112e00a216bc0fd05ad317e2a78238815302a40fb4c5b8aa615342ab90fa9883153466a4c0ba5762cca5f7c5310a5216b25a8c5350a5a16b2570c5370a5e16b2568c53b0a5a179a508d137220927062c981d4857b038405142a7806a067c053418d870206346c982a70a864bdc6208d7b080a27045688a111aba0af41628385054216bc1768c5f19892b4615392f703e607841c2837f15a203ac7d44ad186fe2bea508c2c505862b841aa83571f4d27060c68d93054e4bdc62083810a8635ec2028385158d0a9e0c68d1d16a20a9c6ae82ef054e35746c982ed198a469c12742a7870a0e04561837f158a1b2c361835306ae1aa4568418d870207840f4838506fe06341a992f91a3a2d445628ac306620d5469f8a4b05ce3eac153418d81362fbc13980531aba4be45a88d1d05da331401882ef031a093a208c5b30bc50c5e5348b79099e2dda05bc0b71b160c5c66e8a11181637246da89c11a5e316c8dd8df50816154c43185b308221e9c652882d05e6178c6fd86911ad1104618b8cdd082237ec89f87ad0e6a047c0cf82ed1ad1302e508831719ba0bb405b8d8b1bf6155c36486c11ad21aac0ad8df507fa16c498383ac942302dc6c58033181502de18b8cdd0ace012c1e783d5181636bc02383a5005e05a405b826b033237ea3a2c0e103a50c5e8b48745008e13fc28284371816035c5088316a2d3)) (q (ReplayFast.packedGroup 6 0x17fc06187c918261fb423984a485fb12f41ce839f07421dc42438d3f1a3a18fc36286cd028a07940f684bb085a21d417e87850efe1e6440b88a912b224e43b588bf03f605e4688890910e22f144b287291256257c1ed86b28ed734fc1ce83a1090e07b41cf87710d9a10b449c81e50d8a12ec4ac8d1d115218fc0a2887505fa1e143e7880b1126257c4959155121221c421a876a9127081c64484e9139a259240bcdfb073a0e8468e848703ba079440b8893092a227447d92b3111523ee25e81931219224e6fd8817073a0e8424381dd03ca12f44a092b31219205e3b8863f073a0e84243814510ea0bf43c1837b03da0e7c366842d03ca1b1425d8729112623ec1ce83a1090e07b41cf87710d9a10b40f286c5097618fc49f8931128e13e433586d9102e17dc4a148fb89ca22e445988c109f219ac36c88170bee22f247bc92109ca22c2449c771073a0e84243863f1a3a051443a82fd0efe1e643c281e5073e1b1425d81ed0d9a224c1ce839f085a009c01080250036225c492891f03f605e447a8d1111f51ca6271872891271dc41ce83a1090e18fc0a2887505fa1dfc3cc87850f9e1e5c0f686cd03ca1b1425e839d073e10b41d084bb11ea224c47b8bc52366235247bc93b22aa256a47ac871178a23d2449c90b11fa240c1ed919a90eb0e741d08d1d1a7e32544498913092a243c21a891110ea0b3c163887111ed1ace40587970d652436486853f0a5a14ec29a849511c124361ce83a1090e051468e8d3f192a224c454888b114a08043718509100e1e0c67d4729873a0e8424381e5073e1dc436284bb03da347469f8c95121a251444e893f06f6322427c894109ce10d445a887d03f605e463d87289c97490c48a4dfb85de37ea4e3c037138d38f624989449bf747cc46d45b98ab616e26fac31123f5372619882d9221a46fa6dac13908cd36be11285550b624b4c8a544638272118a6c9c5531c95362e43888fa9b0717e42fb8d7b91f6035448f46b390aa1acc21344a7827e47ca23cc81908e211e489984a689671364259487190e2090c46a4d6d801e48aa6b4c30704cd21c643888d4993716ac59748e7873a0e8427d84fd1136326c4994871863221c446482cd11cd324e649895f0dce258a649c6e10dc62572302c39b074204fc23144b3873e0e8425944db89b6324a06ac605073a0e7c06a842c9abb07940ee81c89a7f19343b84d1d873a0e8464dc155090d324e0c284b48be70e741cf85f30bee10b44984c8f87360e7c432892098f70e741cf80bb017a31ea644c495092232244a2864d127931fe1ce83a1028e052463f4c8989221dc449e46b181aa1ac263fc90d192a24f263dc9310d6223fa60ac17f025207225d9cf7717650b2652782c912f52f2e8e78440975f0ffc84d4b6b8d3e1a6436b4b25964a13d25a9d00108a92b1e233833a950f1a6c2284a7d958e2a441608b049473133c10091c89423284476980391f9d284601b803f1e11275e2de85bf0dad274e41c85f5136b003c29149b1936a0b245b549ada39a15142e1911893431a7c23549958b7a170c915498393a612545594981a60a2a6a408d287132a20423a4c7491605213e815838d0dad0a6e14d86012455204638382b68fab2f2c53e8fd70a923f523c5c78b16591ec657e876b9f5e2cca310c62113ad1d8625584f08e8b12ac23347438aae48420cac03d0759032e06580c507e9059667180b481e30654078811e81df05940778c928e230cc45a982948cab156c60a45df8dda3f0c354452381920aea213c20109861422180c5c3185d0a16427811a822b195408a4191895618b2083c3011066041c20582851f6206441358ecd0eaa1c8438a874d22461554083840b1cd600b42029051081a03848ae80711bfe05a40b5800900aa3ffc050904f050e4c5482b90190c1a16cc8e584450bb90a160c8810708160a24141828520ad0c06083840b032209ac3ab8ecd1f620c0414490568603102c083819104d61d5c7668fb10bbe0a0c7ff41918816041c0c88e6a850b177c7ff419183220a142058107031a350c2069055080a414418090530956023c08583d708460fcc1f880930a722ebc0fb4301820e102c82d83990872102c083819120ae152420290510c360c0482793150846406433084271ffe15c413b833d0ec1109e50891ea8603102c0838191095a415a0c8c40b020e103482a840520a20f4c735904f00aa06442e680950e0e355c6a38417093e414c23783bb0f6a1f648ef81070816416a0c8c10708164064083840b07a6413c7358055005a03840c8807100de09e40b48fb105e23d720c8c107081639ac1e9904f00aa0c047ff857f01c201ec1148395005a0a140c68d43081a415420290510e1a1c4489186fb0e3a109c6d491cb01da0284154832f03260994030805d03ee12bc0c8430181c200b43a242858816041c2069055080a414429183d31cd6413c01680e100aa0a1418090190e863ffc3a2c2730ed634723a1c40b020e1014828840d20aa148c73580e1050a0c040ef857f0e860074132800f22311d0e2058107080a414420690550a4639ac0708285060206346a18743055a0f4c28681dd02e21ec41f983f50956121c3a247b18862479471347458b8a19944634743820e102c2029051081a41542918e6b01c20a14180901900f608a41e9904f072a0154016850d1eba) (q (ReplayFast.packedGroup 6 0x3ec25e8391073602fc64981d10402064c0fd84f1041a257c4ac8939084e0f6c4018a110fd6004a106c193073e0e8425d82d5092a24d44ae85f71c0e2d9205fc8df017e03043b886bd073a0e8424386cd073e07b421681e50d8a12ec43a837b0c7e34fc1f2843503aa45cc45c88b3117a230443684f907b61b6c2fb866b017a20643e7922e83ab2b441ce87710d9a0e7c1d0848703da10b40f286c5097624fc4988943128e0f6c0ea85d90cc243c2060c4e709c622d205fc8df0ee20e741d084870d9a0e7c0f6842d03ca1b1425d887506f6051407d82d5018207ec05f84e3127e24c44a1817907b617cc6098435017a21f205fc8df01f60b540608771073a0e8424381e5073e1b1425d814510ea12f410680bf12ae10d444082c7059e21c4481420d873a1dc4366839f0742121c0f6842d126e10d443d82c7059e21c447e40bf83f60dec21a80be81830e743b886cd073e0e8424381ed085a079436284bb10ea0dec31f8d1d1a7e12f445488a31136229c37085f70c8622541a6835310b222ac271889c817f0e6c1cf83db142205e427c839100261fc43fa87cd0f3e1d0493980bd11ea21ca009c1790456215425286b701fa4b7460987dd017e0304009420184560e441cd839f114a22a4451889b11ce1b8c100817907b6109c50888030fd61c2425280bf018203f44d492dc83a30e743b886cd073e0e8424381ed085a079436284bb10ea0dec0a2863f1a3a34fc25e820d114a222c44e88a91146226c47386e309d20f6c455866b03a21e1440c85ff20722242106c2d506f2125410688ba86f30e743b886cd073e0e8424381ed085a079436284bb1a7e12f44af88bf12b224e444988030fd645441bc891a87cb251427288be85fb0ffc84f40fb85fa03ec1f288b708e3129c49e4445924212a40138021004a006c4938491112d110609991f2883b2504248889c87cb236c07d83e5094e1062106c4a7128103564a28941127e124444e832911aa08344a191af10061f1c3f5844101aa24c4918841c81ab0354218879a88830f6c49880d5086223fc163887c883322ec24888b50952222a1f2c3e5076d06761ce839f074206721dbc39d073e0e8445a84db09ce24fc490842f128e250c56883b712610f961ce839f0742139427184d7116222e4460842f117a2b4445983b78bb20f6c0ced0e708de436207dc3b71bf606741f4892101f60edc6fd83e909260f920cec19d01f60edc24980ff033e106404f841b09c6135c220843510d511061cd839f15a22ecc9908435085e21ec440813907b63dea20dc43510f9106649083e5804e0084012801b0952225a0cec0fb076e123c2498dfb097a2504452887707ca0fa407f8179033a027c44182170862276449a847312090fa6394881b07fe1fb21f2c48f124d0ede17e88de874f0f944a682c7059e21c448040fb85fa03ec1db8951127a138c26b892312a625241d383e9126621644a643e981aa10cc40b8900874f0d6c1d343e5886a21fa1dbc0fb076e248407f8435013e21f21dbc3b701f637ec27183e510e2235437b831d121246b44b182c7110d0f961ad892f01fe10d404f8888876f37ec394881b0fda0ffc46c43a7863a235207dc2fd1bf603ec49e81970e52206c3f683ff1241065e0c9839f074225144a08c89113a0ca446a8355122a490c27640fb85fa12f41cf83a10f9203ec4a589490402490c26e891712a6227c22240fb8f9237ec43b80fb01ff0e6c1d080ff08de3b549908f0a81ff0e6c1ce8f0726423b4207dc39b073a0e7c1d080fb01fe065c99081a9a17611bc8584197873a0e7c1d08fdb08de3f8a07fc0ff08de0e6c1ce81971f9a271c85c419780fa0e7401c83ff074e1e8c3d783e90a2614748ce931b1fc103fe1cd839d074203fc7ee9321216503fe03e819f032e080427d83a108ea11dc07f86dd035200e41ff9321074e3fc43d1919d0f5e26aa0d4c07d07360e847e88d81219200dc344884d202e1d3428e87af08320faa07fc39b074203fc7e890c9006e1564728884c81ff01f427d8391074200e41ff83a70f461ea43d7883507d20f94289851d0a3e0edc20d86330df6379407f40fb840212f41ce83a10e5201f43f6803907fe0e9c3d187a90f5e1f4c41a83e92242144c28e85b50b6e03ec8e48633214503ee10084fb097a11bc23884411ac603d407d81a90e72205484a86dd0c651fb61cd839d07421fb243bc39b073a0e7c1d089552486137448c892712c20d64394881b07fe1fb6842846f21011f263e487ed126a0354482843111060b1c4ae47ed8f9205e417e87ed10ee24cc06a8901058a253243bc2fd02f21f243f6849110ee0e6c1d0846711f6035409c889090ef12441cd83a10552119c43b88fa921704e44354877870e10c443b48fb8272226a44fc11323e5206e1ce83a11df211bc77e47ed840221c446a881b0922227c4548909127210c41be87ed01760c4c8e18912913f0ca4448889b08621fb416388a6903721c448089330862205e43f82c712991fb6443832910d51f2617e84bd0d661dae29f852d0a7614d44704729873a0e7c1d0908f08de425a359c17907360e841008a651b6a1aca254c39b074236d220ec4a9094a1adc237841c8d6714fc01380210a5a009429d85350036227c44b83db08e6224443886eb0a12206c40186b70f8e1fac20e846f094911ce1ed837d22aa) (ReplayFast.packedGroup 6 0x19ae2ab84070d1e2efc42f466988ba287a325c2e105c6463a324c7a90f4a20d440f911a87370e6c437464390ca235a31fc48302e518ce3568a2680bf018c02f45a58b4a167c23b4623a136100485246058302071a2ffc0950b9a0a8a1b4c18306d232922fcc0d3005117de0568ce48be702ac05684828bdb46042949205231219f40458045213202c48c384df194a117465745e78ac645e22dbc001001604722dac0870f41167636d85d92525166e26b850f03ba4a622c0c59d0a22166a0b5c02f18a5038e071816b00e915e62c08f228027004c4d6454580264a221f6c01307d914fe009867887df004c1f741898026062229dc0132309060600981808a6b004c7de452d8026192228fc0130c95144e009857889e7004c55144db8026493a25ac01322e912ce00991cc8953004c8c144a7802645ba252c01323410916009824482af004c0ab44838026442223cc0130bd900a6009802888ef004c2a2414b8e0e052c5bd8fca88eb1a3c2f04473a23e1a3c38f8723106a20cc31d851d10d111c601d84638c3a405a1dbc52b076d11161ff9142888319d459044278b0a120a20eccf71131106e2ad8c4088331bac6e643e980260aa41b7920080af13e402b43e586b21a5a1dbc5330dd10cd627d8334874f08a45fd43a1820e3ba21cfc64d17910e76377925a86270dbc189839b10de46c41c8c39111a10e6e1b780d70586321c18c88d086270c4c1b78391858a2392189c31311a10de62008e8e862708cc118831911ca0c4c47886db07220d2c33483788723239447886db06260c64467866d06f30dbc46282490bf20df4117831d06362b84475888d0b2619049618d0d25150c4e4668233045e0454189888d11ba0c5424988ea86ef115c232436f91960a3e007862a850319d43554253851e0dbc4e8420d80261b147de8bc883b70d341a485cb171507560df808b2479074601e80f516e60eaa0d4cbc11cf2188c754419d826204e427641978d8e1aaa0a4c0551441051636286aa824f432c7878403217d03fe8038f2521861014789401b89fa006a07dcc63213a422c1fd90a681ab1bc492c40c18dde219a05fc841170902ee2a58c0110a5009e0648252804b0d949424021955a210200dc5ff16b1004e1cd83a10026006c68e802108c20352010c39d0742006c24381dd00261dc435e850f1a3a0e6c452846101f5006e01380210026009400d84a9017638a421a80af15a2323a05dc0210952250405d802100260e6c1d0848f017e118c4a240bf8646008205dc02100260e6c1d084631279009e010844111b50086009839b07421184013893d002602ec010873d083a30fc3798435085e2354287896706ee076c0ef84b5113a052445a8943127e21f449885f318f624840bc88ec804300840098c3f11aa02fc249843512c60b3c44340bf802630fc46a8435114e0b3c43540bb802602ec3028e3d113902ee0098a490289009e009873d0175004e00980270952250a013c013165e009c64d832911aa0b2c464402780260c7c5a84013804e02fc0098491111d004e009876a80432294249895e8027004c012801b0182139401040c1804e02fc0098025003610d40578193076d009e69f80270326030427284e707ca075449040c19a7e347429f852d0a7614d44708b1111c502fe2388027824e004a010c435015d004e1d0802100260e6c0134021804202fc060893d1a3a0356644889c8183123c4a240bf804234fc19180bb8a0e107449e40218042004c1cd83a1004f0bc423340219282009c05d80bf12420fa406084b3127e106c217809f12620f6c01040c183260e7c1d0894709e60d6472540bf804e14b429d89211b3e02fa05dc0270a5a14ec45a84e701762482013c0271a3a0e9a013c0271a7e0e9a013c39d073e0e8449e889d128a1dc4243887518fe1b1436681e503da0dec21a84bb085a21f449f8943126224841018c7b0be60f6c0ea8c1302f20302009c013004e1daa05dc5ef017d004e009848f017602fc01384bd0a5a14ec1d085e701fe106427480d481ff02ec00980bf0a5a14ec2f386a507d21244247802708da12f41cd83a1032e1374233819d1216027c07f419d886223ec35981391145035668780d4828b129c20e40bb804e111400940278026083456880bf004e08340098ad1017e24bc21a88791252360c36d8145124a19ac05d84fb097a248427288b103fa05e472a8478828b135c49040bb817a02ec6bd40bf87360e741d080bf028a06a420281d11e1502fe1ce83a1017e06741ff8f2908de3c62106c4b309c610bc490820d0502106a106c20d12610a06273809f115d0836009802107b624fa0e8c46f1e0d06a61cd839d073e0e840d4414588160ff401040bf87360e741d090c708de42da013c37706fa362a010c39d073e0e8478a846f1e39004e46f8d3f1a3a004c0a288f7004e0084012801b017e225a0a2c39d0ee20e7c1d0848703ca1b1425d8193028a074427842018bee35ca0e8cd1d004e0084012801b112e21d40fd839d0ee21b341cf83a1090e07b421681e50d8a12ec1bd8d3f1256249448f892f09f205e436c866b086a24a443c8d83017a0a020a2c14509c624820a2cd1d004e0084012801b112e34fc05f40fb9912250205fc927092a24aa009c39d11be1dc4366839f0742121c0f6842d03ca1b1425d887506f6051468e8d3f192a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113c30e861b0b3e1c7c394816904de1d046a68d0504660b8c68a8c810b4a007c39c82e08e83140c28092e508ae309467a47298a061404496471f802202dc6aa82e71a99141604e8cab19de0f5428245db8cb21b04367866707aa176a37fc011016e33646aa8c708bb702745e18cc90062156431c884b0eae09e411d45059b3a13ae13c865487c309f4937426f806209bc4d743a58576261a19ed11d1085071609884ec813b027419e81c503ea1b4c14182bb0d92078c0f582ed05ca0c641a689db053e0224075409d838a07d4369828305760a24483804705560e9404e8c190c1a2b3204ec1c503ea1b4c14182bb0512011c17881f10d8213fc28181e30d9e140428291a317fe05cc3338c1f013a19842ed83db167d0e960e282890506241c1558047074a09ac3a083e11b750cf60e28be705120e94023826b1a721d0401781690cc21bfa184c61b067907163cd83a505e207c40f181eb0a0214140b991b70612468c17691d3102607142758d6117e635fc0cf89be89d70c248e9879b236e204c17685050a02468c178871f074a011c2a684eb07fe359c5ff819f02d20a12275c2f103e2078c0b986c10d9e199c39443098f361b0436782ed0cce1b2436086a9002202dc27f850109d613c48db82f10a06140418491e708cd0c268db81f103c60bc40b9879b0d82140c367850507ae47ac184920f06591e6e17681e305e21e6c17285610d820e3c0f881e30d9e05cc19691fb06111e6e0fa81e3063a0c448c680eb0da607d48fe82bb08251e165f9919d183d1d7e13a875e8eef140c2808beb23ce30123b7cd9d183e2e5c01892af23221dae018805304de01ca3afca6310c11cf601182a48e730a641a7471f8e3e00f40198bd68e3f32340178bf28dd333645ef8c708d8f00f458a44c388de130c4b692dc898711bc8b644c18ab22ef2227c61b0c3a113c66c44a18c7614748d4444fa5ca32fa1f8c0f31ab509c6123827104ee2f72008c44f0982064c1f88139002213fc58184c10326004428086c709861282260c44f0dd21c7c09f801109fe14042608b768e3f1c7c374472989fe140c04e471f897a2eda260cb7909822dd2386cba1141d1ba6227801107e21ba409c89bc8dd3004427f8a6f092229aa227c011097a078c0f5844f038e294428080110dd2130c58046e9802213fc58145978b2629cc2608a6c889f004427f8b03097a113c8a380111706123c248859709821b665c783231429165e2808b870646283a2c9c4c3099e2e22250c491141d113e25e86c90d82056c355837107ba12f42818501174a115c23283f18022140436c8a0914d10f7629c852b0bd5004627f850500220f7422783f11afe10dc1e980d71b462ffc02a8033094232640b4806f0e2e1eb47708dd68943004422783f107ba1ba46e9855d09422e0429c85ea8943113c00883dd07a6368c28185011b8a11bc25084bf163d1286227801109fe0fc41ee83d31b46371423784bd0a0611845d1444f87f60fc41ee83d31af210046cb855d0a0614042f585390b26113c6c384a1173d164e1ee840107f60fc46cb855d0bd614e425e846b170211821f8c3d507bb004427f85050b2e100c1fd873907ba204c21b80d717e6011c13f86d303ea140c28283d7076a47ac3bb82bb00a64a8469082ab0e5236ec1f88cc887bb1ce4008859708060f742c945db8a0614045a589f909262d122c9c0470eee091c36981f509fe141421b83cf01ae2fe4625805304ee0aec9508d270e520aac6678dbb07e30e941f0c3f10ebd0f7600885970b260e5c02389750d821b3c2808505183e199c2a586610bb630149728beb045618743c688410e960f741f08b9c8bb7140c280873c8b271ce40088597008e1b0427f86cf0a0a164c2ed83a50cd21c7c333843701ae1c34281850119de3364330873d8942253a386c05504f600c4038861f0e2e11bc4138b4f1bd5164e0088597005e044c0238055072e12f40f886c109fe140c0f186cf0a0205a433381730c6626343b784650cc2164c972816b1ab61c3411580f30dfa1bec1ef8d4a8e7300442cb83fb0802011c25e86c90d82365c1e78c191b72344c13f86a71c161ce42a586611bc6166469988250bb60fc638a816a8023140428291bb00220fc22cbc04709fe14142cb86e91afe374c204854d18a210dc06b8bff04fe1dac69592a105522ee439e476b808e09fc2a686e50e7b1ddc02a8c208b2f1cf42cb85c31a562ffc28284ff086e035c02381f10a06078c367872919a60bc40b9815b1792231a2cbc0471ba60f3c5ff8da30c1a09fc2cb473d808e1cf43b8860d1ba51cf65ff80470ed6334c13e873d0ee3158c2f5476b808e159c13f85eb0e7b165c1e78da28b2f011c6e9854900aa011c4ba8597103a209437e87151aa205ac39e8dc48e83014c02a87768e5300c43f980510e9a1ca43bb473d9a66176a39cc4ff0a061404250846f1776132c5da4729a222337238fc54b0a9e33ba379c61b0c3a1bae6c392e51a851ba620384011afd004629885010a0a29e48c483f30dd200748cf86eb081a312c6358c570aa20f5400880468dd7283463346e98dd2365c2068c448dd3101c2048c668db313fc53b84ff0a022e9c5bb46c794f629aa359c9f5092a2d0a34bc983155d1a262c48d008cfb18742a886910b6618ec42091230eea1c4233cc289236d01fe2ad803f00fd) (ReplayFast.packedGroup 6 0x91c04d8269150e1d0233fcc4700e919ee279926286a30d441b94447888e121a2d2c67f0cf61692447c9fb0ba62d32446c5570ab627947fe488b811610b2359c6b31681222643a85b5808216d20fbcbe303ed221e36881ef0915220e09680289103121c32b453b815614ea43dc5cb10f51a06340921a90ff13fc05a4161803a058243ec011079921ee1a182a083c307840f980ea87c30f841eb4879946a2aca43bc64f04c1071e10881c690bf09c425a469d8d3a217a43ac0e901ce07aa2bdc385056e446402e826687170e2c2bd47f5815a1fd2142c03d050921ce02283d690e344141eb486f8dda113a133c27104cd21b618381f086a30b8c1a8486b99aa194c23b458b8792162a434c04302c9219e0218dce90bf1a8c0f8485594e23e4a429cebd1d920ff4760484f8aca3692426c2a50a720b82296c529185d05860118160833315bc0cc42b185520dbc1c285c3056214b241ec3c3086d0d061a080911ae120ce34d86a103e11dbe5c585292315180613f876e829b1804259814d0549209e923811e904b162c1224427884e0f5a40dc6570b2d205e88a8ce48bdf47e489685ee8bd3161c6b4452d8a5a17a240ac6ed0d511e6e2b2879a9027010c963480d8f3a12548f647f584ce06040ab81ea8fe3079c0ef81c884bf097c01447ed837606cc0f547c981d21f223e7c7130e62046a3e6d1e5086d1f26020833d0b6a193a296c52d03ed1e8621684368c9319843248ee08f3726542f5478f808a02c23c2c0451b9d1dde13484b503064aa23b7c54d1bcd1dae1868cfe8eb7014c2b88c4c8e8309c4134473989fe02c2394c2dd00511c7e12286a6896f28ec9654189831212da37fc01f08ad1bce08481608dd71b2c25c46e98ab2464a36bc479090d1b4e3f284968bcb16cc2f246cf8a7e12e203fc07d00fd061e0c380288d93210c40f85808bdf09042f746c18706054c0f546ada31e18b2333c2970316495488c40138ac6004a332c27904f63aca327c06100ba07aa313c54b2215184e1a281ea8c23155c90f4603907a46e46c8457b86fe0c1c182857b012207aa19ec0e90679017e2aa82388023004402f4579802215e22edc01113ad167e0088b528b2f00445b5457b8022213a054c01101510236008808c8a07004431345018022180a27fc01112d513be0089000896b004481944a58022184a227c0110c9d0fc6008857a87c3004455543a580224a9a19ec0110969042e008810a84e300448f1426f802219920fbc011094907d6008912a83e3004436b41eb802207da0f1ce9d1d16102470d41c580224004308419d801a001405141998a960cf431c40b79506165a04ec35b02e901fe8a7803725d5011e3a7881f180d00460cc8c1f008e02745ee81f109fe140c0f1801117ae05cc01d86ad00fe187430d877680ff027480b8bdc802302745ee8559008e004405b8d55180a186c03f863910961d5c0ce809d17ba004405b8b7f25fe2f448a78c18833b02745ee8bf3007e1e1203fc011016e3554602861b013a2f7436486c109fe140c28086ad05de04c427786850d5201fc97f8bf2808f02745ee8c1f008e4c845f94047813a2f742ac8011016e117c22c8bd7180a00ec30d80f5033a10fc2378bf918560f4402389750cc209c4406419d802202dc27f85010fba1f4c39a884122761e3c5c2419983d6066400880b703e213fc28181e30a0218cc0e281728333066404e8011016e0e940fa81eb033a140c13783f1145d09be04e83e119de09bc1f8c16919650f8600880b708b237ac6778cb301ea11bc0188169089d0e960cc809d002202dc1f0849307e20e9422c8deb19de32cc07a846f0062113e08e8b970e5a1c3c3b543a583320f8424983f1013a0e921f8c09d002202dc6aa845f1bd633bc237876e87c3067404e8011016e13fc28183e1145605a465981f588be07d21f0c09d002202dc24a83e108be11646f58cef196603d4018811d0e560f3c1ea86fd1bb236fa1f0c09d03e90e96677826f9b3a32cc233855b23ea4b941f841f599de4c846ce419d83e2078c4b94199802202dc27f850104de067413782e705de044c0cc81eb013a004405b84ff0a0618cc22f813f03ea1bfc65f8cc9198603f40198ee1233a155c3d187a90eea1f4c41a82d925ba1d6c249848f138507d601881f5008e25d4330827d101907d628184ff03d607d413c862083eb13fc28186d303ea0c6414383a484df09bc0cc81eb013a07c427f850303c605cc3198467089e00c42ac83e104d608ec3a988350c72198493743e1813a066413784ff03d6140c0f881e302e618cc233844f07c21882227cc7119b200bc0b480f50dd21cac39987d3109210fc6ed846f199e0f44023426f802202dc28184ff03d607c40f18d5502e618cc22c809d04de113c6388cc90a0b05a43a1444f83d609bc00880b71aaa140c27f81f103c605cc3198459089e05a4282444f889e14162758c8c889f1564079827925bd09be00880b70a0613fc0f881e31aaa05cc319845925ca10e404e8cbf09d61baa119c52b0b5906660f5809d002202dc0f884ff0a06078c28085150c2a113c30e861b0e3e05cc394863302d209bc0cc845708b203b48fa86f283331c7c3948169006235346828c2d05c60c0c119804704fa0662119c6c103c60a1c1c7832c83d7027436486c103d61b3c18883210a0a176c33385150c2a)) (q (ReplayFast.packedGroup 6 0xc641ee89470ac636940f98283094d07ce4a3830d03ce0bd20f6d1ed0f3a125445889e083cf158c2f585c11b4a06ac5ae83dd02b615640f681e70d3e280c0f9494786320f744a3856505063694253494785ea0c64186843711f636942ae83d725f210dc5ae83dd02b610a41e18657128e26843194947868e07c24a2c00f056f0adc4ed491193322cb41678af891f747944ed44a7894e276a43ec563244a18a21e2c3d7078a10dc34c86750786118241ed1c107ae445c43e44d987ae10dc21483c311f50a0637784d9050107160e284668b2f165c23543c592220f5c1e2883d0cad250e1f484b3223112fe25f8a369283280c170488f85c20fdc13447d18fa2223a1e4c3c90909220600c804916551b3e1e7848683e70b8498180190d9d07b62df83cf0ab2079c0f681f3069e176c981888080bb4414358805c8f9f05a43e7493f8dde091458b421b843605ca49ec9a313622afa3d0c3cf1a0117e61cd83cf0bf210da2acc3cf0f41106e2ac841b1fb2152c7ea438d871a1be249bca0702e6049409a891280db00c4036446188c224dc22b493b9d5609cc80949399eda05a473d492f8e6a046a447cb8d098e2f1a2e9c88f0ba624bc4fe45d3911e174c51641e39272078c46583fb1c2d24e613c8408926f281423547cf8f9e01ca484ce9501c23c4a438c87104d922de45b827f04f6391245bc8b712110996132826c926b3a3c9908e4492673b5c795931d1e1924c67558a211fe5227e44f87c2925f123c24a89f6925b09b4310492b836e19847808baf211124a613f827b1c81249e272846a836f06dc846412ba22a04ac672491b9236432a492c26d10f11dae3b585889247308471f49219e923db47ba8e2d0dca3cfa48fc655123742d40288e8e9233091c04d46b38d72289416286b2885710ac1eb413d862221c2095c12b027a19ea48bd0091d06421c81386e5214924561f49118922713cc91f4911921e0f5a2c1cfc72642422202ec58904c2160c02e842c88c7118c82045f98bf210b2303c60703e117e606785f8921f176c6b781f0832f1afc0cb43b785ce0eda366c6610c6d051635e814487ff1b3424442fda0d60ffc77a41b785fa3c120d7c1b7035e07aa303c2710c0d24264848e4687e30fc48de4629848a1aaa2acc41b0ab2153c869434b88121d74636914b0a9e049a034d18f0c5a0d2c1a4862900d123068658f2b07fe43a218bc8c1062d243600a9232878b0f5c1e2843690d72ad41ac8aa48d9b1b1436686d110d51ab63569302921718b417a4909a64a3a4239ec3ff081643b2281c0b3027606d439c43478b960d1c39e8502920f3c841fe8f0e9117091435441a5834a29ca042c0851115204604a88108de72bc4562915515ed184e3798612920b119c23f88fc9207138c357490189fe02ba113c227153923fe2668a908907022424148a7914e2a6a47ec46708d611f459248fb83e215e432b48f986c2090c97348f78b6e01ba47ac03300dd23a608482e089db463c79a84ec91071ea433086d28c7b02244f446378c7a145431b434d8282220a14bc0c911d1061e1a5834d052e061a00dc1fb003520965f1882491e3193400786ed041a07c2476c5c1186923ae24288c691cf26d441c48e5837206c40f5483386ca0bd22c3c03d2439043672489ee8213042408644518b0e20cc228485591b6056a429c18509be071a3b2c85310aa10142058f7a8b93351c29c87648b8b17142e4826f17dd1d163a2846a90130dfc007880891c7003c915883884cf113c1334809906646c2082c105101123865f78b6891bf139458d481190221f7a46ec18f1aad00de6368037046d236e00785968d131a244634037806e00ec75e47df9aae063c3ef48d9918e056419d48cd931e2a441668b04846714cc119477d83ce4462333cd71245512962528b688c57003c41946038a9a28041d544098812180c7e984031d9d180e1fd83ff1dad10267698fcf08123f92009c28f00250cf6073833c8b7b00f43014593899a164a2cec4c50b3915163158544876f14e41db44a7851e129a1fbc0cd0ccd0ea625584590a520fdc011852b08a909c6123827080af1df402b437d80660ea200dc37d003514061c28500810308a404044a58b7a12923acc2770eb1230646088cd14ed0d6e1ad8afc914f229c54f48d7918e194419d47c388ce11ac26f8456881f103c3e1850891ab2ce42ee46cf88ca0eca25dc4bb08b21b3a086c10d03d523466a792692299233e18984f285a7014c2b882d2919b13445d848cb8806078a03fc40500fd23264648e1b07fa388a464c40b07fe3a82460c50725620c5a45fd30305e922f613f88b784f23fca435c86b03e119163228b26916b27844f688b5116d1e263c48af8912b098c44a82608127024c1f948bb815602b401448af915e278245bc8b702e90d6e52f835b166d22e61aa8b5a916f27cc26589e2916b27cc1ab89de8f131e2459848b3825204ec01448b1968e26e2457c9f306b626e2455cd01118d22a60228772914f123c54b48a5848e098c138c09b04e11bae1cb8dae8d131a2408a444795ea12444f041e983d21baa0acc159088d162e32884770ca6162a451ce891cf638b49408e6880c7018c0aa83cc913f07d408584668eb709dc3ad489d86e60b8c340489b82d237da44cc05500a6401244bcefb080a23e244ac52717e9224e24084669123) (ReplayFast.packedGroup 6 0x31435784e308b214361e78501890e231a26dc60d0eb507ae09781eb08d513669878afe8907003c291842083d70c64141800f0a4604bc11682ed0256281c88a80d708420c84172847d03e61d142ff808f069207ac286880d11ea248426c816908163a1a23ec0c5106d1086577876316090c3e3a28d56826b0c3c09a8802861f0b1452583551585085e0cf8f1083e71ddc0b4876483df1a9c8fb8824835f10c455c416f8dfe0f32099ce13020e39da097c321086a0496062833a8247003c5798b190a460b1456440cb88fa16143128656818f1e2c062c125026203140f7816e818b049406280ab015a085c18f80c7062604c431f40c7824a031409980ab015a085c0de863f06462b82062c133024a498c50380c5018e35ac1ea812f0246054c26d853d16d2032c321416f842e05ca0a9c1c1119e06ba099c125026210c40928133042e05cc6b580ad0be614dc29783b303e505461ee8b5d10350496092838506fe108209ac7eb1169049609283d5024a085c09a815102de012443f80ea82a30c3c1918135024a10d40998ddf063e085c0b991c102a6085c0b98151222e04cc130892482a70aa41b78153042e48fc2808045090504d60998125246a039c932852f0269049618f812506462b8418d830f026a4aa47e488e6826b085c49b4125886210d418f8133042e20f443882ef02de04d4092831310fe244a438c30f10e20c8c88b8878907b085c1788173107a281c293918a9193014c257477791921dda351c6a30719230648d8fd2824f23044f58126911b01f4890486b8b66241a1fcc3f914b908261048b18909b22348ca47c390d6291a111d091214a088c7e245419d5a3fd486f805121e90ae662d85490aa2434a11ccb0505962bba0a7caf114a60d545714091812204241a2884c8267085c11c8133120202b4055863f193e053c15c91170a821f0a496d07b0e7a3bc211cc30f047124a673d8a211f81243e62d890f21a61544868490f8a92243a47ac8f52115243e2a590d4920f15442f19145227d23d68448e7b20060b4c810423986360ae418f8901255245c4473406d8472459403644af91ea00cc6184093895e024a477c8ef120e1cf639e8405217d240609c8d6a912f11f44874389912e0e2247dc557177d23be889873d1e5d0ae609c82b89197152c5d548bd917a198449848bd9d5e3fdc56b90f8819f2c9c0678b0280ff3cac7f990f500fe43a245bc37f222a073c43b462982b62d7431444738aa211ca44ec40d14e51b060ad83dd1b4a250215cc31b063e0ae21a8c351113a3c7a15cc21702e6054491a91c10d8233e445b82b911cd22de1d8821702e608c431f8089140d12e609084b88c13056c8cb8789214d15b6304856c916b2b7c578915115ed22c64c088b49103296c598835915cd1f463e8908883af24a40eb487d927609fc13a8e4e8feb39dc2038e728fa3434c82b902f0cfa43421bcce9306f23a2a3e4c40707fa3e3a3bbce931d16101470b4739816606ec39c475f801e276c1c281f08d5b0a1c5cc44a389461ab418c89928d5b128c0ad8321014e0bbc356475d863e0cea394cfeb0b8232d41fa47059c020d2c60d44a389460c742fa46ad8d5a11aa367c17f08d11ab635280a68947128c2fa4697913a13c2329cc791631128e25180a68c0322f449a45db95222a245468a9310b62a622c9c26d2611144e1c98395216113464b389ba87cb13441f244d99c2a3c0476f834b8a9a0d2a262ce8504e6402a05bc42b016e29bc54284c514fd12ee08a892c894f429433090a882e305c4020816f0262240213dc8b7081209ec46040738e2a002c039442d9196385a169c27305a50536118814c869700cc1a5442b8b261f421e4c653079110a610887f480af00f402b4427979a1f221e3c3810eed0f1629f84ba85a71834169414d829a23ba0aec15d084d0d2e2b8875e868f00cc300418785be061a16dc4890c650ade1e9848a85032bfc56e8b34848b0bd4026872884470144741417f839205fc0c2845683e733e441e40a7814e079e18d831f0be9034e57787051609029e05391b30736056c5ae81e7014e1bc443e80d311c210dc1eb83c3118d034e18c80a6819f131c52d40a78bea056c0f380a707360f74289917b16ba15740678437127e264a067c3d3073610bc21680cf01a60d3419d40a783ce0bc40f9842f0446056c14091a307362d740f386ef10fa0c34145824713261bbc58b84e30cee02cc0538ad515de2c1c4f18abd0abd029e204834b0f621d7499087551256049c390866121863c4c05390ce8447056c27381f383ce10dc11181f30aca369447d42238092287c3b88d29025a17042fc41f3848a07cc111843703ce0e6c1eb842b07860f1c1458cff1a0647940548091069a18ca122c43715b6231a0f9c1e7027e0cea0f3c1e7236607cc2fa41e783e623845ae83dd02b60e6c0f38565236e09142fa837f0de20c2c26c41e783ce36942b192f905ea07cc47083dd02b610dc15b86f106160f5c26c8429068d079e17a81f311c20f740ad843705b60dfc378830b03ce47941eb876b078a09b434b42db865a32ec56d892c856f0bd41968cbb05b64a1c92841f3863207cc2b282830356369415b41f382b607cc377830d16ba0f741cd82f5094e158c2f58da5127e1ab41d988810702280c2ed81e50d9e195a253c31903e6056c0ec899283e7))) (q (q (ReplayFast.packedGroup 6 0x35c145876b04d21d2402784310e52054c20d8127081228fc48f86550859054e062866911d505360ad800f16ba0f7409682ef06260504279831905e20b9c13580c501ae004c91591151c0e1d242a181ed083607142c1892b1a6a06dc000823d08c503ae10f80ea819704bc17780a9222a281c06581378422072c094813b02a5032e09780a9018a10d419d8431140e0bc414582ef01961abc660845f08b6122435640cb85e21cdc0a0812d018a0bbc14584350e9210c4503831306321be409b80cb08b648241eb86ad069a1dac14d83fe8197035c4328707001e024448a876b019613340a64137886a03141e7845d0a0102a618c812f086a02a406780e901ce0c342da842716ba35b425a40a9886a057409780e701d207d417882e7061a065c1898041018a0a2c2da84270c9e00a445d80a90dbe1cdc0e383d70ed648ac09b8942838f11741e783c90ca2250c13441c592521954491419785de04be190812e82bb0a1c18c80ce825f0134092c319086a0a1c0674105892a302a067c00f0a46032c23e82f9092a0ad2065caf906722cb205bc3dd05c10246062807f94be26e4033c49514b5019622c83b2809b019c145809100fe003c03282f506420c3421a804d07ba2d7405b8269002a007400f929f24060b8432d9115069d02de1458b5d08621ca41ee82f5062603140648255245602dc44782e1048a0d1407488750c26057442a846b245a242c09240b780460b746b8409180ce019417a830d009a158c3b885bf1b4a2d741ee828b132a09a400a801f05c21b0432d911480ff056c0264065861a013403f8067051602dc00e8091222a2d7425a815b22ae0d4c21a85d106420d9c2188d99244248242189115038e0e8c10e81f9084204bc0638065038a1b9c0ba87cb081d024603f804d00ce056c048828a80ff01340ad86a100fe44544ca877122ae10d4062832106ce003c9158543054a4884011846b0b3e049203fc04d00fe056a05bc6d508a209a2048c6a1061a0dc4954889080ff0d9c0078301245501965658b0d164e033c42d8ae6809b0c64033828b009a0c34190807f0ed610d403282f5079e10c48f580e901ce0314007922b012221d423f8ac680cb019421a80e901ce08bc1e7843123d614ec062800f0676241423380cb08d501fe190830d009a03a40738067016e0bd40848435032e0f5c23e82f501d20a2c11780c5008a1d2408283b3118e235c03f82e1078e14c412c91f107922e2c45d81e508b204bc50181c50b0a182424a835a832f03a40738109001e019c145822f04aa338c4398028820b149c29583c705c102de190830d009a03a4033828b045e031406b8435018e1d24082847d016e0f5c02283b3118e236403f8c6f0c9e12d445d83c9025e11640e285410c1a3e6c0b48eaa824b11a419d410580ce0a2c21a8321045e095412b8122816f149c2b48fef096901fe06286b3130e1cdc1f7404d886a019c03f82f506420c34145911519ca281c13580c5086202dc12a8257024a0f3c1e6804d0ad20cec47e8105076e22842544125818a08bc1eb833b11ae23641d8888f005102de88a8ce5140e08bc06280d70ed60f5c19d88c70e6e0ec48f8848b090e0fbc13486bd08b2013c44580b7044622f41ad407f80ce0a2c186832100fe276412a8257043e03249318a070862065c1e783cd024a23f4233846b001e032e065869c832f08bc091c3d7018a0cec46b88d90e6e0ec423b829b005101fe21a806705161dac1718321061a048c1b28367018e1be488a80d70862065c43d85ff0b8e1d0413881f1003a0a8c29c8657248213c403f4197818e445406b86810d2e0d4403fc0b700fe18342a041238ed6445406281230422071c1b884b50d4614c4299885f0d06214c19d4123940e0dcc09183d6829b2304499840b0a81048e062833b130e122c243845923ed019e141812b029a0c3418c82ed05ca1594007852325421744021822d01ce03a42f5815b0bde0f745ae85c1024624fc0cb8431079e07ac274806702ff05fc23241eb8746025c43f81e5078a076e0978483038a10543e087c50fd61cfc45a8ba915860b1457441c5899a033a0cbc3dd02b603a407380c5032e21fc05a81611126165a0a6c2e504820c64190830d05da04ac0218283045a039c0f581c5029a0f3c218843501d2039c46185ed018a120c0ed898700cf02ac29d847900cd076e0078097018a04bc05a887f040a021c0b083490b160fbc2e7867309e210ac30484190a12200c402880f0f8e1cec3cf86f317522f1457641c583b6249c23580ab001e03a407384e909be1fb437c84790389076e07480c5016a21fc0b0846708fe0f5a0a6c0891a3202d40c1814d0a46076a0f5c3190506048a0cbc0ab02df11ac3f68479113d04be1fc8a4e825704ac0ad816f02560f3c21a812f05da281c14191b103d605140cb8bc90916148c062898683d70f3c5038459090e34a4186832102a105be095815b025e11ac095812f0d321a7c26e879b07ba2d7409ac43108ce0f5c44b816e82570c640f5812f045a0bb4095911505060c84172800f0a4611f4286813506b610d424a8788826b003c29180c50d5e138c26e8e07097a120c102879d23da2d2421886e3026a1422286c567009608b450385370a1a003c291847d0256031421a83cf0b0b231c1f780b71ee605a4741450d818a116421a850c8a6f) (ReplayFast.packedGroup 6 0x33f20b2c8e70825023604891b106c6023495688e6811b2a34007808d151e238c2e18c2f123a234c931821f002a2a6c1aa8172811b091c04d91b110120874378869b060e02340b288a482e72a3c47f817482cb0d042bd415d8cda0d6451c415588460f5a0a9c3130dda16842d3888a82a30c4c29a8814829f3a4c139900e829b0e6c00c801f1a1618120a2cf9d0f923df42008f7a82833d841fe8f5c82731fe41d6412f83c203aa080c10110e904b697692690821031e04880c702b5043607589190515031e06385630aca157429483d70272043409691051a060c1c46d412d8aba15942b183d7027210d4062852f04da04b496a88f11be104b64da92ad0aba15942b183d7027209b429480c7021a1a6434f8435018a0cb41c1812d114d04361eb8139255a239c95680c5028a2f241eb8139065a0e0c2188435001e48243b58cbb1ada403419e810d04f6078c11c40c7a55a158c2b2855d0a4e455c1eb812f018e04e60758d030515031e3509207018d04be1888321258a239a096cd01112e44da092c6c30d961aaa06dc09101d6474a060c61b001a000c5e583ac80ff0e6418440678aca0a3c8e9804302b6019c18085c3011219dc1b3807f136a02c203fc25504ae061c23b4067808615946b68d0b0356245200ac0671372295403f8a5b0182298400a8329064a3fa452f8a4514b229442178a5d1382294a00ac06713720c7c03389b9018a005203fc067137201fc52b848f0646297a03fc06713720554062807f02e6086418f801480ff295403381391371019e0338a5f06422974522807f0596293a03fc0db14b601fc0338a5f025a298406d8a5b024a2942033c0db00cd04b60968a4501b6296c00788ad092a124452f8a570dda0834326844f03e229341c2809b0492292a096c0db14b612542488a5f14ae16ac1cf41278c3a03cc41340db824e10d418c80da824f297452782cf086a25ea03fc50701b60c94193807e824b1b7426586f5018a08741938a5d137229142ec82070a12201c3c18315071e29341a9814723921ad435b82ff04ea35ca091c5b3052904562c78634820b135c221859b0a1e1b1415940d58062440a048c01307aa128a00ac2c91489004e2518d290ee2056c2e080130ab2077c06a84a3002610dc3b885c1079e1ac44ed401380260c741e580a68027128c0ad86ef16ba0f74048801522ae143c0ef801313b503261838262802b128c0ad86ef0ee2170c2df8b5d0ac634a41cd893f014e377c1d9832106220bd400a857b1a2a09b441d409185de128c05392ff024220040ad408d8c9e17a200ec68f0c6e2ce4897401b8036007440b801d0626006c10880eb018a02b407380ab01220c2c0ab88750fda0e940c281810d5e032421a86f9011a0b948db918b0a5214ac8da8105022a1b3c3194105860e10c4303408d997609b404640c984b60cda048c01b003a084407580c5065a483c12191b30d7602440c188770666164a048c01b01d60314196801d2366090c05580e7015a0c4c1088091236e462c29580c90fda11e409340c9a41e1af48d980ab01ce02b41898211018a32946ae8c15030a05bc22a82da81230bd408482e10a66098c2c9401d803603ac00e408d818a22c200ec36b05da0314196801d05c6498c06484350d11007605680e701562394182815704da231200dc0eb011a0c2c41c801d0036003c0468091061610d4075810505ca46dc08680c5040a1abc25e800f0a4648ac88a82471c0e150c218823907121d9407f87770f3a47b45a4814f04fe46bc100892d100e0ae439e861d0f062714787410d818a4c22082c00f1976148a048c52302ca010c65d408d803a006c07580c523620cb200dc0eb011a0c2c0918243112a087421a801d071e1aec0929115140e0ccc63a801b018a29f4086812d1102041413f82751c1e0242082c1052029049644a91b7018a035c021876f016a21fc32d808b010e058492084f108d604ba046c0eb018a0cb421a86f9024600741898431011a238c38389d302a2049412e8838824b46dc0629309047221943bb84f104fe23bc29f408d81d603a40464123886a03ac0a0801d01d603141968cbb11cd0236007883910d2234a00ec43501d60314046836d065a0bb417184bb086a03ac062808d06da0cb4007801d05da0c1c34e80c7818a031c984836d0c020b2c11c915b099a2be200dc0c50036272200ec0eb018a02341b6832d06ce0bb421a814d02460a8414f87a10a6200741328124824702340a6823101d610d4062836d065a003c1768523253609741e78122811b03ac21a814d02a6087412188f906c2281c0464153871a0314196837306860546007886d13a50536075843505da238c0a0c30b04860874062810d029a22dc0a0414da55209840a0c26d130104ee022816480372a7c5468a8b154229145448a9d15261b84320866d02ee051c00d412f89ea0c5c48b887d0f8504b6262827f04ea3932093c0c50c42174c160898c824b031431040eb864202a2065c1c102423eb2054c125025e0bbc18980a9019604a409d867a8197032c09782f105ce0c3405480c501d61b7c486815b16ba003c145911504d2381c33340eb819604bc177831305e20c34054812d028213cc075815b001e0534093815108b60a2c503876b090d049e177815b028a0bc40968313028213cc075814d001e2d74186826b018a)) (q (ReplayFast.packedGroup 6 0x10d461f8a4112ee0b3c50542238446126449787e881930bb4064422383c60fbc518421d8432064c87788510eaa1ccc08d81691d3d082e22c81c321de4394105909a8433083c1e78e9f21ae086422c90ef21ca186c07a846f087e339c3ee4219802a43a410c8fe71d3e05a41d1910f008a133426381a3213602cc637918b040e0c7c21a92211465086610c8e9e801709e4036800b096d08662aa83cf21ae085e02a82170165083e0228ddf07663f9c1e785471d3e435c8778055042e083c10c80b30062064c13c87ce843343bc874868f0ba23e4405981bd0d5e2c72107d0d700aa085c1078a191f21083e86b8055042e05a410780b2842f035c0e2420f8326046c39887532355082e07a8d4510921ccc8988e9e83971d4c41a87550076186c61b81ca840f031495c417d8cde05f2060c557018108160e4850282ab1bbc0aa42018ba20ae20fdc3970a2507e6117842883eb0e0430941f181ce109a0f5c28f128506ae4e480c512fd05ce2a98bad095d055633a8ac081b7388413c8ed8811b07ec0fe81ff12dd014671c808d1f4a06ac7d1860d01b601447c1855302e607c413f83fd1e7a3e541d5834b0f4a3d1440f8283180e2ac47c681550e8a052c2c441ab9c7207ac0f88f3d04d609cc0d58f4483d738e40288f83011a3e942a981f51d96102c07081ea83eb38e40f88f3d0ac2462c71c81f105123cf20dbc289036d07c602884eb1f0504ae98584ab0a72023c22a8cb90215036e0288f83006638e2046c0db0256056c04685f503cb238c063c0c71b49036e06d8f3d04f238e2095ccb101d6024206dccb101b6014471c8cb11d9603840f282890256128a0f2c15b05da0b947bc884f002647e47ac8331131602a68d888e280a30f5402840a3a4ee02a40ad407184d646da028ce39008f3e8c13f80711d9601140288fa50a92183405180d7079e3e346038047103a208479e86fd105a219c6a88f591f32348c4ea8f9f08023b6c7ca40a39f4601c476580511f4a18344cd8fa300e23b2c0288fa50c1a152413f8cb1079e10d47c6856f180e19fc40e86fd25c603ac2488aba80a349dc051805103c9028e02280d71db6342c059800f02b6139c2fc405180a23cf48e9806702b602a418c8fa9133501c67d1827f005a03840fa81f11f2a01f4051871b0e1e0f3c03880551f1907d67d181f11f2a100c7cf81e501c200b413f80510c3e3cf423789d51f3107c67d181f10bce3e920f8c4ad03c907b6205817283d70934004837c83d301540e241e5879e3e320f1c70d099612fa0edd04b0d1e411a0b9c03302e5073e06280b28393025c0e482f10e8e073c32a818c839f0bc420e41c983920dfc1c281cf018a104a0e7c1c907060dfc1ea92d5065907261ea809b048e0bc4145417d82fa0cfa0e3c4e70c8904de01e811f23720eb209ac817222a281c09b41218236033e90692d68193083c8e081c881530134177804d0152032406792d50706031408681c6819f0bb402640c9809a033c1b88ba501920f741d88c6f0bce4884315837708ca120443a40cf96c2013618980a90192033c2b282f123a618a4361804c819f2d748d880c90152033c08688e7018a0cb41c18e4311123422067c121100102a606786c30dda02a425240cf819e04d42d580c907ba45ec05481e907a60f544438460826b078425240cf8aba3694067837f026a16ac4714135819e025c2ae80c916d214f431488e105120bbc1ea824e819f12942d580a88193033c064824701361a6434f828707e2198c46d40c9819e091c04d86990d3e09c427480eb0192082c43792c504ce098c2b192a9039e0ac447140c9848e026c46d80c5060e17a4064832d2552073a067c1350d4a13a426e84e32362078c2e880eb070a0e040f08431012e033c32381da819f16ac06741e38d4a46c44734135879e1a1427486a50d3e078c0f286990af2129406385eb1b4a10c41ee869f0d4a137434c84bd132a04d417882e704da47e42ed41e5818a0dfc1c1832d07a64b520f1c31901d60f4c04d832104d6035c1e7818d0caa078c17882e50e0a063404d83810aae07946538c0f02d223220f2c6610c9247b445141e397b2337c3248cea83bf085c7c040c98d8a1af413880c88397186c31c41c786da0cb20e2c279147d06de2bf8561190247ea0d5c5611bea47f2058c1a3023502962cc92e30926284a009c1ab0026029477a4013816241f4009860d20fe06ac16782c701ae06dc059815b0426139c3e68ac4836f0c04059848d02b5004e0098fbf016241f40db9065008e39e20dbc3cf00263efc05881b720f906ae0098fbf016241f40d581b7a63a416a0d5ce7900263efc058907d00a20f3c83240b181620f5482d40b19cf2004c2758fbe808f153c13e804716cd02960708e7880270294009907d05123564252401385da41341788f6b014a163405891d31dea067c0d5905b0a9a213c80f807b002a06dc06b8012836f073482d8ef51cf2128c1be8ce511da0bf20d5c58d236e02c60528d5901d6004a052ce7920fe0bc41768f6b209a02c477a8169033e041c08d872f0e3a038405241978956355a0c3c169050902c6058907d03030a248c640b19cf20bc47b5907f04fe152430680b120b600bc1e7906502d2301c8ec8a12816341fc73c827f00860bc47b5802f1ab205cc1fe906b011602c4075908282e718342a483470a32) (ReplayFast.packedGroup 6 0x1d343aa91230dfa1c541dd83bf05ce105c28c85731de21c1c1fa8ee300f2020437d829301ee030c13c80e3182501b6236846f1e4e11748f0852b24c900ae1e0851b21f9008e1e78f171c4205a402a855504f20352005c09907fa10140058f0f010e15540118ec71e623884018802b0ea620d41738ef10c3a0bbc8668f00805715548a54023846a0f3c7108f1702d2015406d80d48017021c11a809907fa008c0c6807300823dfc748800b018a03ac0eb81691391002e039802b010e02641fe802300823dfc869800b211215548a58751105a16c485e86910ea620d43aa87331d2205a408d80ef01e2433431b819b0c32185c32f8e911b1e36342aa823503ae182c03680dd2349002e76e800a80e702641fe802321a602641fe8023010e01cc7bf8e91017e064c8d587550e66072a05fc09907fa021c011818d046a02d4059808901d6075c47192ad044d01ce04c83fd0046002c0438555031a06fc080807308b6431430d82351d2200c40eb823b0ea620d486682ef211101ce0df80c8808f02248af403b80761ba496f80730ea9008e00580870aaa008c7008eb3008e0f3c87080550cca035202cc3cf14264382023c16302d2011c22f81bf02021132011c023010e00ec2e885550016044404c85b1079e21443aa87530ea21ccc38a8835105a02fc31b85dd0cb2016406b816702d223da0b3cc0f003502fe34881cf1d0a059c23880be82cf1a4474286870d1621443aa873301de1d343ba803b0cba18c40b386ea839f21443aa873302d216dc38a803b00de035c10041679d2e304460680bf0ae615dc42e8787238d0166043800b00460f3c42887550e6603bc3a988350e9a1bf401d85550bb2183c305863b0c6e146c30c861700b2073a05fc2e31ce9016607880bf02d2059c2498e97182230341df80592349080642887550e66073e0598edd03263a140e5c169023507162aa81cb10a1008e1e7800b022238d4043800b02223e24022809900620154011820108b23e5c30d846f039e1d3411f4023806215542d8802304f2071411d80b50ea61d440c981c30f2620b47ba90bd0d220b3c1af4201801644f40438555022208d4100819303863dd48d586910ea620d43c98b8506ba3e5c19791dd1a0222fa100c00b010e155408882171f1104460228110801702642008087001643dc75582ef0c4646ac3488753106a0b9c260907483d7011422e83b30a4e390c102400b813210047cd8eab02d202642008087080a3cac75582790aaa002c01d823b0eaa1ccc05fc1850235002e06b800a810f026420080871fe60bb4043809908023fcc7558623017e3e6c017816921ee154434881e305ca41d20f1c0f30c3a49f205fc40107fa432c75583cf21ba01546ef845d21ee43cc2a886910c3611bc05f81cf8dfa1f4c1dd83db0875021e04c83fd010e3f5403082f11efd056627484e10c59018604c83fd080a3c3c176806102b106160c980b282b34224433902f21a6042c1729056821703cc30e8dc880c30ff42028f0f1d2200bc07380e905da4224021822d031a1dcc007887502b2064c05590d304021a444b890c5021600a4030854502d206120acc0430ba202d40448158830b081c8d8847c82b30b943e8414381ea11ec6a240878132021c0a1845f08b2391c1e78e351d4a3acc74b80f508de0ee44208d4505da3a120a1cddf1c8d021e04c83fd080a040c02280870223117c0e481bf020203260c28142810f02641fe84050206032479c808705ca3d9a043c3cf1f1227547cb846f1bbe159c11680470aa2329c022809901fa130c1dc8f411082021c088865925ad021e3288086822302642d88551045627547cb861b072e0f3c7c48a810fb214942b5846f01fa0ee44208045022205640628435131a17645c24159994e1ce2088c2831c85021e24291370dae121c0ac86bd0d8a021c04481dd03d6217a064c1cf0ace03241e78fde81930ff42028103039e159c7fd852f0a56151c02283b501923fb422c81e30c3a3eec08884530c5a082c3d0864b0c9a18f20f1cf3b1ff6015401785b1072e078c32c865f04163eec11580f322b244c439587330dfa1d2c37d88490aee15cc1ef863b07761a1c19a420b99be174408884530c5a1e84325801b0f09078e0f1845308da16ec24d41e39f7618e4079847a839f0ff42028103008a01941e781cf1fda03247ef41cf879e0114032802f039e436c87081690aa2186c6628c37109235141769092839f011403280c900aa073c3898731226203cc172906e839f01c40b541039db217c44ea9225079e38847938ec71e2e032607a846f07721cac898409981923c8420690e90ba21cf404c845f1bbe0bbc8778fe71d3e426c34891ab0ea620d417384c120d102660648f21081a43a42e8873d1f22040c04c8e9e820703247908fe70aaa3e447f38e9f02d2457204cc9d5079e439404c90d68193073c05980c9217e040c7c885530326078a0e8c16903a1078e0c38e9e839f3a7c06490bf0206073c7c8406d8b6e01b20e7c0d702d205ca081d32105e23f9a080c1030202341a0c2c1bf039d03260648f91030a3f9c107845d21ca117c87490ef1d3e00c4177909b047e4b64925418581920bc47c840c9841e01141d185d1022608640c9820b21d208747f3822d221e0f3c74f816921de1a3c81a80c9044608bc51e848f03c6290c0c284b8845f)))) (q (q (q (ReplayFast.packedGroup 6 0xf3c71883d500e638d206ec0dd01c602d403d82f100a20bb417280ef1aae063c2a140ef8cfa3d2a071c22b01b6002c178805100f61a442a885d105da012c2b3867d079e0f5431d8841108620d43e9881f01c63d347aa8395150219842b785950a4a3d442ea8065039a1abc0d28f5281c70bc4028855101b601ec3488ddf0c7621043e98567009602d417682e5045a02546ab87df1022127c61380e30892112c12f91ee81c73e1c2568f9681bb036c05a82f100a201ec17281071eba1a442a883cf1ebe0f541ca80551ece02ec2b7841722a61c1c7a340db80160bc4028807b0d221544172851d0a36187475c81070bc620a4418882f0dfa1c543d588350c6e218c7ae86611ece0f447158f5f005a01541df84930187038403740b580160bc4028807b0d2215442e882e5016a1d94061851d0c3a178c75c8f611eba20c401c87ab02d9030e17885d1001602d43b2805100f61a442a8863b109221143d5882d0bc616c476088631ef502d600582f100a201ec34880b50c3a030c2d883a300a2154411a863b01822114416912f0bc61014762860d07aa040a061c2f100a201ec05a861d0d220f541e785511f223e14039c60d0ade232c3308072816b002c178805100f61a442a882e51d72041c7b085b10bc620bc4158835103e0f547b3860d1196146c6b2401d805a0af2005c2f100a201ec34882e501860074005856713aa037c06e80e31ec23d8c2d8861b0181002e0c080c300860bc4028807b0d22154417280ef00160504115861d01b6022443392f701be02d40758529032630bc197848d06ba2a844798b350f2217542c840db8c3a1a442a880f11ef63d2c816833101b60e9c4148841022a42f2078c3fd1e9e16cc06d88290c1a42f2077c01d01860bc4028807b0d22154417280f901de03dc20880f110623d743d591351c5503de7a38f4f01ee3d2a07cc04305ca037c3b98b090a52381c61740f78c3a1a442a88b570e0620ba078c6910aa216cc208882901b7448c3ba80da81df3d9c7c88f550662179206dc61d0e21007617680c305e2014403d855105ca036c2b380df01ba038c7b08f65003a0f543308f6681c71a4430e867d018216c47a740df90ce4bdc075918a81bb183406e867d07aa3d9a06ec3d51ea9036e2e886af00a21a440a28b0881b30b0416582cd167a2d7c12189a681ab010c91340c9a5fa1de2061c2f100a2032430e822b05ca0bb404c80c31bbe0f6403d86910aa2035425e867d0c763d2c63b884107261dd43e9812b1ea227c416b8c2725ba127c91b918922fa1fbc21185af0f063d343a58577136d03566ef80510ba21abc348867d16f23d4c2038f4a8193030c6ef82f100a201ec34885d105da0b947ae80c90d5e3d942038b7881930bc417280c31bbe3d741768e5d01323d1c2d98229072631f404582ad019204ac7b140c985ca0bc463e805100f61a442a8822d0c362e1406088410c1a1d2c7b3856b051215842e2826f046611da061c07b05e2014417682e50132030c06a867d18ee3d5414480c881ab0bc417280c31ece0a2463e80c98b8a45f41ea874481870b94176809905e2014403d86910c1a030c7a385b3217a20bc41a86cc8187022c02186910aa208b430e867d0c76030442088450b5e1bf43e9882d22fa46042f0849f184e3d4425584b10892112c7a98029080e013c7a58567079e0fb44e78f4c80f70bc4028855105da0b947ad8e2d00f63dd413f860d0cc21b2496b40c18aa2235431d40bf8f1e03ac8db40998b9a2374617407b83020bc4176807b1eda02647a48e2d1d7646dc33c80e105063dd41698f3e80f70bb41788ebb01323d2403d8e2d00a2154420580e106f9026617682f11d7638b405f8f6d0132102c178805105da0b947ad855101c203047b7807d06f90306070861d005a19ac7b9840b051a15441ec85cd012a05f46a38f7101820df205fc0bf05da0bc475d8e2d005a014407080c30a863dba061c551080a030a05fc2ed05e23aec716802d065e02647b680e1017e46da061c8d10c1a0f547ba40bf85e201442a882ed05060a2479f84db1ee9026617682f11d7638b4016805105ca3d6c30e8c83190a102c33588630f461eb43ba872305b2003407b819d01f2497c06c80df2475021e31d921310c1020671b8e771d6a16f47494073a4c21652036c02d022e1cb4387807100e9008e00283cf00161034039802300da4374912845f0ace0ea47ef90db229e186c20690dd0e9a1d4c3e98835219a424c0e082eb020e309c8b184c08047008c1e78e968047008c206800b02d20f3c86e90db13aa12ac22c8fdf0c5a336c079810680e70f3c870402381ea05a466d8bdb00160f640118107079e3f7c174909280db0f3c7c4402381fa08ac30d8551073200b42068169028610f48988aa703c645646fb872b0cbe19742eb868706f6448c3e9874b04a248dc0be87971b5217f440c40058746001476c85f100463c9c03692251d8e3cc4710814305da3c02036c0051db2377c01182f108c9008e0028ed91bbe11744ea8ec71e563cc434785511c4200bc0b482e51e623b1c0f18ef080330ea422c83b3002e00642e440058016008c76383cf1e2e01b47988555000a01cc02a8e20800b155422f845d1e563c9c347861b170a210442587d30eae10fc002914a80e70f3c78b806d072a089462e83d924ca388429480312296) (ReplayFast.packedGroup 6 0x19e401082e50026006c1769041001a002c0c08691005e154477483a1033e2f6c070812d01f2414c239901920a2065c82a404b80aa15dc1398c3a8043002c01782e50026006c2a8800d0ac20a2417683ab0f521f94010804b00c215f40b4849b0cb216b2030cd3b1a7a00bc2a883ab0f521f943d186fd208601541dd92e10bf6146c2ba866b01761a2c343881902d2061c24c880b02e607f4284404b80160b94009802f003615441d587a300421e9c41687a9106a1bf400682890d2202ec28d804b25c201848c68eea80c3102c06c404b87a60032010c00d07a60b94009800b005e006c2a883ab0f5a1cd400682ed02d2061c8988173197a16dc076802100960604773404b8016006c0b480e102e5008606b846d05ca004c005801b0aa20eac3d186fd0d22068c0cf80bb0a3618540108eed1dde3bac22b91dd077a135c20b843680430604006401b809a0b94006801b0cf2416200dc2e50026155c005804d05ca39dc006828905da061c8c680e2801b0b94009804d00160bb4038801b20f639dc2a5802f0236416443087a30f5a1ea489187350e2e20d43f2866102d2061c8988ddb1c0a16dc037849d01c60574006851d01ae219c14a901c8037021c03882e50026002c00d804b0ace01941e780611ce206a473680f51a8a11bc01040618036159c02583cf00e201941728013010e1544005802f00c2028c058905e81470b940098143001501860a1906e80370b9400980870d2201c4026800b05e2048473a8d5320ae00bc095865900360184778840b0145018682b8d5300261a442a8822d0086219c80d886b00c2022c0578193011e25c4837412b9c0a415a090c2e50026021c3488071009a002c17881211cd62fa4092812b00361964702412b808639ac01e8be900261a442a8822d10ce395c43583fd1cde022c0578193011e25c4738408f8376022c255930b0256023c29c816e824b1a4470981330145048617280130cc20b9400980870d22154413f860d0b02208c4108835105a18d428e90bc810f01c41728013009a002c176904b1a7a41247348d3b0aa204848208087005e15441d587a90fca20d4345866102d2061c6ed849d0a36185c92b86030ada200a090c02f0096159c0328d2f2089021e00582e505da39a40178013009a412c2a89049010e0eac28d87a5103e043a038c2e50026013400582ed0d5e01c482590491cd2076c82381212082101c092412180160b941768e69005e004c026904b0aa20f3c82180b18cc205a40a0407185ca004c02680710d261a4483b407185ca002c026801300e202c40978567079e048473b81330cc2037c31b8e57108a18342d9882d2179048617280130a96002c017866102d20484830814184fe476a097c12f156e048482a412f8fea39aa058c2ed009a1abc1728013001602c483b8e730d22049633081690db102c617280130a960bb402686af00160bc434981a316f229cc0e68d5d08d6327c2b38a1501be19840b486371cee395c422860d24d901c683a907b1cea00bc2a881a3030e05a482b80b1079e1cb4831870f00e2284a090c6930cc205a431b920d0161046e025856700ca152c0178d2f20e104560219189011610cc05740678eea019c929878d1d0904460b4802f03c5041e03e80551a59040e3939296820305a409040fd8eea4a5a07cc5b100fa46a493482a681ef0a0c882405b8a9624e402d40079cee3a1c732861d024e18ec892800681e3067c7938f2f02863cc2077c0ef0346067c79640ef9e06068485340c19d0639a4347861d0181038e825819f1de503767ab81270c3a00bc31d8e931d163a4442285b1105a4bba06dc61d244503663488551094102d684986612129028e05a851d120d01ce0cf803501e618741988ded023d019e2ab80f30c3a1da202dc6610241013602680a30945013602682ed02b6016c8e98067236203ac09284e90411016e02682ed05e2205a026c0a305da013402d884f00e6128a05dc8fb1b2101368e9831900ce0bb4059815b009a082202dc12f0121002e176805b00160c8403d80908017016c19091b705e2014400582e51ed2187402d8e370cb22f0c7c040a98a9602ea02dc2f100a2002c17280a91ed2187471b805b1f4203641e7827f1f1619840cc40d985e2002c0548e371f02016c7d080d905060d2c7a140d981520bc4005805b1c6e3e8413f8a9f0cc2014205dc693010d02a6054805b05e2028c25180d701d6031c04d818d18ee329c3728bd2814702a404880eb01460782054c0a9236e128a054c2ed00f7031c039c0a902b5016e02d807b05121584039407b80b60a2418e8679109e238c251405b85e2014400582e51ed2187402d86591c6e2f0c03d405b85e2002c71b800b05e20a242b091fb1e8616b42be8f8b00b615ac02882e51ed218741ea8f811dc200cc5e187a30f5a1bf438b83bf092609cc509407b87aa3e02039cb5d0b59002e178805100f61a4406d8073001602d62a8863b2426218a005c2f105ca002c75c805100f602d433e8eb6816b0bc4172800b1d7201cc06d80b500a201ec34882ed1aae2044141849f00a215442e8863b108221143e9882d184e3b0c2558ec50d5e101c23a80d9155101ce06d80b500160bc4028807b0d220b940398ebd1d7219f475b83cf0e0e3afc706841707aa015405d8ec680e7036c178805100f61a442a880dd1c5e)) (q (ReplayFast.packedGroup 6 0x42342a9800b24220032003c3cf05da000c0058001005e0034079909502d20474396870f14260f5413f90ac80070bb4003800b001a00040018505005e03cc02d805721120a2403f8775238e44c4017872d0e1e038417b807500de092c0278fc92005004e13b8626800f002c000800d009a0bb41ea80070a4242aa003c3d5000d000e000800d009a002c1768003002614841ea90aa80270bb402680032116000400685050015000e000800b02d2004c144800303261544006800b000200bc07982ed00fe02041e98775238e0bdc1ea8561005e03cc115807900ce0182040c0f30cb2033c08e4067805e145c033407f8e56047203cc7431ded0186021806080cf035c8fd889900dd01860578c7300f2022c7e481fb11321bea02dc00102d2002a02bc001001a148400540138026001e2a8800d0016000401782ed000e1a3c010c16903c5001e1e78521214a001c0799093226237045404013801a002c000850505da002c00680010a424222003c9d52141000e00185b3000e1544006861d0016000401780f304560bb402b82890ac20f541e990810042047c1ca80130e55015e2a8800b000200bc00680f305da015c1e78127023e1a3c395873310924b5c3e9878d094e02d44ea8a812141015e003800d00160bb4178805b211100d621191808043196408040078aa2002c0c380008007002c00080030aa2002c000802f001a03cc1768127023e1a3c39587330eea1f4c4249297065e001c3c680210036409c81489d507a24094540902280433bfc78089d507a23bf45408ef8800f0bb477b801b2041000e2a8818680030034026800b05da000475a8e870c3a000c0038e6506624a5c3bd87750fb61eac42086111d2627547538a811bb63a641e88eb0800f0bb402680011d0e002c17282f1006a020401080071d6100d60c9819f1026388a010c003001a01340008eb50c3a0bb4743800b0ace275406f8ea71c4636ac9068dda800f000c176804d00023a1c005800d01e60b9417881811c4600d40cf811f01021cac4ea83d10fa63a9c5408e9880070bb402680011d0e3ad4006800b05ca0bc475681a30d2602042b3800301be388c038854b07aa3ac2001c2ed009a3ad400582e5000e152c33c8eb08003003400582ed05ca0bc40008e890c3a154400180211d061a3c87e88410eea4a5c1978057003639642d980c10c1a018202bce151c6600d409340218006159c17680011d12003400584bd13aa3a04010828d01be385402b806187aa3a1202bc5510c3a376c3068841108a1dd43e9882d252e309c0be84052299008600082ed00062754740800d1d1218740058e5900423a145148ddb05ee21043e9807f150215c473e80f71c99008600082ed0006275474085671d121544006828907a239f454084c30fa6393442092d70cb247ea001c2ed00023a242a8800d0c3a2fb4115800b05ca0bc473d88a3072618443a186590f461eb43d487af0fa61cd441a80670512158424992dd1d02015c0018e590b66004e3a5856b0b59000e176800d1d1218740058e7b007a19ac741804d0302065c70a8777111a39fa000c00d009a002c17682f10026000c30e85510d22021c010800100e2385a000c6910aa218744ea86af1c66073433e863b00e2049c53988411c22387c00084010dfa386c1ea83cf0e0e38844d28e188043002c001800d0c3a1a4404380130042064c0d1881300c2275433e8e60810f00f405d40619026396c08580d51d15008600186910026003400585bd0042063403080871cb602661988102810f010c116818101be022443388130a521dcc0dd829707c101863488551001a013400582ed05ca19f472d818101320de406e402180061a442a8800d0c3a004c2b389d501be19f431d8e6117ca2114416912f1cbe022c05f40038026002c00680f3009a0bb417880610042021c2b389d501be3abc73381a30d2a0d743c8879522461ccc0918003023d021e0218e95007a154c043819303463abc4098e670b66028c0ca91490f461e9c3429123105a33c475184ab022a1d82051c3fd1d46022c25583f3086202ba043ce950aa60196079858680c338940cf806513aa018474a40659c4a1abc75781cd0d2a2272030c553081604da010c00d065e0cc400d8e6680270b940d4800d0016004c010856700c201942a8867d0c76210442188450fa6207c4168071010e037c731860d0cc242f428c8594810f003400980211c3a2a041e78e1880e300d40cf812680cb004c01082e50352002c00680f31d663aa40388e25006a067c03240718a92159c005800d01e6037c733860d066216cc06482d880c3004c01082e50352002c00680f30d223aa403882d90ef61f6c03040718d22159c005800d01e60cc41ac8e6701be389401a8065823e1cac3e9806195020f3c74d402185ca06a4005800d01e6013448780210d223a5401e83ab0b0e1e8c1ac92b480430b940d4800b001a03cc0108e951d5200f41d587a30f4e1dd43e9882d05b2309c198849f1cce2d5c6ab8ea280430b940d4800d001619f431d916b10920cbc3d586111d1a396c5ed8e17003714b406f401385ca06a400582890cf2006c34880128037002c00680f31d2a154c2c3819f03023892009c5510c7621243d586111d1a2f6c8c68e16801b013400582ed05ca0034144801b004239a41ea80131cd646340924021801a) (ReplayFast.packedGroup 6 0xf3c2b184fd09f213ec27b80a9189236cc03e8661092e1f843f187af1086020c1f58d250a3a4aac34288ca815313f427d80a922ee02be1dd8055182102a62b187b50f661f943de80831b62369469840a389f613dc6e58da10cc245dc36987b4814328741dd409b89f613dc4418d908097012c028c4fd09ee026a025c0c702b6012c59d91e50166084c4ed404b816613e427b81c6800f30740038e0300a233b413e804b1b7a0f3c32a8d9a8097001c701805119da43ac8bb400780963754003917b1c11012e0288ced0146366c2ad80a11c060f4c60e804b1b79028660e805119da02a40508d368153001c0638e088147014467680071c12031c1ea8c1d1a6e380c050c0310fe64504041405189fa13dc028809b886210d45864051800e38242b28da51a6e17ac2e08dd501061efc3b688570556345c15482831c4d004627c84f7164d001e60e8007079e366c0088c6903da026a008c007014237541e78d9b00a233b411693150021028600380a1079e366a050c08b0f5e1e8c6c98c1c80870ff400d40079b7a30740288ced045a13f427d805507761ecc37e87bd0f46028463480430146154c019808b075a37542038df9000e489a051c4fd09f601541dd86fd103a366c1ea8a671c05028627e84fb00aa0eec37e87a3005a02746cd83d5095a380a04ec55319a1026e1e98e02812713f427d817a80a301446cd84eb1839022e1fe83e280a33074018855507aa380c13e916107aa380c27e86fd1a960f3c6de404b807e13f427d827900aa08ec3db83ba8023006c2038df91a6e010c2a9808b1cba001c05780d7245603a40258dbd084600d4049853100ca004423c83cc809700cc27e84fb00aa074c1dd8e030f721c2c02581b71a2d001e1d18193037e014400381d11bd1026634784c080e703140f34029842222cc2fb800d00e600a204bc8650035023e04b808f063a2bca04bc0c513ce025c1218495086a2d0204bc0c50cb210d435c408f96c6090c5a14007800e023a046c00711d1021e00381348103001c075407f800e05c203cc00703ed01d600387ec80e7001c0844071800e1712037c0070d39019e00381f880cb001c43a4061800e193a008c0070021016e00384fe80b3001c2774053a532110c71d404f85962cd2026c01511721362017c00704dd006e00d83190036034c241828705060432010c4cf0139006e4668a9100362c14165824315dd006e53e83190841003600082f4801702344be84d0800f001c000809b048e0e141bf828b02c9001e1ea8007070a0dfc000824f012e07844ed40078392078436586c30da20dfc3af400381e6045a000c00b001a03cc0008003000e018400d83591a364a5a00dc0590042001c0058001005e00340268065009e42dc0b48df70036014c788404f80ca0084027800100160034079804d07a205a40c0805b1e310196000805500b200840278007001600bc00680f3009a0f540b491311bee1cb400d870f01863c42030c04f0cf2019402680590042013c144800305e20182032c04d00b2008402785610512001c001800b000200bc00680f304560bb403281811e220384033843107a61c1c85b90c103f6041a033c06702a201b48fd814f12f101b610985f480cf261449e814f063a47ea032c099206101868c681de80b3000c003800b001a0004017855713fd0086005800d0002001c2a88020809f000c003804f0d221544006800b02220002027c04f000e000c0058001001a013402c856701be0184198852120750186006800700160004017889a80b3001c006800b00b2018494b877b0f561842030c00d000e1874001800b010e0d642de4059809a0034003800100ca002a00dc003001a01341978331003640c2027c04d00b2002c00680010006001c027890f00c2019629090d080a7002c001819f000e0004017800d01e608ac026807301b6047c81882f70e624c5407b90c1201e0e5c03e80530e010186030819f00c9018630e802f01e63cbc78880a90b0e0eac043819b0f461a3491c80fc80b30134027890f001a001c30e80030002002c3488059010e148478740598d2201c202bc0e10141013e005800d000e013c2a88001004300bc00186910041013e003800b00020034290804f13aa000c000800b001a03cc0268f2f01e2015a027c0070006002c000802f001a03cc02682ed01de013c34981270a963cbc02bc16900b5013e29090f4800f002c00080070006003402782890cf205a4079918d005e3c4c484819f022e1cbc396871d0e1e0164050404f80ae013c000800b02d2015c00390d30c1a000413f804d121e420c0c6800106320c7c14180eb13c240444b482c30eb10166004806e809f002c00680f3000205a4017811d0e5a1c3c39591230ace000c1e7804f01be018481e90e100b20cc42d9805505220afc03740618e5a207c395877500c240dc198810f0a360b62030c72d103e299a027c3cf00160034079800102d200bc08e872d0e1e000c027819f00b70384036404f9e62013c78d4057800e002c000802f001a03cc02690d502d20474396870f07aa43ec1e790e3009f09fc50940078006002c000802f001a03cc02683a3000e05a48fa86c7023a1454288890f0e561bf43ba82d9066240fc0c080ff0e0e4c5420b8d4921c5001e2a98001001600340798b9a8007002c000816905da013400190af000e))) (q (q (ReplayFast.packedGroup 6 0x14a003c0110026001c611802b079e312400c8bce800f004c008800718aa00ac1ea803e800f00ac22e8011002600cc6148007179d00ce6ef802a800f0044009802b07aa318413e8011002600ac1ea8c61000e012c6328551079e19846248599224e024a009c013006600ac1e780071b621fa43ab8b67233200046664033800e004c8cc803917ed004e009802b07aa32a41e78db31822006627d84f702d20464049401380560f5401a8019002600ac00384fd09ee36c43f086fd0fa647a4019845d0079006600980d700560f5402580071bfa15441e78db303d233846ef845d0031004e01583d5002600fe00380390872006201cc3cf005500d6003802b182246641e78bf6802700ac1ea80130dfa0f3c01a9245182100d601580130dfa0f3c17883d50096001c0498db71b6613ec27b9177199a19848d587550fce125a019c02b07aa13ec6018ddd25c60f3c6d3401380560bc41ea874d0026300c66b8ddc802720743a6802b07aa0114025800708ba0ecc1e785470066004c8d58dfd1b6e198413e8598802700ac022845d0766151c1e782f102260f540038063199a19840098599196e09ac0f54033982246645fb402b807200fc01a804b000e00ac019804700aa014402180691ba20fec02c406980823b6a028c035005600e40198047007e0154020804b1be6014476d8dc680b3001c2ab83ad0f521fec02584f909ee010c269869305de35d202ac035005600e4019800700b2012c0038ca3008632b2015c03f006a0044025800709f213dc6218d951b121a3c01587f700a900ae0088c43000e012c6ca80351b121a3c01f84f909ee00ac02ac18509a900ae003804b1b2a00e43ff87fd0eae212401582f100e100ae00386fd0096365401a8d8900d235f4347803909fa13e427b802b1aee108c2358b93172205545ca402b89fa13ec02a802a807300e45f84069880244a201cc0350071018e65482f119c100fe01a803f17e200e60258038807f00fc01a80631916012c6ca8007006a3624347855100d2212c3ab804b1b2a001c0008071a356331a034c63b0c3a3502031c06900c5010e2ab804280d300cc0038ee101361e8c3d486fd0ff6024c0348dad07a637ba034c40723a1018e02580071dc21eb43ab800119d209e42dc40398072006a023c0070aae00440258c6518b2010e203813923a100fe089803509fa13dc235803d886a10c45c940399812101c60b403589f213ec27b8035007a010c6458039018a2fc40b4803f144628cc2218a2a807f031427e84f90866286c26b8a16807300e4059803e808700f401f89b3018a01fa01ec007009600d46ca85511b0a47a43e98841007a32846af403d807e00d401e8c8b0082001c6c291e90fae1ef401c80471a3e020c9138d7c807b001c01a8d8523d21f7439a80f522622fc201cc007009600d46ca803f0386357c348803909ca139c58e403989f213dc59384e1166100d601f8007006a03140218039008206fc4d9922717fa370c019920a807303140218007007a00e45fe8059192d00f6019803d17a900e6003809b241636443d487e5007201640518c9d261602040384035807e00d4021806317fa075401ccbd5000e00f404d8c110c22482c3d18c030dfa12ac985918908462fdc01c8be1050e01c2031c00700663b8402c87a324161bf4049807d00c6325c6658c9c80c707549264043800e012c021803300b2014490592288087012c0218c16806b001c02581630116305c02180070aae058c034808b17ee00fc27e84f717fa07542118035231214c43a2806304362e4a045c4fb09ee29d4770407d9b420754648406989fa13ec27b84990fc21f9437e87a9014100fe0088007188600fc6118bcf00b313ec27b92171dc1014604587bb02d900fe00880511852004401f804b18ca001c5e78ee10f5a1d5c11f40518022014462a801100b20bcc61e4059800e47a43e988410022012c6a28c6480a3004422d82f300b201446274059802230f422d84f909ee12ac0cb8191242a1094619806918720164198850b16a9014600380110096319461e869109f213dc1fe8b7516f20e745bb403989fa13ec168401989fa13ec00c87b5007202bc6d9403989f613dc3309177092e47146d3401989f613dc3ec87e523d2125c3308ddc802300e40258007002236541e783d51b6e37f460b91770a96198437e881d0b3209ac13e91b719d1004601c800709fa13ec028807d013a0f546d98c1100aa0eec3da87b30fb21ef41f38dcb07aa47a46ee8019002210346f740a389f613dc8bf8ca8813b01f427e84fb1aee2fc402a83bb0f721d5c000841f198d01f61e783d31b1d014602883cf000e00e433084fd09f213ec27b84970fc21ebc3e983e723d235f46c28423002210346c484ab1615014600380390cc213f427d84f7233235dc24b87e10f5e1f4c1f391e91b42369c00c8011081a36b201cc07d00a200e402580071b221e8c37e8011081636dc0498c16802313ec27b809d085e00445be844316ed027627e84f909f62dbc5b8844316d901f602880070aae111401c804b09fa13e41e98d91013a1ea46fe8dcb0ff6102c8e8842300fa37ba04ec0070072026a03ec4ab16e1014600380392416012c6f0809d0f461bf40288da707a6026c6ee40518126300a025c04b00a2128a025c5630096001c1e783d500fa45e4051407d87aa) (ReplayFast.packedGroup 6 0x1140208ac4808b0e1c028404180820c645444027804e0dd4026402789c61bbc01286a70ce2110461f802708c20f541e783af00b2015c010825700a100fe15d8050805f00bc01b403d80e6011201dc3530075007e00f8036802f00f4028803d006e00fc35f81b1038600bc0dc89cb002e014c235804c807f00f401b81c323fe011a01ec36b006d00d601f8034805700ac01e402d805600b202dc02b050100ee01f803a80b300fc0f7400b8056002a02bc03f0e3d015601f834c80a700ac3c740518056276a027c02b0f6101360158992808711dc01fc02b073500de01580b2806b14fc0c44019803200841868319004202044c98745061e25144ed91e500690066020801b004a00045d980370eaa1c5439987650eee07cc00c402580560242008c60d000d00160028f2e800f001c1868020800f2b640218b2d0042003c008805115f60c8418f8b3313de001c10a804f13b600941a982ef0abe091c58c82bb029a11ac1d883e8804b013c0218b2d000e0854010831f13de0c84599805115f6004456c8025009a157c123803e804b4754017802480a300440218c3f165900460218b2d000e139458c40078096001c015899a800f005456c807313de051c1bd8043165a008457d83211666124c58c8b2303fe009c008842f166a2ca45878bc502f202f4003404fa582010e021850700e61e2a021c0210656141c021878a809b0e1c5a48ae9003e0d5c59a404184d60082017c021061a06fc0da804d0a1e1afc35d86bd0042013c14381ad00c200ac17881bd062604c4020813f11663b6c0178ce3162633fc1348533034d013602781b5035a01840de8313116600840278287036a06b4030802b05e204c402d802f15d6022421b91e507861b54026404f80420c64020802b004206fc0da813f02520c84027850f0d7e15144ed404f82620cea022c02b008900b6016899c809b021421b404b8632008200bc28f002e338c30240478056008402383210f61011e015891100420c7c24a8044807b00f44c44045a43227ba021c321004100fe00789db05760c4c28f87f109ca264a01ecad3059e2b6201cc6db0bb20f92019c169006500d60a58cf2804f00d488381dd23e210d41cd84e30dde009c48182f30e3e47dc15b8736806b441c0ee91f1086a0e6c27186ef004e00d40ec401189ae0042017c05b15d60582015c0810041009e21a80908043008418e802b004e2a6c01789dd0042125418d89c8804f009c01789dd005600841668999092a0c6c4b4402f818a009c01082431c9200ac4c080c5004e392401582c115961254567402b804e00ac1608021070e00bc0478652805f009c01582cd004246cc1a986f7044210d461f910722e6135c00d899f002a265c2178859132100ae54a8435005627240178aa1004e2a7c370802123660d4c37b897f040645cc00a8c3f09ae006c113802d09922a62017c3750041009e54e8021004e0d84010831b00420c748d9878a804f00840138015063a2ccc18d89ef241e1bdc94e4027804e27bc015c31b0041009e013899b00420c74035899b1c4e0084007802f22320aec2a182f923660e2c02e8b0f017a00aa017c163004202e43c5802b95d205dc8d98353133607f400d809f01ca1c9439d931f2591009e96080c513de1c64010c5f5086a17d401580d7018a008419680270ece1e2a010c5f5018a20e447388e3055e079401c802f11a6498c503821f002a00ac01f801b099a0f3c03b80210dda0834354835302ea111a010c5f5018a00bc503803f079e01dc469821f0056239c41c88e3055e498c00a8df1007a0084223402f805e17d4473883911c60abc0f2800f19c6010c61785430a6214a429c85cb1c86011421a920922e206bc00d85e900ce21bc5928373009a03ea022c06501d201141e788a903e204ec87f8c6f00ee05fa021c5f5018a003c47380011072338c47182af007203a401f804503e204ec0c183a500c20c1423c81f5106500fe2fa88e7027a00be2fa88e30072003c01f802f0b96010c2d28c2e808717d401f8663001e00bc473883911c60abc0f2803924c60f5402180470b4a17d4473883911c60abc93181e5009a150c1c4801a808f003c01780390a69010e007902b068602541b9806f012d00fe2fa80c5065a10d41e988aa807b013c57f403b809a062c3178477053a497201ac3af0e3d00ce2a5827d0075001e003879880530aa41b784b2800f001c384401f80660dc40068029063e00d400f84e7007a13a40ac80a7198210dc0af8632807b0dc401a801f014e40d2019c0330052007c1cd803d007e177c00f839b005200cc01e80cb007f054c2d385a10cc6070403c403d806600a42738371107e1d72019c033003e128a01ac321005100ce09f8a1e805301b400fc01f06e200a41b480330422039c357800d07ba01ec186808c805300cc1b883130422007c60a88bb042606b4030808111cd007e01980ab015a070c18980e700ea055c27481bf0366139c014800d006a007c90180c709da02da01ac033038606fc27480ab015a0c4c073807502ae11e40d980c509ce00a4006801f240620543194033806a00cc0e08086806700cc931403987220dba01ac371102d00ce1b88884805b027c00a402b95362cb41658af8804f03144f7800f13c211f41658027035500662db816a8023041435e8010802700b402b40118d76)) (q (ReplayFast.packedGroup 4 0x340058025000a3a4c78880e1006209ac11b87550e420c8411a87d521a228fc0048013032600b433090d4801b002c01280051d263c44070803104d608dc3aa8721003a0024510400b8632001c00d85d9008e009c02d4005846a0f541458005004a01241778113048e0f54186831f06420c640288007007a013c015804704ae095496180270f02016c423804d08ba04fc22f80550e6e00d4005801500360fdc01d80390b3a2b92002c26b07aa0014012800d1d62317c3a988350051003600283d5002238d4135805f0ea620d418c83d5001e39d47598099038a3aac752845900990016007800d002e09ac01882370eaa1ccc1ea8025001e0014011907b24a63e82011c54f004a00141358031046e1d3c40f87550e2a1d3437e80a500460f3c7c54023806605a48ae8f32800b004400d83d5004a001401180e1029100a60078eb51d621e3473b400f80420c640108043005201440078ce300a500a602183d5046a0c84171828b0606091c16a804f00a2011c01e802b05f6095c013877f00b61e6402688df075e00540148253178a2b7a021c02100ae011417182e7061a0c642d185a90085015e010804505c608d4186828b0632009417382570ad2010e014930308ce0132014c2df008600a414c877d24b90116010831900a100fe007803e8083) (q (ReplayFast.packedGroup 2 0x1764001866100121834002400f85520142006c0d10081002e06680408007000c7fc400980063ff2002cffb0007008413586550016001418f8319004a09ac0078e9320b200c411b87550e66002401780171f02422c00f81690006064c4574009804a00140058e93046a3c440708009050e21346ff900e8013) (ReplayFast.packedGroup 1 0x4b0042011c007800107aa0a1c01f800b001a013402a801908d6139401b4001808e009c02d8321009e000401280070036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31025 : (runProg 6 (evenMask 217) (s31025,get4 s31025 0) p31025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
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
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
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
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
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
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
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
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h42 h44 h68 h86 h88 h90 h92 h100 h102 h104 h108 h120 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,Z7330,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z5000,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1932,(R Z6006 u68 68),Z1932,Z1932⟩,⟨(R u127 Z2847 127),(R Z6706 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4032,Z7688,(R u1 Z211 1)⟩,⟨(R Z994 u28 28),Z5185,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2231,Z6120,Z2231,Z2231⟩,⟨(R u127 Z3166 127),(R Z6833 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4348,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1367,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1367,Z1367⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6264,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3323,Z6989,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z646 79),Z4778,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5805 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z6545,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3574,Z7135,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3795,Z7434,(R u65 Z27 65)⟩,⟨(R u79 Z794 79),(R Z5036 u42 42),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2002 u40 40),Z6030,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2930 49),(R Z6728 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z268 u22 22),Z4100,Z7720,(R Z268 u22 22)⟩,⟨(R Z1071 u86 86),(R (R Z5207 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2300,Z6154,Z2300,Z2300⟩,⟨Z3218,(R Z6861 u68 68),Z3218,Z3218⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4596 u42 42) u102 102),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R (R Z5404 u22 22) u86 86),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u49 Z2521 49),Z6312,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3378,Z7013,Z3378,Z3378⟩⟩,⟨⟨Z689,Z4853,Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5838 u42 42),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2682,Z6571,Z2682,Z2682⟩,⟨Z3620,Z7170,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3842,Z7578,(R u65 Z66 65)⟩,⟨(R u90 Z905 90),(R Z5055 u120 120),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z2108 u42 42),Z6062,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3025 63),(R Z6754 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4188,Z7746,(R u15 Z318 15)⟩,⟨(R u24 Z1189 24),(R (R Z5314 u22 22) u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2351,Z6190,Z2351,Z2351⟩,⟨(R u127 Z3251 127),Z6893,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4660 u42 42),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1481,(R Z5490 u42 42),Z1481,Z1481⟩,⟨(R u113 Z2538 113),Z6411,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3460,Z7065,Z3460,Z3460⟩⟩,⟨⟨Z716,Z4916,Z716,Z716⟩,⟨Z1791,Z5859,Z1791,Z1791⟩,⟨(R u113 Z2732 113),Z6606,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3671,Z7238,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,Z7601,(R u65 Z128 65)⟩,⟨Z964,(R (R Z5087 u22 22) u86 86),Z964,Z964⟩,⟨(R (R Z2183 u108 108) u122 122),Z6091,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u44 Z3085 44),(R Z6789 u68 68),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4298 u22 22) u86 86),(R Z7795 u122 122),(R u24 Z365 24)⟩,⟨Z1287,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1287,Z1287⟩,⟨Z2384,Z6223,Z2384,Z2384⟩,⟨(R u63 Z3269 63),Z6937,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z562,Z4720,Z562,Z562⟩,⟨(R u90 Z1527 90),(R Z5734 u42 42),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2571 113),Z6496,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3506,Z7099,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4941 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1879,(R Z5967 u68 68),Z1879,Z1879⟩,⟨(R Z2777 u22 22),Z6667,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3725,(R Z7264 u122 122),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3761,Z7349,(R u1 Z8 1)⟩,⟨(R u15 Z766 15),Z5010,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1942,(R Z6015 u68 68),Z1942,Z1942⟩,⟨Z2860,(R Z6711 u122 122),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z226 65),Z4048,Z7694,(R u65 Z226 65)⟩,⟨(R u92 Z1011 92),(R (R Z5193 u22 22) u86 86),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨(R Z2238 u108 108),Z6130,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3184,(R (R Z6838 u68 68) u122 122),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z446 65),Z4364,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1393,Z1393⟩,⟨(R Z2478 u40 40),Z6280,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3327,Z6993,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4786 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1629 u28 28),(R Z5810 u102 102),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2636 113),Z6555,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3591,Z7142,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,Z7441,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5042,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2009 104),Z6035,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2955 113),(R Z6732 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z273 u22 22),Z4116,(R Z7729 u122 122),(R Z273 u22 22)⟩,⟨Z1129,(R Z5284 u102 102),Z1129,Z1129⟩,⟨Z2319,Z6159,Z2319,Z2319⟩,⟨(R Z3225 u122 122),(R (R Z6873 u68 68) u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4612 u102 102) u120 120),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u92 Z1439 92),(R (R (R Z5409 u22 22) u86 86) u120 120),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u113 Z2526 113),Z6318,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3403,Z7025,Z3403,Z3403⟩⟩,⟨⟨Z694,(R Z4883 u42 42),Z694,Z694⟩,⟨(R Z1735 u36 36),(R Z5845 u42 42),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2689 100),Z6580,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3637,Z7186,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3848,Z7585,(R u65 Z70 65)⟩,⟨Z922,Z5069,Z922,Z922⟩,⟨Z2115,Z6067,Z2115,Z2115⟩,⟨(R u127 Z3045 127),(R Z6762 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4192 u22 22) u86 86),(R Z7758 u122 122),(R u79 Z334 79)⟩,⟨(R u24 Z1199 24),(R (R (R Z5320 u22 22) u42 42) u86 86),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2358,Z6196,Z2358,Z2358⟩,⟨(R u127 Z3255 127),Z6899,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4676,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1494,Z5497,Z1494,Z1494⟩,⟨(R u49 Z2542 49),Z6418,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3465,Z7071,Z3465,Z3465⟩⟩,⟨⟨Z720,(R (R Z4921 u22 22) u86 86),Z720,Z720⟩,⟨(R u100 Z1799 100),Z5868,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2743 113),Z6616,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3682,Z7246,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z146,Z3886,Z7609,Z146⟩,⟨Z969,(R (R Z5158 u42 42) u102 102),Z969,Z969⟩,⟨(R Z2187 u122 122),(R Z6099 u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3124,(R Z6807 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4305 u22 22) u86 86),Z7812,(R u104 Z394 104)⟩,⟨(R u90 Z1319 90),(R (R (R Z5360 u22 22) u86 86) u120 120),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2393,Z6227,Z2393,Z2393⟩,⟨(R u63 Z3273 63),Z6961,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4735 u22 22) u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1536,Z5748,Z1536,Z1536⟩,⟨(R Z2593 u122 122),Z6520,(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3521,Z7105,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4946 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1896,(R Z5978 u68 68),Z1896,Z1896⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6671 u122 122),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3732,Z7270,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3765,(R Z7361 u122 122),(R u1 Z15 1)⟩,⟨(R u79 Z786 79),(R Z5025 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1947 u40 40),(R Z6019 u68 68),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u24 Z2877 24),(R Z6716 u68 68),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z237 65),Z4064,Z7701,(R u65 Z237 65)⟩,⟨(R Z1045 u22 22),(R (R (R Z5199 u22 22) u86 86) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 Z2249 44),Z6135,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3195,(R Z6845 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z452 65),(R Z4460 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z5395 u22 22) u86 86),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u49 Z2509 49),Z6286,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3353,Z6999,Z3353,Z3353⟩⟩,⟨⟨Z669,(R (R Z4791 u22 22) u86 86),Z669,Z669⟩,⟨Z1659,(R Z5818 u42 42),Z1659,Z1659⟩,⟨Z2654,Z6560,Z2654,Z2654⟩,⟨Z3598,Z7149,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,Z7451,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5046,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6042,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2966,(R Z6739 u68 68),Z2966,Z2966⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4156 u102 102),Z7733,(R (R Z296 u86 86) u102 102)⟩,⟨Z1168,(R (R Z5295 u42 42) u120 120),Z1168,Z1168⟩,⟨Z2339,(R Z6166 u122 122),Z2339,Z2339⟩,⟨(R Z3229 u122 122),(R Z6881 u68 68),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4624 u42 42),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1452,(R (R Z5414 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u113 Z2530 113),Z6339,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,(R Z7035 u122 122),Z3417,Z3417⟩⟩,⟨⟨Z705,Z4893,Z705,Z705⟩,⟨(R u100 Z1753 100),(R Z5849 u42 42),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2706 49),Z6590,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3644,Z7217,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,Z7589,(R u1 Z89 1)⟩,⟨Z940,(R (R (R Z5079 u22 22) u86 86) u102 102),Z940,Z940⟩,⟨Z2131,Z6072,Z2131,Z2131⟩,⟨(R u127 Z3056 127),(R Z6776 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4270 u22 22) u86 86),Z7766,(R u79 Z343 79)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R Z5326 u22 22) u86 86),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2368,Z6202,Z2368,Z2368⟩,⟨(R u127 Z3259 127),Z6908,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4688,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1499,(R Z5656 u42 42),Z1499,Z1499⟩,⟨(R u49 Z2546 49),Z6436,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3491,Z7076,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z726 15),Z4929,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1847 100),(R Z5956 u68 68),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2753,Z6623,Z2753,Z2753⟩,⟨Z3688,Z7251,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z3988 u22 22) u86 86),Z7621,(R Z164 u36 36)⟩,⟨Z974,(R Z5163 u102 102),Z974,Z974⟩,⟨(R u44 Z2192 44),Z6104,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3151 127),(R Z6812 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4310 u22 22) u86 86),(R Z7817 u122 122),(R u1 Z411 1)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R (R Z5365 u22 22) u86 86),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R Z2398 u102 102),Z6234,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3294 127),Z6968,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u92 Z603 92),Z4745,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u90 Z1545 90),(R Z5791 u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2598 49),Z6524,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3546,Z7122,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4950 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1918 u102 102),(R Z5991 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6692,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,⟨Z3738,(R Z7282 u122 122),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,Z7413,(R u65 Z21 65)⟩,⟨(R u79 Z790 79),Z5030,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1989,(R Z6024 u68 68),Z1989,Z1989⟩,⟨(R u49 Z2917 49),(R Z6722 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z249,(R Z4088 u102 102),Z7708,Z249⟩,⟨Z1064,(R (R Z5203 u22 22) u86 86),Z1064,Z1064⟩,⟨(R u44 (R (R Z2264 u36 36) u42 42) 44),Z6140,(R u44 (R (R Z2264 u36 36) u42 42) 44),(R u44 (R (R Z2264 u36 36) u42 42) 44)⟩,⟨Z3211,(R Z6854 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R Z481 u42 42),Z4500,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R (R (R Z5400 u22 22) u42 42) u86 86) u120 120),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u49 Z2514 49),(R Z6292 u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3372,Z7007,Z3372,Z3372⟩⟩,⟨⟨Z682,(R (R Z4795 u22 22) u86 86),Z682,Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5825 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2671 u36 36),(R Z6566 u122 122),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3614,(R Z7162 u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,Z7465,(R u1 Z42 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5051 u120 120),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2083,Z6051,Z2083,Z2083⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z6747 u68 68) u122 122),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z300,Z4172,(R Z7740 u122 122),Z300⟩,⟨(R Z1179 u88 88),Z5301,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2345,Z6172,Z2345,Z2345⟩,⟨(R u63 Z3247 63),Z6888,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u90 Z501 90),Z4644,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1464,(R Z5447 u42 42),Z1464,Z1464⟩,⟨(R u113 Z2534 113),(R Z6348 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,Z7050,Z3451,Z3451⟩⟩,⟨⟨Z711,(R (R Z4905 u22 22) u86 86),Z711,Z711⟩,⟨(R Z1786 u36 36),Z5855,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2718 49),Z6596,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3651,Z7223,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,Z7595,(R u1 Z101 1)⟩,⟨Z953,(R (R Z5083 u22 22) u86 86),Z953,Z953⟩,⟨Z2167,Z6087,Z2167,Z2167⟩,⟨Z3071,(R Z6782 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z354,(R (R (R Z4280 u22 22) u86 86) u102 102),Z7774,Z354⟩,⟨(R Z1260 u26 26),(R (R (R Z5349 u22 22) u86 86) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2377,Z6212,Z2377,Z2377⟩,⟨(R u63 Z3265 63),Z6914,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4704,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,Z5704,Z1510,Z1510⟩,⟨(R u49 Z2550 49),(R Z6446 u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3498,(R Z7081 u122 122),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z741 15),Z4935,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,(R Z5962 u68 68),Z1871,Z1871⟩,⟨Z2767,Z6660,Z2767,Z2767⟩,⟨Z3703,(R Z7256 u122 122),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z194,(R Z4016 u102 102),(R Z7629 u122 122),Z194⟩,⟨(R u24 Z982 24),(R Z5177 u42 42),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u44 Z2199 44),Z6112,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u127 Z3162 127),(R (R Z6817 u68 68) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4328,(R Z7851 u122 122),(R u1 Z423 1)⟩,⟨(R Z1362 u28 28),(R (R Z5369 u22 22) u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6254,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3316 u120 120),Z6983,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u15 Z622 15),Z4751,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5801 u42 42) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),Z6536,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3557,(R Z7127 u122 122),Z3557,Z3557⟩⟩,⟨⟨Z758,Z4961,Z758,Z758⟩,⟨Z1923,(R Z5996 u68 68),Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z6699 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3745,Z7290,Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,Z7343,(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R Z5005 u42 42),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1933,(R Z6007 u68 68),Z1933,Z1933⟩,⟨(R u127 Z2850 127),(R Z6707 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4036,Z7689,(R u1 Z213 1)⟩,⟨(R u92 Z998 92),Z5186,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2235,Z6125,Z2235,Z2235⟩,⟨Z3175,(R Z6835 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z437 65),Z4352,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1369 92),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6270,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,Z6990,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),(R Z4781 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5806 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z6546,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,(R Z7136 u122 122),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3797,Z7435,(R u65 Z28 65)⟩,⟨Z810,(R Z5038 u42 42),Z810,Z810⟩,⟨(R u104 Z2004 104),Z6031,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2932 49),(R Z6729 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z270 u22 22),Z4104,(R Z7722 u122 122),(R Z270 u22 22)⟩,⟨(R Z1072 u86 86),Z5243,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2315,Z6155,Z2315,Z2315⟩,⟨Z3219,(R (R Z6862 u68 68) u122 122),Z3219,Z3219⟩⟩,⟨⟨Z486,(R Z4600 u102 102),Z486,Z486⟩,⟨(R u92 (R u90 Z1436 90) 92),(R (R (R Z5405 u22 22) u86 86) u120 120),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u49 Z2522 49),Z6314,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3380,Z7014,Z3380,Z3380⟩⟩,⟨⟨Z690,Z4858,Z690,Z690⟩,⟨Z1712,(R Z5839 u42 42),Z1712,Z1712⟩,⟨(R u100 Z2683 100),Z6572,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3632,(R Z7171 u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3843,Z7579,(R u65 Z67 65)⟩,⟨(R u90 Z910 90),Z5056,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2110,Z6063,Z2110,Z2110⟩,⟨(R u63 Z3031 63),(R Z6755 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4189 u22 22) u86 86),(R Z7747 u122 122),(R u15 Z320 15)⟩,⟨(R u24 Z1190 24),(R (R Z5315 u22 22) u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2352,Z6192,Z2352,Z2352⟩,⟨(R u127 Z3252 127),Z6895,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z507,(R (R Z4664 u42 42) u120 120),Z507,Z507⟩,⟨Z1482,(R Z5492 u42 42),Z1482,Z1482⟩,⟨(R u113 Z2539 113),Z6412,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3462,Z7066,Z3462,Z3462⟩⟩,⟨⟨Z717,Z4917,Z717,Z717⟩,⟨(R u100 Z1796 100),(R Z5860 u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2733 113),Z6607,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3672,Z7240,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,Z7602,(R u65 Z129 65)⟩,⟨Z965,(R Z5131 u42 42),Z965,Z965⟩,⟨(R Z2184 u108 108),Z6092,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u92 Z3106 92),(R Z6790 u68 68),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u24 Z370 24),(R (R Z4300 u22 22) u86 86),(R Z7796 u122 122),(R u24 Z370 24)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R Z5355 u22 22) u86 86),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2386,Z6224,Z2386,Z2386⟩,⟨(R u63 Z3270 63),Z6943,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z565,(R Z4724 u120 120),Z565,Z565⟩,⟨Z1530,(R Z5736 u42 42),Z1530,Z1530⟩,⟨(R u113 Z2573 113),Z6497,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3508,Z7101,Z3508,Z3508⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1892,(R Z5968 u68 68),Z1892,Z1892⟩,⟨(R Z2778 u22 22),Z6668,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3726,Z7266,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3762,Z7350,(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z5011,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1943,(R Z6016 u68 68),Z1943,Z1943⟩,⟨(R u24 Z2863 24),(R Z6712 u122 122),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z227 65),Z4052,Z7695,(R u65 Z227 65)⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R Z5195 u22 22) u86 86),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R Z2240 u108 108),Z6131,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3188,(R Z6840 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z447 65),Z4368,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R (R Z5392 u22 22) u86 86),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u104 Z2494 104),Z6282,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3328,Z6995,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4787 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u92 Z1644 92),(R Z5812 u102 102),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2645,Z6556,Z2645,Z2645⟩,⟨Z3593,Z7143,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3811,Z7442,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),Z5043,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2010 104),Z6036,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2956 113),(R Z6735 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z275,Z4120,Z7730,Z275⟩,⟨(R u24 Z1130 24),Z5288,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2326,Z6160,Z2326,Z2326⟩,⟨(R Z3226 u122 122),(R Z6878 u68 68),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z492,(R Z4616 u102 102),Z492,Z492⟩,⟨(R u92 Z1440 92),(R (R Z5410 u22 22) u86 86),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u113 Z2527 113),Z6320,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,Z7031,Z3412,Z3412⟩⟩,⟨⟨Z695,Z4890,Z695,Z695⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5846 u42 42),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u100 Z2693 100),Z6586,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3639,(R Z7187 u122 122),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3849,Z7586,(R u65 Z71 65)⟩,⟨Z925,(R (R Z5073 u22 22) u86 86),Z925,Z925⟩,⟨Z2116,Z6068,Z2116,Z2116⟩,⟨(R u127 Z3049 127),(R (R Z6763 u68 68) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4254 u22 22) u86 86),Z7763,(R u79 Z335 79)⟩,⟨(R u24 Z1200 24),(R (R Z5323 u22 22) u86 86),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2362,Z6198,Z2362,Z2362⟩,⟨(R u127 Z3256 127),(R Z6900 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4680,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1495,Z5501,Z1495,Z1495⟩,⟨(R u49 Z2543 49),Z6426,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3467,Z7072,Z3467,Z3467⟩⟩,⟨⟨Z721,Z4924,Z721,Z721⟩,⟨(R u100 Z1800 100),(R Z5869 u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2744 113),Z6619,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3683,(R Z7247 u122 122),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z158,Z3976,(R Z7611 u122 122),Z158⟩,⟨Z970,(R Z5159 u102 102),Z970,Z970⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6100 u122 122),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u63 Z3127 63),(R Z6808 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z4306 u22 22) u86 86),Z7813,(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1320 90),(R (R Z5361 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2395 u102 102),(R Z6230 u122 122),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3274 63),Z6962,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u44 Z583 44),Z4736,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u90 Z1538 90),(R Z5751 u120 120),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2594,Z6521,Z2594,Z2594⟩,⟨Z3524,(R Z7106 u122 122),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4947 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1897,(R Z5980 u68 68),Z1897,Z1897⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z6672 u122 122),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,⟨Z3733,(R Z7271 u122 122),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3767,Z7392,(R u1 Z18 1)⟩,⟨(R u79 Z787 79),(R Z5027 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1948 u40 40),(R Z6020 u68 68),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2880 u40 40),(R Z6718 u68 68),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z4072,Z7702,(R u65 Z238 65)⟩,⟨(R Z1046 u22 22),(R (R Z5200 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2252 44),Z6136,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3196,(R Z6846 u68 68),Z3196,Z3196⟩⟩,⟨⟨Z459,Z4464,Z459,Z459⟩,⟨(R u92 Z1426 92),(R (R Z5396 u22 22) u86 86),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u49 Z2510 49),Z6288,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3355,(R Z7000 u122 122),Z3355,Z3355⟩⟩,⟨⟨Z671,(R (R (R Z4792 u22 22) u42 42) u86 86),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5819 u42 42),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2665,Z6562,Z2665,Z2665⟩,⟨Z3602,Z7150,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,Z7458,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5047,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2065 104),Z6043,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2986 u42 42),(R Z6744 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4160,Z7735,(R (R Z297 u86 86) u102 102)⟩,⟨Z1174,(R Z5296 u42 42),Z1174,Z1174⟩,⟨Z2342,(R Z6168 u122 122),Z2342,Z2342⟩,⟨(R u63 Z3232 63),(R (R Z6882 u68 68) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z498,Z4628,Z498,Z498⟩,⟨Z1454,(R (R (R Z5415 u22 22) u86 86) u120 120),Z1454,Z1454⟩,⟨(R u113 Z2531 113),Z6340,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,(R Z7036 u122 122),Z3418,Z3418⟩⟩,⟨⟨Z706,Z4899,Z706,Z706⟩,⟨(R Z1763 u102 102),(R (R Z5850 u42 42) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2707 49),Z6591,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3645,Z7218,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,Z7591,(R u1 Z91 1)⟩,⟨Z948,(R (R Z5080 u22 22) u86 86),Z948,Z948⟩,⟨Z2133,Z6078,Z2133,Z2133⟩,⟨(R u127 Z3061 127),(R Z6777 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4271 u22 22) u86 86),(R Z7767 u122 122),(R u79 Z344 79)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z5341 u22 22) u86 86),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R Z2369 u42 42),Z6204,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3260 127),Z6909,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4692,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1500,(R Z5692 u42 42),Z1500,Z1500⟩,⟨(R u49 Z2547 49),Z6438,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,Z7078,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z728 15),(R Z4930 u42 42),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5958 u68 68),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2755,Z6624,Z2755,Z2755⟩,⟨Z3697,Z7253,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3992,(R Z7622 u122 122),(R Z165 u36 36)⟩,⟨(R u24 Z976 24),(R Z5164 u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u44 Z2193 44),Z6106,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3152 127),(R Z6814 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4311 u22 22) u86 86),Z7837,(R u1 Z414 1)⟩,⟨(R u90 Z1331 90),(R (R (R Z5366 u22 22) u42 42) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2399 u102 102),Z6242,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3296 127),Z6969,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4747,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R Z1550 u86 86),(R (R Z5796 u42 42) u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2606 49),Z6525,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3547,Z7124,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4951 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1919 u102 102),(R Z5992 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2806,Z6695,Z2806,Z2806⟩,⟨Z3739,Z7287,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,Z7420,(R u65 Z23 65)⟩,⟨(R u79 Z791 79),Z5031,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1990,(R (R Z6026 u68 68) u122 122),Z1990,Z1990⟩,⟨(R u49 Z2920 49),(R Z6723 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z251,Z4092,Z7709,Z251⟩,⟨Z1065,(R (R Z5204 u22 22) u86 86),Z1065,Z1065⟩,⟨(R u44 (R (R Z2266 u36 36) u42 42) 44),Z6146,(R u44 (R (R Z2266 u36 36) u42 42) 44),(R u44 (R (R Z2266 u36 36) u42 42) 44)⟩,⟨Z3212,(R (R Z6855 u68 68) u122 122),Z3212,Z3212⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4508,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u92 (R u90 Z1432 90) 92),(R (R (R Z5401 u22 22) u42 42) u86 86),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u49 Z2515 49),Z6298,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3373,(R Z7008 u122 122),Z3373,Z3373⟩⟩,⟨⟨Z683,(R (R (R Z4796 u22 22) u86 86) u120 120),Z683,Z683⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5826,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2672 u36 36),(R Z6567 u122 122),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3616,Z7167,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,Z7486,(R u1 Z43 1)⟩,⟨(R Z887 u22 22),Z5052,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2104 u42 42),Z6052,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6748 u68 68),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z308 15),Z4176,Z7742,(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R Z5307 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2347,Z6174,Z2347,Z2347⟩,⟨(R u127 Z3248 127),Z6890,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4648,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1465,(R Z5479 u102 102),Z1465,Z1465⟩,⟨(R u113 Z2535 113),Z6405,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,Z7051,Z3452,Z3452⟩⟩,⟨⟨Z712,Z4910,Z712,Z712⟩,⟨(R Z1787 u36 36),Z5856,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6598 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3661,Z7224,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R Z7596 u122 122),(R u1 Z104 1)⟩,⟨Z960,(R (R Z5084 u22 22) u86 86),Z960,Z960⟩,⟨Z2169,Z6088,Z2169,Z2169⟩,⟨Z3073,(R Z6783 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R u24 Z356 24),(R (R (R Z4288 u22 22) u42 42) u86 86),Z7784,(R u24 Z356 24)⟩,⟨(R u90 Z1262 90),(R (R Z5350 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2378,Z6218,Z2378,Z2378⟩,⟨(R u63 Z3266 63),Z6915,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4708,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,(R Z5719 u102 102),Z1516,Z1516⟩,⟨(R u49 Z2551 49),(R Z6448 u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3500,Z7096,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4937 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1873,(R Z5963 u68 68),Z1873,Z1873⟩,⟨Z2774,Z6662,Z2774,Z2774⟩,⟨Z3704,Z7257,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4020,Z7630,(R u1 Z200 1)⟩,⟨(R u24 Z983 24),Z5178,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2215,Z6117,Z2215,Z2215⟩,⟨(R u127 Z3163 127),(R Z6829 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4336 u102 102),(R Z7852 u122 122),(R u1 Z424 1)⟩,⟨(R Z1363 u28 28),(R (R (R Z5370 u22 22) u86 86) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6256,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,Z6984,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4752 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5802 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),Z6538,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3560,Z7129,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z759 15),Z4962,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1929,(R Z5998 u68 68),Z1929,Z1929⟩,⟨(R u63 Z2823 63),(R Z6700 u122 122),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3746,(R Z7291 u122 122),Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,Z7344,(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z5006,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1934,(R Z6008 u68 68),Z1934,Z1934⟩,⟨(R u127 Z2852 127),(R Z6708 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4040 u120 120),Z7691,(R u65 Z221 65)⟩,⟨Z1000,Z5189,Z1000,Z1000⟩,⟨(R Z2236 u108 108),Z6127,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3177,(R Z6836 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z440 65),Z4356,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1375 92),(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6272,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,(R Z6991 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),Z4783,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5807 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),Z6547,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3578,Z7137,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,Z7438,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5039 u42 42) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2006 104),Z6032,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2952 113),(R (R Z6730 u68 68) u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z271 u22 22),Z4108,Z7727,(R Z271 u22 22)⟩,⟨(R Z1074 u86 86),(R Z5251 u42 42),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2317,Z6156,Z2317,Z2317⟩,⟨Z3223,(R Z6871 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u90 Z488 90),(R Z4604 u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u92 Z1437 92),(R (R Z5406 u22 22) u86 86),(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R u49 Z2524 49),Z6315,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,(R Z7015 u122 122),Z3393,Z3393⟩⟩,⟨⟨Z691,(R Z4874 u102 102),Z691,Z691⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5841 u42 42),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u100 Z2687 100),Z6578,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3633,(R Z7172 u122 122),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3845,Z7582,(R u65 Z68 65)⟩,⟨(R Z913 u86 86),(R (R Z5057 u22 22) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2112,Z6064,Z2112,Z2112⟩,⟨(R u63 Z3036 63),(R Z6760 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4190 u22 22) u86 86),Z7756,(R u79 Z328 79)⟩,⟨(R u24 Z1191 24),(R (R Z5316 u22 22) u86 86),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2356,Z6194,Z2356,Z2356⟩,⟨(R u127 Z3253 127),Z6897,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z512,(R Z4668 u42 42),Z512,Z512⟩,⟨Z1490,Z5494,Z1490,Z1490⟩,⟨(R u113 Z2540 113),Z6414,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3463,(R Z7067 u122 122),Z3463,Z3463⟩⟩,⟨⟨Z718,Z4919,Z718,Z718⟩,⟨(R u100 Z1797 100),Z5864,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2738 113),Z6608,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3679,Z7244,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R Z7604 u122 122),(R u65 Z130 65)⟩,⟨Z966,Z5137,Z966,Z966⟩,⟨(R (R Z2185 u108 108) u122 122),Z6095,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u92 Z3115 92),(R Z6791 u68 68),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R Z375 u40 40),(R (R (R Z4302 u22 22) u86 86) u120 120),Z7805,(R Z375 u40 40)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R (R Z5358 u22 22) u86 86),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2387,Z6225,Z2387,Z2387⟩,⟨(R u63 Z3271 63),Z6944,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u44 Z569 44),Z4732,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u90 Z1532 90),Z5739,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2574 113),Z6498,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3517,Z7103,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4944 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1893,(R Z5970 u68 68),Z1893,Z1893⟩,⟨(R Z2779 u22 22),(R Z6669 u122 122),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3729,Z7268,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,Z7351,(R u1 Z12 1)⟩,⟨(R u15 Z768 15),(R Z5023 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1944,(R Z6017 u68 68),Z1944,Z1944⟩,⟨(R u24 Z2872 24),(R Z6713 u68 68),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4058 u22 22) u86 86),(R Z7696 u122 122),(R u65 Z232 65)⟩,⟨Z1023,(R (R Z5196 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2241,Z6132,Z2241,Z2241⟩,⟨Z3190,(R Z6842 u68 68),Z3190,Z3190⟩⟩,⟨⟨(R u65 Z449 65),(R Z4444 u42 42),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R (R Z5393 u22 22) u86 86),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u104 Z2495 104),Z6283,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3351,Z6997,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4788 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u92 Z1645 92),(R Z5813 u102 102),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨Z2647,Z6557,Z2647,Z2647⟩,⟨Z3595,(R Z7144 u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,Z7445,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5044 u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2029,Z6038,Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R Z6737 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z284,(R (R Z4126 u22 22) u86 86),(R Z7731 u122 122),Z284⟩,⟨Z1155,(R Z5292 u42 42),Z1155,Z1155⟩,⟨Z2329,Z6163,Z2329,Z2329⟩,⟨Z3227,(R Z6879 u68 68),Z3227,Z3227⟩⟩,⟨⟨(R u90 Z495 90),(R Z4617 u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 Z1445 92),(R (R (R Z5412 u22 22) u86 86) u120 120),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2528 113),Z6326,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3413,Z7032,Z3413,Z3413⟩⟩,⟨⟨Z702,(R Z4891 u120 120),Z702,Z702⟩,⟨(R Z1737 u42 42),(R (R Z5847 u42 42) u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2695 u120 120),Z6587,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3641,Z7199,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3854,(R Z7587 u122 122),(R Z87 u68 68)⟩,⟨Z926,(R (R Z5075 u22 22) u86 86),Z926,Z926⟩,⟨Z2125,Z6070,Z2125,Z2125⟩,⟨(R u127 Z3050 127),(R Z6768 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4262 u22 22) u86 86),Z7764,(R u79 Z340 79)⟩,⟨(R u24 Z1201 24),(R (R (R Z5324 u22 22) u86 86) u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2363,Z6199,Z2363,Z2363⟩,⟨(R u127 Z3257 127),Z6906,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4684 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,Z5504,Z1496,Z1496⟩,⟨(R u49 Z2544 49),Z6428,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3488,Z7073,Z3488,Z3488⟩⟩,⟨⟨Z722,Z4925,Z722,Z722⟩,⟨Z1817,(R Z5954 u68 68),Z1817,Z1817⟩,⟨(R u113 Z2745 113),Z6620,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3684,Z7248,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z162,Z3980,Z7619,Z162⟩,⟨(R u24 Z971 24),(R Z5160 u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2189,Z6102,Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R Z6809 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z406,(R (R Z4307 u22 22) u86 86),Z7815,Z406⟩,⟨(R u92 (R u90 Z1325 90) 92),(R (R Z5362 u22 22) u86 86),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R Z2396 u102 102),(R Z6231 u122 122),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3291 127),Z6965,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z586 u28 28),Z4738,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u90 Z1539 90),(R (R Z5789 u42 42) u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2596 49),Z6522,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3525,Z7118,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4948 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,(R Z5985 u68 68),Z1911,Z1911⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6690,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,⟨Z3735,Z7280,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,Z7395,(R u65 Z19 65)⟩,⟨(R u79 Z788 79),(R Z5028 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1950 u40 40),(R Z6022 u68 68),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2912,(R Z6720 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),Z4076,(R Z7704 u122 122),(R u65 Z239 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z5201 u22 22) u42 42) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2261 44),Z6138,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3197,(R (R Z6847 u68 68) u122 122),Z3197,Z3197⟩⟩,⟨⟨Z460,(R Z4488 u42 42),Z460,Z460⟩,⟨(R u92 Z1427 92),(R (R (R Z5398 u22 22) u42 42) u86 86),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u49 Z2511 49),(R Z6290 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,Z7001,Z3357,Z3357⟩⟩,⟨⟨Z677,(R (R Z4793 u22 22) u86 86),Z677,Z677⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5822 u42 42),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2668 u36 36),Z6563,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3603,(R Z7151 u122 122),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,Z7459,(R u1 Z40 1)⟩,⟨Z864,Z5049,Z864,Z864⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6044,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z2987 u26 26),(R Z6745 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4164 u42 42),Z7737,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),(R Z5297 u42 42),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2343,Z6170,Z2343,Z2343⟩,⟨(R u63 Z3237 63),(R (R Z6883 u68 68) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u90 Z499 90),Z4636,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1456,(R (R (R Z5416 u22 22) u86 86) u120 120),Z1456,Z1456⟩,⟨(R u113 Z2532 113),(R Z6346 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3420,Z7037,Z3420,Z3420⟩⟩,⟨⟨Z708,(R Z4902 u120 120),Z708,Z708⟩,⟨Z1765,Z5853,Z1765,Z1765⟩,⟨(R u49 Z2712 49),Z6592,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3647,Z7219,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,Z7593,(R u1 Z92 1)⟩,⟨Z949,(R (R (R Z5081 u22 22) u42 42) u86 86),Z949,Z949⟩,⟨Z2134,Z6079,Z2134,Z2134⟩,⟨(R u127 Z3063 127),(R (R Z6778 u68 68) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4272 u22 22) u86 86),(R Z7768 u122 122),(R u79 Z346 79)⟩,⟨Z1235,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1235,Z1235⟩,⟨(R Z2371 u42 42),Z6210,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3261 127),Z6911,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4696,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1503,Z5698,Z1503,Z1503⟩,⟨(R u49 Z2548 49),Z6440,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,Z7079,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z732 15),Z4931,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5959 u68 68),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2756,(R Z6627 u122 122),Z2756,Z2756⟩,⟨Z3699,Z7254,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4000,Z7627,(R Z166 u36 36)⟩,⟨(R u24 Z977 24),Z5166,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u44 Z2197 44),Z6108,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3153 127),(R Z6815 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4312 u22 22) u86 86),Z7849,(R u1 Z415 1)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z5367 u22 22) u86 86),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R Z2400 u102 102),Z6244,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3297 127),(R Z6970 u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z618,Z4749,Z618,Z618⟩,⟨Z1553,(R (R Z5797 u42 42) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2608 49),Z6527,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3553,Z7125,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z755 79),(R Z4959 u42 42),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1920 u102 102),(R Z5994 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2811 63),Z6696,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3741,Z7288,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,Z7421,(R u65 Z24 65)⟩,⟨(R u79 Z792 79),Z5032,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1998 u40 40),(R (R Z6027 u68 68) u122 122),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2921 49),(R Z6725 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z256,(R Z4096 u42 42),Z7710,Z256⟩,⟨Z1069,(R (R (R Z5205 u22 22) u86 86) u120 120),Z1069,Z1069⟩,⟨(R u44 (R (R Z2268 u36 36) u42 42) 44),Z6147,(R u44 (R (R Z2268 u36 36) u42 42) 44),(R u44 (R (R Z2268 u36 36) u42 42) 44)⟩,⟨Z3213,(R Z6859 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4544 u120 120),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R (R Z5402 u22 22) u42 42) u86 86),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u49 Z2518 49),Z6310,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,Z7010,Z3375,Z3375⟩⟩,⟨⟨Z685,(R (R Z4797 u22 22) u86 86),Z685,Z685⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5830,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2673 u36 36),(R Z6568 u122 122),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3618,Z7168,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R Z7487 u122 122),(R u1 Z44 1)⟩,⟨(R Z888 u26 26),Z5053,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2105 u42 42),Z6059,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6751 u68 68),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4180 u120 120),Z7744,(R u15 Z309 15)⟩,⟨(R u24 Z1187 24),Z5308,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2348,Z6182,Z2348,Z2348⟩,⟨(R u127 Z3249 127),Z6891,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z503,(R Z4652 u42 42),Z503,Z503⟩,⟨Z1470,(R Z5480 u102 102),Z1470,Z1470⟩,⟨(R u113 Z2536 113),Z6407,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3456,(R Z7052 u122 122),Z3456,Z3456⟩⟩,⟨⟨Z714,(R Z4912 u102 102),Z714,Z714⟩,⟨(R Z1788 u36 36),(R Z5857 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2727 113),(R Z6599 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3665,Z7225,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,Z7597,(R u65 Z126 65)⟩,⟨Z961,(R (R (R Z5085 u22 22) u86 86) u120 120),Z961,Z961⟩,⟨Z2171,Z6089,Z2171,Z2171⟩,⟨(R u44 Z3074 44),(R Z6784 u68 68),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4290 u22 22) u86 86),Z7791,(R u24 Z359 24)⟩,⟨(R u90 Z1267 90),(R (R Z5351 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2380,Z6220,Z2380,Z2380⟩,⟨(R u63 Z3267 63),(R Z6916 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4712 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5723 u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2568 113),Z6494,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3501,Z7097,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4939 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1874,(R Z5964 u68 68),Z1874,Z1874⟩,⟨(R Z2775 u22 22),Z6663,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3706,Z7259,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4024 u42 42),(R Z7631 u122 122),(R u1 Z201 1)⟩,⟨Z986,Z5179,Z986,Z986⟩,⟨Z2229,Z6118,Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R Z6830 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4340,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1364 u28 28),(R (R Z5371 u22 22) u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6258,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,Z6986,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),Z4757,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5803 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),Z6539,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3561,Z7133,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z760 15),Z4964,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1930,(R Z5999 u68 68),Z1930,Z1930⟩,⟨(R u63 Z2824 63),Z6703,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3747,(R Z7292 u122 122),Z3747,Z3747⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,Z7345,(R u1 Z6 1)⟩,⟨(R u15 Z765 15),Z5008,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1941,(R Z6014 u68 68),Z1941,Z1941⟩,⟨(R Z2855 u120 120),(R Z6710 u122 122),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z4044,Z7693,(R u65 Z225 65)⟩,⟨(R u92 Z1005 92),Z5192,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R Z2237 u108 108),Z6128,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3182,(R Z6837 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z441 65),(R Z4360 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u92 Z1376 92),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2454,Z6278,Z2454,Z2454⟩,⟨Z3326,Z6992,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4784 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,(R Z5809 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2635 113),Z6548,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3579,Z7139,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,Z7440,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5040 u42 42),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2007 104),Z6034,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2953 113),(R Z6731 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4112 u120 120),Z7728,(R Z272 u22 22)⟩,⟨Z1075,Z5267,Z1075,Z1075⟩,⟨Z2318,Z6158,Z2318,Z2318⟩,⟨(R Z3224 u122 122),(R Z6872 u68 68),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z489,(R Z4608 u102 102),Z489,Z489⟩,⟨(R u92 Z1438 92),(R (R Z5408 u22 22) u86 86),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u113 Z2525 113),Z6316,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3399,Z7024,Z3399,Z3399⟩⟩,⟨⟨Z693,(R Z4875 u102 102),Z693,Z693⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5843 u42 42),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2688,Z6579,Z2688,Z2688⟩,⟨Z3635,Z7185,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3847,Z7584,(R u65 Z69 65)⟩,⟨Z917,(R Z5066 u42 42),Z917,Z917⟩,⟨Z2113,Z6066,Z2113,Z2113⟩,⟨(R u63 Z3037 63),(R Z6761 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4191 u22 22) u86 86),Z7757,(R u79 Z331 79)⟩,⟨(R u24 Z1192 24),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2357,Z6195,Z2357,Z2357⟩,⟨(R u127 Z3254 127),Z6898,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4672 u42 42),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,Z5495,Z1491,Z1491⟩,⟨Z2541,Z6416,Z2541,Z2541⟩,⟨Z3464,Z7069,Z3464,Z3464⟩⟩,⟨⟨Z719,Z4920,Z719,Z719⟩,⟨(R u100 Z1798 100),Z5865,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2739 113),Z6615,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3680,Z7245,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3885,Z7608,(R Z139 u68 68)⟩,⟨Z967,Z5144,Z967,Z967⟩,⟨(R (R Z2186 u108 108) u122 122),Z6096,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z6792 u68 68) u122 122),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u104 Z383 104),(R (R (R Z4304 u22 22) u86 86) u120 120),Z7806,(R u104 Z383 104)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z5359 u22 22) u86 86),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2390,Z6226,Z2390,Z2390⟩,⟨(R u63 Z3272 63),Z6960,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u44 Z578 44),Z4733,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u90 Z1533 90),Z5741,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2577 113),Z6504,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3519,Z7104,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4945 u22 22) u42 42) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1894,(R Z5972 u68 68),Z1894,Z1894⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6670 u122 122),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3730,Z7269,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3764,Z7360,(R u1 Z14 1)⟩,⟨(R u79 Z785 79),(R Z5024 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1945 u40 40),(R Z6018 u68 68),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u24 Z2874 24),(R Z6715 u68 68),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4060 u22 22) u86 86),Z7697,(R u65 Z233 65)⟩,⟨(R Z1044 u22 22),(R (R Z5197 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u44 Z2248 44),Z6134,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3194,(R Z6844 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z450 65),Z4456,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R (R (R Z5394 u22 22) u86 86) u120 120),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R Z2503 u108 108),Z6284,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3352,Z6998,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1656 u88 88),(R Z5816 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2652,Z6559,Z2652,Z2652⟩,⟨Z3596,Z7148,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3814,Z7450,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5045,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6040,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z2961 u122 122),(R Z6738 u68 68),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4128 u22 22) u86 86),(R Z7732 u122 122),(R Z295 u102 102)⟩,⟨Z1167,(R Z5294 u42 42),Z1167,Z1167⟩,⟨Z2330,Z6164,Z2330,Z2330⟩,⟨(R Z3228 u122 122),(R (R Z6880 u68 68) u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z496,(R Z4620 u102 102),Z496,Z496⟩,⟨Z1447,(R (R Z5413 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u113 Z2529 113),Z6336,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3415,Z7034,Z3415,Z3415⟩⟩,⟨⟨Z704,Z4892,Z704,Z704⟩,⟨(R u100 Z1752 100),(R Z5848 u42 42),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2700,Z6588,Z2700,Z2700⟩,⟨Z3642,Z7200,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7588,Z88⟩,⟨Z939,(R (R Z5077 u22 22) u86 86),Z939,Z939⟩,⟨Z2130,Z6071,Z2130,Z2130⟩,⟨(R u127 Z3051 127),(R Z6775 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4266 u22 22) u86 86),(R Z7765 u122 122),(R u79 Z341 79)⟩,⟨(R u24 Z1202 24),(R (R Z5325 u22 22) u86 86),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2364,Z6200,Z2364,Z2364⟩,⟨(R u127 Z3258 127),Z6907,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4685,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1497,(R Z5619 u102 102),Z1497,Z1497⟩,⟨(R u49 Z2545 49),Z6434,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3489,Z7074,Z3489,Z3489⟩⟩,⟨⟨Z723,(R Z4928 u102 102),Z723,Z723⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5955 u68 68),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2750,Z6622,Z2750,Z2750⟩,⟨Z3686,Z7249,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3986 u22 22) u86 86),Z7620,(R Z163 u36 36)⟩,⟨Z973,(R Z5161 u102 102),Z973,Z973⟩,⟨(R u44 Z2191 44),Z6103,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3140 63),(R Z6810 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4308 u22 22) u86 86),(R Z7816 u122 122),(R u1 Z408 1)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2397,(R Z6232 u122 122),Z2397,Z2397⟩,⟨(R u127 Z3293 127),Z6967,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u92 Z594 92),Z4740,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1542,(R Z5790 u102 102),Z1542,Z1542⟩,⟨(R u49 Z2597 49),Z6523,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3542,Z7120,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4949 u22 22) u86 86) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1917,(R Z5990 u68 68),Z1917,Z1917⟩,⟨(R (R Z2804 u86 86) u102 102),Z6691,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3737,Z7281,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R Z7397 u122 122),(R u65 Z20 65)⟩,⟨(R u79 Z789 79),(R Z5029 u42 42),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1977,(R Z6023 u68 68),Z1977,Z1977⟩,⟨(R u49 Z2914 49),(R Z6721 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z247,(R Z4086 u102 102),Z7706,Z247⟩,⟨Z1063,(R (R Z5202 u22 22) u86 86),Z1063,Z1063⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),Z6139,(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨Z3201,(R Z6853 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R Z480 u26 26),Z4492,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u92 Z1428 92),(R (R (R Z5399 u22 22) u42 42) u86 86),(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u49 Z2512 49),(R Z6291 u122 122),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3359,Z7006,Z3359,Z3359⟩⟩,⟨⟨Z679,(R (R Z4794 u22 22) u86 86),Z679,Z679⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5824,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2670 u36 36),Z6564,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3613,Z7160,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R Z7460 u122 122),(R u1 Z41 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z5050,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z6050,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6746 u68 68),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4168,Z7739,(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1177 u88 88),Z5299,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2344,Z6171,Z2344,Z2344⟩,⟨(R u63 Z3238 63),Z6886,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z500,(R Z4640 u120 120),Z500,Z500⟩,⟨Z1457,(R (R Z5417 u22 22) u86 86),Z1457,Z1457⟩,⟨(R u113 Z2533 113),(R Z6347 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3437,Z7040,Z3437,Z3437⟩⟩,⟨⟨Z710,Z4904,Z710,Z710⟩,⟨Z1783,(R Z5854 u120 120),Z1783,Z1783⟩,⟨(R u49 Z2717 49),Z6595,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3649,Z7221,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,Z7594,(R u1 Z100 1)⟩,⟨Z950,(R (R Z5082 u22 22) u86 86),Z950,Z950⟩,⟨Z2135,Z6080,Z2135,Z2135⟩,⟨Z3068,(R Z6780 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z353,(R (R (R Z4278 u22 22) u86 86) u102 102),Z7773,Z353⟩,⟨(R Z1259 u26 26),(R (R Z5348 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2375,Z6211,Z2375,Z2375⟩,⟨(R u127 Z3263 127),Z6913,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4700 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,Z5701,Z1504,Z1504⟩,⟨(R u49 Z2549 49),Z6442,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,Z7080,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z735 15),Z4933,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),(R Z5960 u68 68),(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨Z2761,(R Z6628 u122 122),Z2761,Z2761⟩,⟨Z3701,Z7255,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4008,Z7628,(R Z167 u36 36)⟩,⟨Z980,(R Z5174 u42 42),Z980,Z980⟩,⟨(R u44 Z2198 44),Z6110,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3154 127),(R Z6816 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4320,(R Z7850 u122 122),(R u1 Z420 1)⟩,⟨Z1341,(R (R Z5368 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6250,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3300 127),Z6982,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4750,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5798 u42 42) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),Z6535,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3555,Z7126,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z757 79),Z4960,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1922 u102 102),(R Z5995 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6698 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3742,(R Z7289 u122 122),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R Z7422 u122 122),(R u65 Z25 65)⟩,⟨(R u79 Z793 79),Z5034,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2001 u40 40),(R (R Z6028 u68 68) u122 122),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2927 49),(R Z6727 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z262,Z4098,(R Z7711 u122 122),Z262⟩,⟨(R Z1070 u86 86),(R (R Z5206 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2295,Z6148,Z2295,Z2295⟩,⟨Z3217,(R Z6860 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4592 u102 102),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u92 (R u90 Z1434 90) 92),(R (R Z5403 u22 22) u86 86),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u49 Z2520 49),Z6311,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3376,Z7012,Z3376,Z3376⟩⟩,⟨⟨Z688,(R (R Z4798 u22 22) u86 86),Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5837,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2681 100),Z6570,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3619,(R Z7169 u122 122),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R Z7488 u122 122),(R u1 Z45 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5054 u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2107 u42 42),Z6060,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3018,(R Z6753 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z315 15),Z4184,Z7745,(R u15 Z315 15)⟩,⟨(R u24 Z1188 24),(R Z5311 u120 120),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2350,Z6184,Z2350,Z2350⟩,⟨(R u127 Z3250 127),Z6892,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4656 u42 42),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1471,Z5486,Z1471,Z1471⟩,⟨(R u113 Z2537 113),Z6410,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3458,Z7057,Z3458,Z3458⟩⟩,⟨⟨Z715,Z4913,Z715,Z715⟩,⟨(R Z1789 u36 36),Z5858,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2731 113),(R Z6600 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3670,(R Z7226 u122 122),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,Z7599,(R u65 Z127 65)⟩,⟨Z962,(R (R Z5086 u22 22) u86 86),Z962,Z962⟩,⟨Z2180,Z6090,Z2180,Z2180⟩,⟨(R u44 Z3083 44),(R Z6785 u68 68),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z364,(R (R Z4292 u22 22) u86 86),Z7792,Z364⟩,⟨(R u90 Z1268 90),(R (R Z5352 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2381,Z6222,Z2381,Z2381⟩,⟨(R u63 Z3268 63),Z6921,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4716,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5724 u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2570 113),Z6495,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3505,Z7098,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4940 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1875,(R Z5966 u68 68),Z1875,Z1875⟩,⟨(R Z2776 u22 22),Z6664,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3724,Z7262,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4028,(R Z7632 u122 122),(R u1 Z206 1)⟩,⟨(R u24 Z989 24),Z5183,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2230,Z6119,Z2230,Z2230⟩,⟨(R u127 Z3165 127),(R Z6831 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z429,(R Z4344 u42 42),Z429,Z429⟩,⟨(R Z1366 u28 28),(R (R Z5372 u22 22) u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6262,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3320,Z6988,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4768 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5804 u102 102) u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),Z6540,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3572,Z7134,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z761 15),Z4989,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1931,(R Z6000 u68 68),Z1931,Z1931⟩,⟨(R u63 Z2826 63),Z6704,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3749,Z7322,Z3749,Z3749⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31025 ok31025)
