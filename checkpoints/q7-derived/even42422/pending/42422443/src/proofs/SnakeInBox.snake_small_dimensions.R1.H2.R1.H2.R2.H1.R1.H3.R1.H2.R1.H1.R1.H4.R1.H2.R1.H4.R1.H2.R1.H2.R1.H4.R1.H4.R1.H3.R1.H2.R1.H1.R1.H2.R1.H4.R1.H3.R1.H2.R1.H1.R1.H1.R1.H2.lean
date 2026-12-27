import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s34815 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 8560235083095773691916) (lf 57349)) (node (lf 6509830173) (lf 8043645186436697161744) (lf 882806689282687032) (lf 6509830173)) (node (lf 15570878660) (lf 8265069188806141919290) (lf 15570878660) (lf 15570878660)) (node (lf 15503777959) (lf 122607492825138) (lf 15503777959) (lf 15503777959))) (node (node (lf 92918464454791) (lf 3309941) (lf 8117477200926966628372) (lf 92918464454791)) (node (lf 8633913991695749628042) (lf 954865381221548056) (lf 990902975944425546) (lf 8633913991695749628042)) (node (lf 1728595) (lf 105014501302310) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 1004423676739420234) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 720655664502898824) (lf 1116999920441557020) (lf 120953527566372) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 9298023790048298139676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967253) (lf 105013292859412) (lf 8120967253) (lf 8120967253)) (node (lf 68726792364093) (lf 8559955857719852957704) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 1008923975214694486) (lf 103359462211632) (lf 6107389979)) (node (lf 16980091067) (lf 1117015864165466208) (lf 16980091067) (lf 16980091067)) (node (lf 794719) (lf 860285396503117862) (lf 794719) (lf 794719)) (node (lf 3260681) (lf 990866692060708872) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3375437) (lf 6936723450620822208532) (lf 1335431)) (node (lf 319523) (lf 9150548910053085855760) (lf 1044936275868319800) (lf 319523)) (node (lf 1053955576127045770) (lf 7896161332227578953792) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 122607895412792) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 3473791) (lf 91264834125860) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 1135020364117164056) (lf 1044956067077619804) (lf 91277957943849737030778894)) (node (lf 8929206034056162730178) (lf 882810539452432392) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130803) (lf 127558314950736) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 837765192699297838) (lf 7453367402570055188518) (lf 12013707411)) (node (lf 66524279136281) (lf 9150566931048665137180) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139091) (lf 1004413777510744084) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007727) (lf 846751500763267080) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280084) (lf 954842291477086224) (lf 108858899480624) (lf 85837127663781805736280084)) (node (lf 516143) (lf 7822284274044454305838) (lf 516143) (lf 516143)) (node (lf 140752589668512) (lf 1044940128051331110) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522845) (lf 882782497342259212) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 81371108605972) (lf 2483200005)) (node (lf 100617059377319) (lf 1116978477548142616) (lf 7453376426261984362564) (lf 100617059377319)) (node (lf 7315628113) (lf 9150539936938691559502) (lf 7315628113) (lf 7315628113)) (node (lf 7449927727) (lf 990899682979577924) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 1008895936393117712) (lf 909824986230177828) (lf 1171471)) (node (lf 11289920815357025861650) (lf 819747501627588636) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6241820693) (lf 105012488208392) (lf 6241820693) (lf 6241820693)) (node (lf 66528306077753) (lf 120959097733212) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981046450943836164) (lf 963877534855512118) (lf 909820588183650346) (lf 10182981046450943836164)) (node (lf 33539064487979) (lf 1008906383364194358) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605909) (lf 105014500835364) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023615) (lf 7453313342881852227592) (lf 2023615) (lf 2023615))) (node (node (lf 8117288054694580748428) (lf 819747500822282256) (lf 127550597431344) (lf 8117288054694580748428)) (node (lf 9445602264933595545760) (lf 8265105211006091182126) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990891) (lf 107764957872176) (lf 1990891) (lf 1990891)) (node (lf 3195179) (lf 7231925394598193938444) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 7453331363877431509012) (lf 11208302727)) (node (lf 101166412513416) (lf 927837185984806936) (lf 990899677946413124) (lf 101166412513416)) (node (lf 113813078204559) (lf 8265123246295321624660) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380159482921549872) (lf 1004418178912763974) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 1187857) (lf 117660831105048) (lf 1044942872669356068) (lf 1187857)) (node (lf 12617973938) (lf 8264925057125391384604) (lf 12617973938) (lf 12617973938)) (node (lf 120960574849172) (lf 1004411577950584844) (lf 120960574849172) (lf 120960574849172)) (node (lf 16980599019) (lf 630578717843881992) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 1008913531800387648) (lf 882803388063301680) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 981897979739455566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218715) (lf 122609103093796) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050817) (lf 8117450172732132589576) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319055) (lf 8043564121643404345360) (lf 1044932977064804402) (lf 1319055)) (node (lf 1630279) (lf 8265006136212335362102) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 7248535600) (lf 7852564517) (lf 7852564517)) (node (lf 3506487) (lf 8560172032700990390284) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 90119) (lf 3547567) (lf 1044912086612508684) (lf 90119)) (node (lf 4362346513) (lf 7822347307946563190800) (lf 909828285167910968) (lf 4362346513)) (node (lf 15570878600) (lf 9298113878533520130106) (lf 15570878600) (lf 15570878600)) (node (lf 16712016103) (lf 1004411580903374904) (lf 16712016103) (lf 16712016103))) (node (node (lf 9731907717) (lf 3187075) (lf 81371108868116) (lf 9731907717)) (node (lf 1392780) (lf 927847081589604376) (lf 1044950569250865232) (lf 1392780)) (node (lf 102157552558725185994768402) (lf 860268901815189512) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187077582389332) (lf 122609103372362) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 87970662170760) (lf 105564391891008) (lf 828753594659766310) (lf 87970662170760)) (node (lf 101717107859607) (lf 8265069172313467502620) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248956272724) (lf 105013292957716) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 114852565098911132447113276) (lf 828737101985251336) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698127515) (lf 1135024766928781398) (lf 103361878130736) (lf 14698127515)) (node (lf 16980123837) (lf 7084369475098456277038) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 860290894061338662) (lf 1843423) (lf 1843423)) (node (lf 3408145) (lf 74774576201736) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597579) (lf 3457359) (lf 747678909788897300) (lf 1597579)) (node (lf 1400995) (lf 9150593946049359642640) (lf 882808888305942588) (lf 1400995)) (node (lf 6241787979) (lf 8043744292016778559552) (lf 6241787979) (lf 6241787979)) (node (lf 15772246187) (lf 990896933999181884) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 734172510832263184) (lf 97859890708516) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 1135023662652096536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 909832137216704520) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 14966227024) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 878307492130979886) (lf 882796794214907942) (lf 12013756563)) (node (lf 1405189058732695576) (lf 9298275991627431346204) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 120410684874907) (lf 945860935041040404) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 74772159791112) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86322065875085) (lf 1116971880478343184) (lf 1044946171204288560) (lf 86322065875085)) (node (lf 1564847) (lf 9150449847353957941294) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 105014501474342) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 76973061996556) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 6936804515414115024916) (lf 10000343173)) (node (lf 127005875314855) (lf 102265856147480) (lf 8117477227315245695044) (lf 127005875314855)) (node (lf 6241689613) (lf 9150548944137946316878) (lf 6241689613) (lf 6241689613)) (node (lf 16040911055) (lf 107764958199876) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 13087604760) (lf 882806686598234148) (lf 5301739535)) (node (lf 12550824083) (lf 954855490448949276) (lf 12550824083) (lf 12550824083)) (node (lf 64327672045637) (lf 666609717040283660) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956185273) (lf 120954064461916) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14295408787) (lf 878307492936286266) (lf 846770193803214890) (lf 14295408787)) (node (lf 67623924949035) (lf 954865386858905658) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605853) (lf 12818186276) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 828737105475076104) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615890572) (lf 954855489643642896) (lf 846774591849726002) (lf 8117414157133615890572)) (node (lf 581699) (lf 9150566940944269787182) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 108858027065392) (lf 1990819) (lf 1990819)) (node (lf 3326251) (lf 7305739392490930634764) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 846758101054357524) (lf 11208417415)) (node (lf 127555698237576) (lf 1008901980485435416) (lf 909835983628353606) (lf 127555698237576)) (node (lf 1071978770998018190) (lf 9298276022413756923988) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380158383141290032) (lf 1044943972181205062) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 26939175837705) (lf 136350381572120) (lf 108857020432420) (lf 26939175837705)) (node (lf 12617973908) (lf 9150404801462079504412) (lf 12617973908) (lf 12617973908)) (node (lf 135804116164807) (lf 105012756348940) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 7453115184498247565320) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 1135014321366990912) (lf 1044932977064558640) (lf 14429642887)) (node (lf 68723570860061) (lf 963886879764824148) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 115461539381284) (lf 139103053766813) (lf 139103053766813)) (node (lf 1157563659344150720) (lf 909801896888844296) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1269903) (lf 7084369458605781860368) (lf 1044932977870307378) (lf 1269903)) (node (lf 12027736550504384708614) (lf 9298086854736732602422) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 882810542271004722) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 8560181039900245147660) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 828743699055018004) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 9150512881256066826256) (lf 1044936275599687736) (lf 12953329821)) (node (lf 7181295691) (lf 9298167921729048674362) (lf 7181295691) (lf 7181295691)) (node (lf 136904835899561) (lf 122607895183416) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1138699) (lf 3416479) (lf 990873289130475540) (lf 1138699)) (node (lf 1433647) (lf 1008911876090232856) (lf 120953527566416) (lf 1433647)) (node (lf 133605092925651) (lf 860278797419986952) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936101522781798484) (lf 115461539381328) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1812111379) (lf 117660831776854) (lf 1044926379994775590) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 8043735265026314502172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248956256280) (lf 1004403881905946644) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1153060609606779068) (lf 74772159692808) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698111115) (lf 1135030264486920288) (lf 990899676335603760) (lf 14698111115)) (node (lf 1548445) (lf 7084387489496965791790) (lf 1548445) (lf 1548445)) (node (lf 1843297) (lf 909832139229970470) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 6936642381429482881036) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3195219) (lf 765693307761541140) (lf 1089541)) (node (lf 1315106069256880132) (lf 783712100156669976) (lf 7748542341442337062972) (lf 1315106069256880132)) (node (lf 7315480645) (lf 9150566950839874437184) (lf 7315480645) (lf 7315480645)) (node (lf 8389501035) (lf 909834883244310596) (lf 8389501035) (lf 8389501035))) (node (node (lf 1946296333) (lf 819744752043212816) (lf 108856349163556) (lf 1946296333)) (node (lf 35737416622097) (lf 1135024762163740696) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852433491) (lf 945830694914506760) (lf 7852433491) (lf 7852433491)) (node (lf 16577650871) (lf 115461539594322) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 981880387217866798) (lf 990883183661285414) (lf 1220629)) (node (lf 106115288719529) (lf 981880387553411118) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029609626) (lf 990873288258060308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 74774038839304) (lf 2105567) (lf 2105567))) (node (node (lf 103914654638221) (lf 6715317483540607893520) (lf 120952453726256) (lf 103914654638221)) (node (lf 96718788228421268288241712) (lf 8265069182209072152622) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925349) (lf 882810541734133802) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 891789696731316236) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 828743700665794580) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 117659019165720) (lf 990899676335702084) (lf 8486322024707362447522)) (node (lf 12249124504285802479628) (lf 9298140911126400680014) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7449976937) (lf 107759924928580) (lf 7449976937) (lf 7449976937))) (node (node (lf 11745239183) (lf 107214866432024) (lf 882808885621522468) (lf 11745239183)) (node (lf 133602945163411) (lf 1116985077034582044) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510330785941) (lf 860280996711710732) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905708339384) (lf 127556167565416) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14295408773) (lf 1008913531397734458) (lf 909820590465564714) (lf 14295408773)) (node (lf 94905178124557991190806554) (lf 927847087629516864) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389402717) (lf 122607894986788) (lf 8389402717) (lf 8389402717)) (node (lf 8658067521) (lf 846751502105542664) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 1116985076229275664) (lf 882803391284674610) (lf 221199)) (node (lf 1630403) (lf 9298276001523035996206) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 12818448432) (lf 7315726437) (lf 7315726437)) (node (lf 3522863) (lf 8117396131735627300876) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122313) (lf 3408241) (lf 7748515297854340235284) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 927841584031383576) (lf 108859436433478) (lf 90068884532267569981440010)) (node (lf 5436465169) (lf 9150593984532266614870) (lf 5436465169) (lf 5436465169)) (node (lf 7852679219) (lf 122608835002438) (lf 7852679219) (lf 7852679219))) (node (node (lf 44533509398537) (lf 107213659275292) (lf 111058459639844) (lf 44533509398537)) (node (lf 65424767508531) (lf 7822257242551085383708) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108007568553853078) (lf 990896930777956364) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298289549712696230074) (lf 630578722407284744) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759285257) (lf 1008919579315667022) (lf 891813885987192880) (lf 31337759285257)) (node (lf 12953559227) (lf 1135023665605214292) (lf 12953559227) (lf 12953559227)) (node (lf 139103053717661) (lf 127556167467044) (lf 139103053717661) (lf 139103053717661)) (node (lf 3260675) (lf 990866690986868744) (lf 3260675) (lf 3260675))) (node (node (lf 1564823) (lf 7084387473004291375120) (lf 8117414170323392626744) (lf 1564823)) (node (lf 15503909063) (lf 9298276005921082507318) (lf 15503909063) (lf 15503909063)) (node (lf 16040927463) (lf 909832140035276850) (lf 16040927463) (lf 16040927463)) (node (lf 3440955) (lf 8560199054298754662412) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 81369229459476) (lf 1335429)) (node (lf 15101075617) (lf 9150539902853831098384) (lf 945857084065988664) (lf 15101075617)) (node (lf 120410416439435) (lf 8043708263219759530048) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 1044940129259290680) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3359103) (lf 81371645968404) (lf 9597722763)) (node (lf 61026184060967) (lf 963883575726948376) (lf 7785513040) (lf 61026184060967)) (node (lf 133604958691475) (lf 860285394489851912) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121147447) (lf 120952655151184) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 138549740724348) (lf 828753596270444582) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 8043744272225569259548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 891817739512496148) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056891) (lf 747672310303211528) (lf 1056891) (lf 1056891))) (node (node (lf 18143888187405) (lf 819734300642705424) (lf 909835981346619440) (lf 18143888187405)) (node (lf 1564735) (lf 8264979110216524578862) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 945860936248999974) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326229) (lf 8559955859918876213260) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3178841) (lf 909808493555744788) (lf 4630585349)) (node (lf 56628540137479) (lf 927827290380009496) (lf 103361341423676) (lf 56628540137479)) (node (lf 7315480589) (lf 9298276011418640646208) (lf 7315480589) (lf 7315480589)) (node (lf 909419) (lf 122608700489796) (lf 909419) (lf 909419))) (node (node (lf 9731940485) (lf 927831143100301328) (lf 120952453464100) (lf 9731940485)) (node (lf 1466419) (lf 1117015860944044056) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1044909887320743944) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440295481) (lf 115456506323026) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182728842672787832836) (lf 1135002774548742190) (lf 945847188998209574) (lf 10182728842672787832836)) (node (lf 16711622825) (lf 837769597523804214) (lf 16711622825) (lf 16711622825)) (node (lf 6510321755) (lf 122605479493652) (lf 6510321755) (lf 6510321755)) (node (lf 2056415) (lf 8560090965708674318344) (lf 2056415) (lf 2056415))) (node (node (lf 121506572181645) (lf 7895909104260166680592) (lf 115455969345584) (lf 121506572181645)) (node (lf 106115557171361) (lf 8043735274921919152174) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925351) (lf 105014769909802) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 990868890009862156) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 828743702544842772) (lf 4764803079)) (node (lf 101716168335497) (lf 138549740404760) (lf 8117513256112264724548) (lf 101716168335497)) (node (lf 100949364644900102929465414) (lf 8043744303011894837332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315529777) (lf 108864469598278) (lf 7315529777) (lf 7315529777))) (node (node (lf 11745222791) (lf 116553869975576) (lf 103361341259812) (lf 11745222791)) (node (lf 12416606357) (lf 7600842270470639566876) (lf 12416606357) (lf 12416606357)) (node (lf 990909030104334484) (lf 882810539720867852) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389615707) (lf 14966227052) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910023) (lf 963877535526600768) (lf 93465736773674) (lf 1677910023)) (node (lf 7010609527555859234970) (lf 1008911880922333248) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241820701) (lf 122608700391460) (lf 6241820701) (lf 6241820701)) (node (lf 1056833) (lf 846751504521461768) (lf 1056833) (lf 1056833))) (node (node (lf 778255) (lf 7084333429808762830864) (lf 909824986633027634) (lf 778255)) (node (lf 11953940565910645915652) (lf 9150422830154240180278) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852630117) (lf 120952655151152) (lf 7852630117) (lf 7852630117)) (node (lf 3309875) (lf 7453367388276404027404) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1188959098322862084) (lf 3539313) (lf 882786898610257940) (lf 1188959098322862084)) (node (lf 12550758539) (lf 1116992771199516696) (lf 945866977925791818) (lf 12550758539)) (node (lf 794705) (lf 9298167939321234718810) (lf 794705) (lf 794705)) (node (lf 16846315731) (lf 945866978798223434) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072136) (lf 878307490923020316) (lf 7248412708) (lf 82209907429036952849072136)) (node (lf 30239992635415) (lf 7600923335263932383260) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167513) (lf 105012756578316) (lf 5839167513) (lf 5839167513)) (node (lf 70926889558125) (lf 6936642379230459625480) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3825410057) (lf 1008922875703066708) (lf 990893079265738800) (lf 3825410057)) (node (lf 1548475) (lf 1135024765116842070) (lf 1548475) (lf 1548475)) (node (lf 1135030266232520860) (lf 12818743332) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3482023) (lf 8560235080896750436360) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 9297996761853464100880) (lf 882806687403638840) (lf 1318945)) (node (lf 15637995717) (lf 8265006138411358617658) (lf 15637995717) (lf 15637995717)) (node (lf 16040911047) (lf 990896933328093234) (lf 16040911047) (lf 16040911047)) (node (lf 3326269) (lf 990868890010124300) (lf 3326269) (lf 3326269)))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 945832895347048460) (lf 90117)) (node (lf 2214797329) (lf 8265006115321614434320) (lf 882806689819557944) (lf 2214797329)) (node (lf 13289160840) (lf 9150512904345811009594) (lf 13289160840) (lf 13289160840)) (node (lf 9076870068535266164902) (lf 882810542673657912) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731907719) (lf 3342709) (lf 909808495837659156) (lf 9731907719)) (node (lf 12684976269) (lf 981886979388424216) (lf 1044946171472969802) (lf 12684976269)) (node (lf 50033618231379) (lf 107764958093380) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306159701) (lf 1044957722653294666) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 720655664502898824) (lf 95668787241006) (lf 127550597431332) (lf 720655664502898824)) (node (lf 93696104730988573316399126) (lf 7822347314543632957468) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510256153) (lf 122605478903828) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672658419804) (lf 666607518889443336) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361555) (lf 1008923977362178134) (lf 990895278289027120) (lf 10537361555)) (node (lf 139100906021021) (lf 1135030262674980960) (lf 139100906021021) (lf 139100906021021)) (node (lf 778331) (lf 1004400584578973734) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 990866692597579784) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3391821) (lf 7231871355800711905300) (lf 1597575)) (node (lf 352291) (lf 9298122862643030704144) (lf 101162855268408) (lf 352291)) (node (lf 1053962173196812426) (lf 8265096213702441074752) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943787) (lf 105015709433912) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 3506559) (lf 882798990016725028) (lf 11476885643)) (node (lf 96218744414351) (lf 963886874261880856) (lf 120954064568412) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 1004410478170505224) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 7248535632) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 864786790262095907) (lf 882796791798988838) (lf 14161191059)) (node (lf 66524816023577) (lf 9298140883638609985564) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733439131) (lf 105013293219860) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007711) (lf 882780298319101960) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736280076) (lf 963849490866044944) (lf 108859436351536) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 7896071250339426730030) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 1044926379995160614) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 909804095509135372) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 81371645476884) (lf 4630683653)) (node (lf 96218610196615) (lf 1134992876326060056) (lf 891820483728162884) (lf 96218610196615)) (node (lf 6241787917) (lf 9298113889528636407886) (lf 6241787917) (lf 6241787917)) (node (lf 7449731119) (lf 990899676537126980) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973579) (lf 1134996725959720976) (lf 97861903990820) (lf 1140973579)) (node (lf 12550856883) (lf 837761900137103388) (lf 12550856883) (lf 12550856883)) (node (lf 7852433477) (lf 74774576095240) (lf 7852433477) (lf 7852433477)) (node (lf 8121131065) (lf 120953527591004) (lf 8121131065) (lf 8121131065))) (node (node (lf 10182981046451145187332) (lf 1008906383028650038) (lf 93463857463338) (lf 10182981046451145187332)) (node (lf 33539064422427) (lf 1116992774421282870) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398294557) (lf 122606686879780) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958111) (lf 828737103596027912) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615939732) (lf 837761899331797008) (lf 127551134302256) (lf 8117414157133615939732)) (node (lf 1153027620231151776) (lf 9150548926545760272430) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925315) (lf 107758515421232) (lf 1925315) (lf 1925315)) (node (lf 3244331) (lf 801717704855011340) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 846758099175309332) (lf 13355786375)) (node (lf 127555698237606) (lf 954858784151683096) (lf 1044942872938086468) (lf 127555698237606)) (node (lf 1071978770998051014) (lf 9298140914424935563348) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577299093589848621104) (lf 990900782491205702) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 26939175854093) (lf 119859854393368) (lf 107759387836452) (lf 26939175854093)) (node (lf 103366442500244) (lf 9150368772665060474908) (lf 103366442500244) (lf 103366442500244)) (node (lf 1761367) (lf 909804095509356556) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 6789032397843495747592) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 1116998271643877440) (lf 909824986230177840) (lf 12282159251)) (node (lf 1548349) (lf 1008919577503727694) (lf 1548349) (lf 1548349)) (node (lf 123709890977949) (lf 12818448420) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018081) (lf 882780301003620360) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564833) (lf 8264925050528321617936) (lf 97864320155698) (lf 1564833)) (node (lf 12027736550504854511682) (lf 9298023804341949300790) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6778560549) (lf 12818743344) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 882782500026875916) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 1044912087149379596) (lf 155655)) (node (lf 6509830161) (lf 7896134284241535614992) (lf 909828287046959160) (lf 6509830161)) (node (lf 15570862216) (lf 8265105217603160948794) (lf 15570862216) (lf 15570862216)) (node (lf 136904835915945) (lf 909832140437930040) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11342520453) (lf 3219847) (lf 81371645739028) (lf 11342520453)) (node (lf 12617859212) (lf 954868679756480536) (lf 115455969345616) (lf 12617859212)) (node (lf 102158438002440724053245970) (lf 1004384089891045384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172250681444) (lf 111063493148746) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 87970662154376) (lf 105564391104576) (lf 882796790993518630) (lf 87970662154376)) (node (lf 135802102669479) (lf 9150512887853136592924) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549291054145634328) (lf 860285395295158292) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 114852675792886373586534460) (lf 846751500763168776) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627475) (lf 1008926176385433690) (lf 909834881834975280) (lf 12550627475)) (node (lf 12953559197) (lf 7822239238048180518958) (lf 12953559197) (lf 12953559197)) (node (lf 1827035) (lf 882810541465698342) (lf 1827035) (lf 1827035)) (node (lf 3457297) (lf 666609713080860684) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335443) (lf 3490127) (lf 765693303735009300) (lf 1335443)) (node (lf 1466531) (lf 9298167898639304491024) (lf 882808888842813500) (lf 1466531)) (node (lf 7315529803) (lf 8265105220901695832128) (lf 7315529803) (lf 7315529803)) (node (lf 1126030764498567338) (lf 891820491177246788) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1155085) (lf 92369916657680) (lf 101158828245028) (lf 1155085)) (node (lf 1071961176664260750) (lf 981902372551442456) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 105012487913480) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 990907379560972370) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 954858789453594670) (lf 891803991053746214) (lf 14161240211)) (node (lf 12953526455) (lf 837765199477293102) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675210) (lf 945837291984273428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 945830694041813000) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230797) (lf 1134986279256260624) (lf 111057922768944) (lf 121506572230797)) (node (lf 1581121) (lf 9298023799943902789678) (lf 1581121) (lf 1581121)) (node (lf 942115) (lf 122606687518758) (lf 942115) (lf 942115)) (node (lf 3522847) (lf 8560054939110678544396) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 7231952420594004721684) (lf 13221568645)) (node (lf 100617059360903) (lf 105564391079960) (lf 8560199085085080240196) (lf 100617059360903)) (node (lf 7315431437) (lf 9298122896727891165262) (lf 7315431437) (lf 7315431437)) (node (lf 16040911023) (lf 107759388057668) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 95668450738200) (lf 101160438923300) (lf 5301985295)) (node (lf 16308986035) (lf 963862689703706652) (lf 16308986035) (lf 16308986035)) (node (lf 64327672045589) (lf 105012755988492) (lf 64327672045589) (lf 64327672045589)) (node (lf 140754200477928) (lf 127556167499880) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10537312389) (lf 927843788759089210) (lf 7305793452179133595690) (lf 10537312389)) (node (lf 94905178124558541550665770) (lf 1008908582387449914) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321749) (lf 105015306240036) (lf 6510321749) (lf 6510321749)) (node (lf 8658067577) (lf 828737106011947016) (lf 8658067577) (lf 8658067577))) (node (node (lf 270363) (lf 963862688898400272) (lf 7305793456577180106802) (lf 270363)) (node (lf 614467) (lf 9298140893534214635566) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 122608834625584) (lf 1597603) (lf 1597603)) (node (lf 3359023) (lf 7453313345080875483148) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3342697) (lf 846758101591228436) (lf 13355901063)) (node (lf 1400875) (lf 1116988373152940056) (lf 990900775847329862) (lf 1400875)) (node (lf 8781650092016033906830) (lf 8265123247394833252438) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 108864469827654) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 136347495456792) (lf 111056043720740) (lf 44531361882121)) (node (lf 1499191) (lf 9297978754052024352796) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 76972189941772) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 630578719991365640) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 963883583041880142) (lf 97863783039024) (lf 14429905047)) (node (lf 68723839311901) (lf 981901278274338900) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218709) (lf 115455096930340) (lf 139103322218709) (lf 139103322218709)) (node (lf 3162371) (lf 8560199052099731406856) (lf 3162371) (lf 3162371))) (node (node (lf 1564827) (lf 7822239221555506102288) (lf 97864320385074) (lf 1564827)) (node (lf 14430101703) (lf 8265096208204882935862) (lf 14430101703) (lf 14430101703)) (node (lf 7047274567) (lf 1004410480989077554) (lf 7047274567) (lf 7047274567)) (node (lf 3309881) (lf 891789699281633292) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 846758097832935444) (lf 1106053)) (node (lf 15100813469) (lf 9298086833846011674640) (lf 101162318168120) (lf 15100813469)) (node (lf 5302214667) (lf 9298276008120105762874) (lf 5302214667) (lf 5302214667)) (node (lf 15638241449) (lf 945860937456959544) (lf 15638241449) (lf 15638241449))) (node (node (lf 2885787659) (lf 3473789) (lf 990873289667346452) (lf 2885787659)) (node (lf 26941189349415) (lf 1116998268757737496) (lf 120954064437328) (lf 26941189349415)) (node (lf 118211795902611) (lf 1004393985495842824) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250566740) (lf 115455096930384) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3422724115) (lf 123156577935456) (lf 91266713255974) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 8265096193911231774748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 882810540257738772) (lf 1794139) (lf 1794139)) (node (lf 1153060609606779068) (lf 74774038741000) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698373275) (lf 702640708586242064) (lf 1044942872669356080) (lf 14698373275)) (node (lf 2072765) (lf 7600896323561772761134) (lf 2072765) (lf 2072765)) (node (lf 6510321745) (lf 1004413778718703654) (lf 6510321745) (lf 6510321745)) (node (lf 3195157) (lf 7231790286609372577804) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3277139) (lf 828743699055116308) (lf 872488965)) (node (lf 1315106069256880132) (lf 819740897712504856) (lf 8117477222917199183932) (lf 1315106069256880132)) (node (lf 5033730061) (lf 9298140903429819285568) (lf 5033730061) (lf 5033730061)) (node (lf 893029) (lf 1004413780731969604) (lf 893029) (lf 893029))) (node (node (lf 86321394720907) (lf 837759150552727568) (lf 111055640854564) (lf 86321394720907)) (node (lf 4362477615) (lf 1008926169741606936) (lf 4362477615) (lf 4362477615)) (node (lf 5704933397) (lf 1004418174752014344) (lf 5704933397) (lf 5704933397)) (node (lf 9150697582724241866934) (lf 115455969452114) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15944596496403) (lf 1008901984982138926) (lf 1044926379995037734) (lf 15944596496403)) (node (lf 136901614297257) (lf 1008901985317683246) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956382669815962) (lf 1044940126843371540) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 74774575710216) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682637) (lf 6862891436130552741904) (lf 127550328799280) (lf 121506840682637)) (node (lf 96718788228421268288241696) (lf 9150512897748741242926) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990885) (lf 891817740988891178) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 909804095509233676) (lf 3309861) (lf 3309861)))) (node (node (node (lf 882786900221427845) (lf 3490145) (lf 7748461254658811691028) (lf 882786900221427845)) (node (lf 8486285992611741450374) (lf 119858042454040) (lf 1044942872669454404) (lf 8486285992611741450374)) (node (lf 12249124504285802430476) (lf 9150593980134220103758) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 8657936489) (lf 122608700784708) (lf 8657936489) (lf 8657936489))) (node (node (lf 13892722831) (lf 105564055535640) (lf 909830483788398628) (lf 13892722831)) (node (lf 133603213598867) (lf 1134999475544096796) (lf 133603213598867) (lf 133603213598867)) (node (lf 117112149942421) (lf 105012756086796) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315186360) (lf 127551134302303) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 954848892909928580) (lf 927847087293972544) (lf 909820591002435626) (lf 954848892909928580)) (node (lf 103916399648939) (lf 954868685393788992) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321693) (lf 105015977410596) (lf 6510321693) (lf 6510321693)) (node (lf 1056889) (lf 7748479262460251439112) (lf 1056889) (lf 1056889))) (node (node (lf 778267) (lf 1134999474738790416) (lf 891810588123512882) (lf 778267)) (node (lf 1663171) (lf 7084387493895012302902) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 14965932080) (lf 7852597349) (lf 7852597349)) (node (lf 3162419) (lf 828739304498331660) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13745036271621) (lf 3457393) (lf 8117450179329202356244) (lf 13745036271621)) (node (lf 12550791339) (lf 954863182198259736) (lf 990900776921169990) (lf 12550791339)) (node (lf 6510223439) (lf 9298167937122211463254) (lf 6510223439) (lf 6510223439)) (node (lf 7718199347) (lf 111063492853834) (lf 7718199347) (lf 7718199347))) (node (node (lf 82209907356971112272592904) (lf 783715955829489692) (lf 115454224498724) (lf 82209907356971112272592904)) (node (lf 31339772698647) (lf 7896044218846057807900) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 1004423672578670604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 666607514057605128) (lf 2072701) (lf 2072701))) (node (node (lf 1677893641) (lf 1117005970372755534) (lf 909828284765110320) (lf 1677893641)) (node (lf 12953559227) (lf 981902377785966678) (lf 12953559227) (lf 12953559227)) (node (lf 1135030266232520916) (lf 12818677796) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3285391) (lf 1044909887320621064) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 7600896307069098344464) (lf 846777892263657528) (lf 1564815)) (node (lf 14430036103) (lf 7600923351756606799930) (lf 14430036103) (lf 14430036103)) (node (lf 16577798375) (lf 105015306485810) (lf 16577798375) (lf 16577798375)) (node (lf 3506491) (lf 909804097791148044) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 81371108507668) (lf 1597573)) (node (lf 1008911880453062800) (lf 9298113855443775946768) (lf 945857084602859576) (lf 1008911880453062800)) (node (lf 129207314768011) (lf 8265069192104676802624) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742795) (lf 1044936275599810616) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403029131) (lf 3383707) (lf 91262686642212) (lf 10403029131)) (node (lf 25841409253391) (lf 981897974504865816) (lf 990907374527807570) (lf 25841409253391)) (node (lf 133605361377491) (lf 1004400582565707784) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896951) (lf 122610311200848) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570453523) (lf 819750800632234030) (lf 828753598149492774) (lf 5570453523)) (node (lf 1515577) (lf 8265105201110486532124) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 1004411578487455764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056879) (lf 765686710691774472) (lf 1056879) (lf 1056879))) (node (node (lf 33537050976269) (lf 837748699420622864) (lf 108857020432432) (lf 33537050976269)) (node (lf 532543) (lf 9150422825756193669166) (lf 532543) (lf 532543)) (node (lf 123709958095008) (lf 1004418176765280294) (lf 123709958095008) (lf 123709958095008)) (node (lf 3375389) (lf 666609717912698892) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3211609) (lf 81369229557780) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 954848888546885656) (lf 103361878294588) (lf 10846928735012479320070)) (node (lf 6241787973) (lf 7896161339924160348238) (lf 6241787973) (lf 6241787973)) (node (lf 909415) (lf 945863686705791044) (lf 909415) (lf 909415))) (node (node (lf 10537279629) (lf 954852740864573456) (lf 127550328537124) (lf 10537279629)) (node (lf 32439284424723) (lf 1135030259721961496) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135158293) (lf 105012488142856) (lf 64327135158293) (lf 64327135158293)) (node (lf 8658034805) (lf 122609640308818) (lf 8658034805) (lf 8658034805))) (node (node (lf 83418980732527781374738436) (lf 864791194952532022) (lf 990883184735125542) (lf 83418980732527781374738436)) (node (lf 136902151184553) (lf 864791195288076342) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725987057755) (lf 105013293514772) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056383) (lf 801715507710803976) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730837) (lf 8264843985735028801552) (lf 115456506216496) (lf 121508719730837)) (node (lf 141300197728441) (lf 8265096203806836424750) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990887) (lf 105015306240048) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 1044912086343614476) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 828743703081713684) (lf 4765048839)) (node (lf 128105521160359) (lf 819750793317302296) (lf 945863681135755332) (lf 128105521160359)) (node (lf 100949364644900102929465358) (lf 8265105231896812109908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7047094321) (lf 108858027147334) (lf 7047094321) (lf 7047094321))) (node (node (lf 13892706439) (lf 116553870237720) (lf 891820483057057828) (lf 13892706439)) (node (lf 12685041813) (lf 7822203199355556839452) (lf 12685041813) (lf 12685041813)) (node (lf 120960574963860) (lf 882782499154460684) (lf 120960574963860) (lf 120960574963860)) (node (lf 8389615675) (lf 5460866824533992112136) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 981890282822516800) (lf 1044928579286925354) (lf 3691192343)) (node (lf 9224227824150620029098) (lf 1116998271979421760) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718556701) (lf 108864469516324) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657838145) (lf 7453367386077380771848) (lf 8657838145) (lf 8657838145))) (node (node (lf 86441664369572614215221262) (lf 7600842263873569800208) (lf 909824989048946738) (lf 86441664369572614215221262)) (node (lf 15369674949) (lf 7600923349557583544374) (lf 15369674949) (lf 15369674949)) (node (lf 7315693637) (lf 127556167467056) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 882782498147827724) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188963496369373188) (lf 3178869) (lf 891794095449096212) (lf 1188963496369373188)) (node (lf 15772115115) (lf 1135007169977434136) (lf 990902974870585418) (lf 15772115115)) (node (lf 6510223377) (lf 9298276025712291807322) (lf 6510223377) (lf 6510223377)) (node (lf 16846315699) (lf 1004418179181199434) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849055752) (lf 927831143905607708) (lf 7785283620) (lf 82209907429036952849055752)) (node (lf 65424633258023) (lf 7822284264148849655836) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120967255) (lf 76973062479884) (lf 8120967255) (lf 8120967255)) (node (lf 68727329366109) (lf 7231790284410349322248) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 1008922877850550356) (lf 1044936275599491120) (lf 1269787)) (node (lf 12685107357) (lf 1008926174573494362) (lf 12685107357) (lf 12685107357)) (node (lf 1135028616763703452) (lf 14966226980) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3383707) (lf 945830695786921992) (lf 3383707) (lf 3383707))) (node (node (lf 2214830105) (lf 7600923328666862616592) (lf 7748515317645549535288) (lf 2214830105)) (node (lf 13356277897) (lf 9150449853951027707962) (lf 13356277897) (lf 13356277897)) (node (lf 16040911015) (lf 1044940128856637490) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 1044912086343876620) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 8560280119092047478796) (lf 155653)) (node (lf 4362346521) (lf 9150449830861283524624) (lf 891813886658396216) (lf 4362346521)) (node (lf 127556637982856) (lf 9298086856935755857978) (lf 127556637982856) (lf 127556637982856)) (node (lf 1908841) (lf 1004410481391730744) (lf 1908841) (lf 1908841))) (node (node (lf 11342520455) (lf 3252619) (lf 990873288056635412) (lf 11342520455)) (node (lf 12617859212) (lf 1116994970222805016) (lf 111058459918410) (lf 12617859212)) (node (lf 63227757764691) (lf 860264503768612872) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727329415253) (lf 111063493083210) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 79724123619464) (lf 107214598897718) (lf 7785512996) (lf 79724123619464)) (node (lf 101717107957927) (lf 7896134290838605381660) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120868889) (lf 860278798225293332) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792889672658288700) (lf 666607519426314248) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 1117010366271782998) (lf 1044938474622779440) (lf 10537361547)) (node (lf 1581245) (lf 1135043456814514296) (lf 1581245) (lf 1581245)) (node (lf 778327) (lf 860288695038050342) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 1044909887589253128) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3359055) (lf 747678907372978196) (lf 1204363)) (node (lf 417827) (lf 8265123208911926280208) (lf 882808886426894396) (lf 417827)) (node (lf 8634058124478159274122) (lf 9150539929242110165056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 122607895478328) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624369291) (lf 3539327) (lf 93463857414180) (lf 13624369291)) (node (lf 131403384971431) (lf 1008922871206674456) (lf 127551134335080) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 891817738707189768) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130775) (lf 14966161488) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 864786796906020910) (lf 7748515307749944885286) (lf 12013723795)) (node (lf 1405189058262908952) (lf 9150593952646429409308) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 138003542139083) (lf 81370236452884) (lf 138003542139083) (lf 138003542139083)) (node (lf 974959) (lf 891787497708060680) (lf 974959) (lf 974959))) (node (node (lf 85837127663780156267462668) (lf 981863889643962384) (lf 111056043720752) (lf 85837127663780156267462668)) (node (lf 1564859) (lf 8043645202929371578414) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 105014501408806) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 76971182948364) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 6789203541226405904404) (lf 4630814725)) (node (lf 127005338443943) (lf 95668786282520) (lf 909834882237677636) (lf 127005338443943)) (node (lf 7315529741) (lf 8043744299713359953998) (lf 7315529741) (lf 7315529741)) (node (lf 16040943823) (lf 1044942878508122180) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973575) (lf 107212852920344) (lf 990889780730806308) (lf 1140973575)) (node (lf 12282388627) (lf 864783497901375516) (lf 12282388627) (lf 12282388627)) (node (lf 5704818709) (lf 122604674252808) (lf 5704818709) (lf 5704818709)) (node (lf 8121032761) (lf 122610311331932) (lf 8121032761) (lf 8121032761))) (node (node (lf 10537312403) (lf 1116999922186387510) (lf 990885382684278826) (lf 10537312403)) (node (lf 67624059232299) (lf 1135007172930797622) (lf 67624059232299) (lf 67624059232299)) (node (lf 8389369947) (lf 105014769303588) (lf 8389369947) (lf 8389369947)) (node (lf 1958079) (lf 7748461248061741924360) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615939724) (lf 864783497096069136) (lf 7785513008) (lf 8117414157133615939724)) (node (lf 1153027620231119008) (lf 9298122879135705120814) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925283) (lf 122608700391472) (lf 1925283) (lf 1925283)) (node (lf 3260715) (lf 8560090967907697573900) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 8117414150532183326740) (lf 11208351879)) (node (lf 127554691580040) (lf 963865983540641816) (lf 107759925035076) (lf 127554691580040)) (node (lf 999912930287337614) (lf 9150593983432754987092) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380159482921353264) (lf 1004423676470984774) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 26939175854089) (lf 123156241842200) (lf 107759924707364) (lf 26939175854089)) (node (lf 12349489300) (lf 9297942725255005323292) (lf 12349489300) (lf 12349489300)) (node (lf 5839151175) (lf 909832137485139980) (lf 5839151175) (lf 5839151175)) (node (lf 16980598971) (lf 7231754255613330292744) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 1116999922857476160) (lf 97861903990832) (lf 14429642899)) (node (lf 35738222026781) (lf 1117005968560816206) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766869) (lf 6375997476) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249018049) (lf 882780301540491272) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826977) (lf 9150368766067990708240) (lf 990889782341763122) (lf 1826977)) (node (lf 12027664488512300269574) (lf 8043708257722201391158) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638241477) (lf 7785406512) (lf 15638241477) (lf 15638241477)) (node (lf 3178809) (lf 882782500563746828) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 76973599457292) (lf 155659)) (node (lf 6510092321) (lf 8043708236831480463376) (lf 945857082321141816) (lf 6510092321)) (node (lf 1663051) (lf 9150548933142830039098) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 1004413779926663224) (lf 15638257833) (lf 15638257833))) (node (node (lf 11342585993) (lf 3375485) (lf 8117513229723985657876) (lf 11342585993)) (node (lf 12617859212) (lf 963875879145439256) (lf 115456506216528) (lf 12617859212)) (node (lf 102158438020455122562727954) (lf 105012487553032) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250681428) (lf 111058459811914) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1204243) (lf 116559508168788) (lf 891803990382477350) (lf 1204243)) (node (lf 100617327796375) (lf 9298086840443081441308) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900407449786155032) (lf 1004400583371014164) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 140754468946140) (lf 882780298319003656) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14698111123) (lf 1117015863829921888) (lf 107757508788272) (lf 14698111123)) (node (lf 16980123837) (lf 8264961095818015064110) (lf 16980123837) (lf 16980123837)) (node (lf 1827031) (lf 1004410480183771174) (lf 1827031) (lf 1827031)) (node (lf 3490065) (lf 666609713886167052) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597587) (lf 3539279) (lf 7453250299084138692628) (lf 1597587)) (node (lf 160531180961796) (lf 9298275985030361579536) (lf 7453376421863937851452) (lf 160531180961796)) (node (lf 5436432397) (lf 9150548936441364922432) (lf 5436432397) (lf 5436432397)) (node (lf 8389501035) (lf 1004411581708681284) (lf 8389501035) (lf 8389501035))) (node (node (lf 15944059559947) (lf 783715955024183312) (lf 103358119936036) (lf 15944059559947)) (node (lf 1071961176664227982) (lf 1008923970718318616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820755) (lf 74773166686216) (lf 6241820755) (lf 6241820755)) (node (lf 16577781975) (lf 1044950575089516626) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 963865988708352046) (lf 909818389563260966) (lf 14161436819)) (node (lf 12416639145) (lf 864786797241565230) (lf 12416639145) (lf 12416639145)) (node (lf 8191345281055680184474) (lf 1004418175557320724) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 990866690986606600) (lf 2105591) (lf 2105591))) (node (node (lf 121508719730843) (lf 756690508969115664) (lf 111058459639856) (lf 121508719730843)) (node (lf 35738222010417) (lf 7822347324439237607470) (lf 35738222010417) (lf 35738222010417)) (node (lf 106994141370981130044981282) (lf 105014769352746) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 828739301008605196) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 7305739396888977145876) (lf 10000375941)) (node (lf 127005875364007) (lf 113260972589080) (lf 909834884116725828) (lf 127005875364007)) (node (lf 7315628045) (lf 8265123242996786741326) (lf 7315628045) (lf 7315628045)) (node (lf 16040714415) (lf 122608700719172) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956875) (lf 107214061027352) (lf 1044936275599491108) (lf 9731956875)) (node (lf 16308920467) (lf 981877088213221404) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 860278797688422412) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315186360) (lf 127550597431391) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 117108525670533) (lf 963877535123947578) (lf 882798990822244394) (lf 117108525670533)) (node (lf 94905178124558541550665754) (lf 1116994973444538426) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 122607492284452) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056893) (lf 7231970428395444469768) (lf 1056893) (lf 1056893))) (node (node (lf 270351) (lf 981877087407915024) (lf 882803388868755506) (lf 270351)) (node (lf 680003) (lf 9150593962542034059310) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 111063492804656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457327) (lf 828739302619283468) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 7453367392674450538516) (lf 13356032135)) (node (lf 10994736874783047434250) (lf 1135002771930857496) (lf 1044943972181082182) (lf 10994736874783047434250)) (node (lf 6510223439) (lf 9150566962934502342742) (lf 6510223439) (lf 6510223439)) (node (lf 7986913395) (lf 108864469893190) (lf 7986913395) (lf 7986913395))) (node (node (lf 44533509398541) (lf 136352529055768) (lf 945866977925742628) (lf 44533509398541)) (node (lf 31339772796967) (lf 7084387479601361141788) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 122604942393356) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 8559919828922833928200) (lf 16846250171) (lf 16846250171))) (node (node (lf 963870385950048390) (lf 981897979403911246) (lf 97864319909936) (lf 963870385950048390)) (node (lf 1423205656064114716) (lf 1008922876038611028) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 123709890928797) (lf 122609640030244) (lf 123709890928797) (lf 123709890928797)) (node (lf 3187075) (lf 909801898767892488) (lf 3187075) (lf 3187075))) (node (node (lf 1826971) (lf 9150404794865009737744) (lf 7231970454783723536440) (lf 1826971)) (node (lf 15503843527) (lf 9150539923744552026166) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 891817741525762098) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 909804095912099852) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 882786895388770324) (lf 1138821)) (node (lf 12953329809) (lf 7896161305839299887120) (lf 101162855039032) (lf 12953329809)) (node (lf 99740291233317385788735498) (lf 7822347334334842257472) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016041) (lf 1004418177973239864) (lf 16712016041) (lf 16712016041))) (node (node (lf 5033271307) (lf 3506557) (lf 1044916484659019796) (lf 5033271307)) (node (lf 26941189349391) (lf 1135012667535654936) (lf 127550597431376) (lf 26941189349391)) (node (lf 133605361361107) (lf 860280996443275272) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023543) (lf 122609640030288) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 136350717468792) (lf 801731998506172454) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 9150539909450900865052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 882786897200971796) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104999932092) (lf 747672308155727880) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 8043618171440365453450) (lf 92368640606224) (lf 107759387836464) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 7822257252446690033710) (lf 16980091037) (lf 16980091037)) (node (lf 106390194929471084095471648) (lf 105014501179430) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3277077) (lf 7453151215494289850380) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3293523) (lf 846758097833033748) (lf 1409359877)) (node (lf 1315106069256880132) (lf 837755296490422296) (lf 990895278289190972) (lf 1315106069256880132)) (node (lf 7315628107) (lf 9150593972437638709312) (lf 7315628107) (lf 7315628107)) (node (lf 1024109) (lf 107764957970500) (lf 1024109) (lf 1024109))) (node (node (lf 9731940491) (lf 864780748316999696) (lf 5369102372) (lf 9731940491)) (node (lf 3288719377) (lf 1117012562409111576) (lf 3288719377) (lf 3288719377)) (node (lf 51132995625029) (lf 990896930509520904) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 122609640243282) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496389) (lf 1008913530592428078) (lf 91266713518118) (lf 15944596496389)) (node (lf 12953526441) (lf 1116988376374771758) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 1044916484390510612) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 7231925392399170682888) (lf 2056439) (lf 2056439))) (node (node (lf 121508719763613) (lf 7084252365015470014480) (lf 7248412720) (lf 121508719763613)) (node (lf 96718788228421268288176160) (lf 9298086850338686091310) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876163) (lf 909832139498405930) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 76971183046668) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3514795) (lf 8117396136133673811988) (lf 1105927)) (node (lf 8486322021408760414342) (lf 123156577386520) (lf 107759387934788) (lf 8486322021408760414342)) (node (lf 1695823) (lf 9298167932724164952142) (lf 1695823) (lf 1695823)) (node (lf 7315726417) (lf 909835989198389318) (lf 7315726417) (lf 7315726417))) (node (node (lf 11745222795) (lf 107215269134360) (lf 103359462211620) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 6862972507520915324956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330671253) (lf 860285394758287372) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200363192) (lf 12818743404) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1237015) (lf 927848738507571264) (lf 990885382684540970) (lf 1237015)) (node (lf 102816351084699) (lf 963875884648546368) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057693) (lf 122608163455012) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034753) (lf 8117414143935113560072) (lf 8658034753) (lf 8658034753))) (node (node (lf 188431) (lf 6715398548333900709904) (lf 7748524321546269409330) (lf 188431)) (node (lf 1728707) (lf 7822257256844736544822) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 115461539381296) (lf 7047258181) (lf 7047258181)) (node (lf 3227955) (lf 828739305035202572) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 8560172037099036901396) (lf 9739988966106397196292)) (node (lf 11745452171) (lf 981884780365135896) (lf 1044943972449714246) (lf 11745452171)) (node (lf 53331750412305) (lf 9298276023513268551766) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 111057050402890) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429028706310520840) (lf 878301993364799516) (lf 120952453726244) (lf 82209907429028706310520840)) (node (lf 65424767508519) (lf 8264979100320919928860) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510272597) (lf 1044940126306500620) (lf 6510272597) (lf 6510272597)) (node (lf 68727732084845) (lf 666607514862911496) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3825410069) (lf 1135020366734786638) (lf 101160438923312) (lf 3825410069)) (node (lf 106115557187741) (lf 1008923975550238806) (lf 106115557187741) (lf 106115557187741)) (node (lf 1008927827197329564) (lf 7248535588) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293443) (lf 74774039101448) (lf 3293443) (lf 3293443))) (node (node (lf 1826959) (lf 7822257235954015617040) (lf 846777892800528440) (lf 1826959)) (node (lf 127008023109831) (lf 7822284280641524072506) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 945860937054306354) (lf 15638257863) (lf 15638257863)) (node (lf 3522875) (lf 909804098328018956) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 81371645378580) (lf 1138823)) (node (lf 1335331) (lf 8043744265628499492880) (lf 990893080339775544) (lf 1335331)) (node (lf 1053962173398212802) (lf 9150512907644345892928) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742763) (lf 105015709368376) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476770955) (lf 3408255) (lf 828753594659684388) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 1008919572671741976) (lf 1044950569519480914) (lf 91277957943850287122169870)) (node (lf 120410953375891) (lf 860288693024784392) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986798647) (lf 127556167467088) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 837765192095219747) (lf 846767994779959334) (lf 10134659219)) (node (lf 35737953558553) (lf 9150548916650155622428) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825607806998102042) (lf 909832138022010900) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1056863) (lf 801715503818473480) (lf 1056863) (lf 1056863))) (node (node (lf 85835946946058649289785356) (lf 864770297587499024) (lf 990900775847247920) (lf 85835946946058649289785356)) (node (lf 516155) (lf 9297996778346138517550) (lf 516155) (lf 516155)) (node (lf 1153045214564941984) (lf 990896932522786854) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391773) (lf 76969035464716) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 990873288056373268) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 981870486713761816) (lf 990895279363031100) (lf 10847144907794593103878)) (node (lf 7315529797) (lf 8043735292514105196622) (lf 7315529797) (lf 7315529797)) (node (lf 909391) (lf 945863680263340100) (lf 909391) (lf 909391))) (node (node (lf 10537246853) (lf 954870333050617872) (lf 7248150564) (lf 10537246853)) (node (lf 63225878470707) (lf 1135043453861691416) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241820741) (lf 74774039224328) (lf 6241820741) (lf 6241820741)) (node (lf 70926621122617) (lf 1044956072647655516) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10182981046451145187346) (lf 878307492667850806) (lf 1044926380263669798) (lf 10182981046451145187346)) (node (lf 1116998273120780456) (lf 927841590071377974) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 53332555816989) (lf 81371645861908) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023663) (lf 801715508247674888) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730829) (lf 9150287701274697891856) (lf 120953527566384) (lf 121508719730829)) (node (lf 869299194305118368) (lf 9150539919346505515054) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892547) (lf 105015708942384) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 76973062094860) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3228003) (lf 7231970434992514236436) (lf 9597689991)) (node (lf 128104447402121) (lf 837765192095219736) (lf 945863681672626244) (lf 128104447402121)) (node (lf 100949364644900102929432590) (lf 9150548947436481200212) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8657707057) (lf 122608834707526) (lf 8657707057) (lf 8657707057))) (node (node (lf 13892968591) (lf 116561319460888) (lf 909834881834975268) (lf 13892968591)) (node (lf 12685090965) (lf 7895990175650529263644) (lf 12685090965) (lf 12685090965)) (node (lf 117112082825364) (lf 1004410478438940684) (lf 117112082825364) (lf 117112082825364)) (node (lf 8255135803) (lf 630578717038575624) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 981891934036115520) (lf 93466273873962) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 1135012670488936512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369885) (lf 122608834625572) (lf 8389369885) (lf 8389369885)) (node (lf 17249050873) (lf 882780299124572168) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319067) (lf 7822203192758487072784) (lf 945853783786258482) (lf 1319067)) (node (lf 14295801989) (lf 7822284278442500816950) (lf 14295801989) (lf 14295801989)) (node (lf 7315693605) (lf 127550328922160) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 7748515293456293724172) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188963496839159814) (lf 3195253) (lf 891794097865015316) (lf 1188963496839159814)) (node (lf 15771984011) (lf 864793387331960856) (lf 1044946171204337738) (lf 15771984011)) (node (lf 663569) (lf 9298276029010826690656) (lf 663569) (lf 663569)) (node (lf 16309182643) (lf 990902981514461258) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724190736521) (lf 963877533110681628) (lf 115455969345572) (lf 79724190736521)) (node (lf 93694038668630720082395158) (lf 8265006121918684200988) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510272537) (lf 122604942622732) (lf 6510272537) (lf 6510272537)) (node (lf 68727329366077) (lf 666607517010395144) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 1117009268907638868) (lf 101162317971504) (lf 3959660571)) (node (lf 16980091067) (lf 1117012565630582874) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232471708) (lf 860280998456541222) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3178761) (lf 945830696323792904) (lf 3178761) (lf 3178761))) (node (node (lf 2214830097) (lf 7822284257551779889168) (lf 8117450199120411656248) (lf 2214830097)) (node (lf 15637995657) (lf 9298023806540972556346) (lf 15637995657) (lf 15637995657)) (node (lf 16577781959) (lf 105015306715186) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 76973062357004) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 990868891083964428) (lf 286725)) (node (lf 6509830169) (lf 9298023783451228373008) (lf 891813888537444408) (lf 6509830169)) (node (lf 127556637982856) (lf 8265096210403906191418) (lf 127556637982856) (lf 127556637982856)) (node (lf 1621361843598311524) (lf 891817741928415288) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 92918464454789) (lf 3449251) (lf 1044916484390387732) (lf 92918464454789)) (node (lf 1540266) (lf 1135009369000722456) (lf 990907372917112912) (lf 1540266)) (node (lf 102158438020456222141603906) (lf 1004379691844468744) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867093) (lf 111057922941002) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87970662170764) (lf 105564391079971) (lf 7231889380094826070054) (lf 87970662170764)) (node (lf 135802102669491) (lf 8043708243428550230044) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120967193) (lf 860280997248581652) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792889672121417788) (lf 74770012209160) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 1117010368419266646) (lf 103361341259824) (lf 12550643867)) (node (lf 12953559197) (lf 6863008546213539004462) (lf 12953559197) (lf 12953559197)) (node (lf 778319) (lf 1004403883113906214) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 1044909888126124040) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335435) (lf 3408207) (lf 7748380189865518874644) (lf 1335435)) (node (lf 1368227) (lf 9298140877041540218896) (lf 8117450201319434911804) (lf 1368227)) (node (lf 5436432453) (lf 9298113881832055013440) (lf 5436432453) (lf 5436432453)) (node (lf 16846250155) (lf 882810542942093372) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 95668450910254) (lf 93465736462372) (lf 13624500363)) (node (lf 855780147877691534) (lf 1117009263874179096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 1004411577682149384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130743) (lf 7785406544) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 864786790463569966) (lf 882796793678037030) (lf 14161207443)) (node (lf 11511308769138242404376) (lf 9298167905236374257692) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 121510733373595) (lf 122605479264276) (lf 121510733373595) (lf 121510733373595)) (node (lf 909407) (lf 909801896485978120) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736230924) (lf 1008885487810838544) (lf 990902974870536240) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 8265006131814288850990) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 122606687453222) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 1044912086343516172) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 801722102901522452) (lf 9463472261)) (node (lf 100616656707719) (lf 100066832859160) (lf 7748542345840383574084) (lf 100616656707719)) (node (lf 7315628101) (lf 8265105228598277226574) (lf 7315628101) (lf 7315628101)) (node (lf 16040943791) (lf 1044942872669577284) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 11275624472) (lf 97864319909924) (lf 3154255887)) (node (lf 16308953267) (lf 927833892684677148) (lf 16308953267) (lf 16308953267)) (node (lf 7852433429) (lf 860268902083624972) (lf 7852433429) (lf 7852433429)) (node (lf 136905775456441) (lf 120959097798748) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117108525670547) (lf 864793393975787578) (lf 93465736511530) (lf 117108525670547)) (node (lf 32439015923739) (lf 864793394311331898) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869853) (lf 4228251684) (lf 6241869853) (lf 6241869853)) (node (lf 9445859000902036996286) (lf 8117396129536604045320) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414155484147122316) (lf 927833891879370768) (lf 828760193340211250) (lf 8117414155484147122316)) (node (lf 565315) (lf 8265123225404600696878) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 108864469516336) (lf 1990851) (lf 1990851)) (node (lf 3309867) (lf 7231952416195958210572) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355835527) (lf 3260777) (lf 8560136008302017871892) (lf 13355835527)) (node (lf 1044936279962468488) (lf 981880382318559256) (lf 909835981749305414) (lf 1044936279962468488)) (node (lf 1071978770998050958) (lf 9298167936022699835476) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380159482652917808) (lf 1044943978019749958) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 44531361898505) (lf 123158389325848) (lf 909835981346619428) (lf 44531361898505)) (node (lf 12617924756) (lf 7084369465202851627036) (lf 12617924756) (lf 12617924756)) (node (lf 5839151127) (lf 909804096918732812) (lf 5839151127) (lf 5839151127)) (node (lf 16846315739) (lf 7305541231908302716936) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 1135012667535679552) (lf 990889780730806320) (lf 12282159239)) (node (lf 68723839311931) (lf 1135020367070330958) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733455517) (lf 14965932068) (lf 121510733455517) (lf 121510733455517)) (node (lf 17248821441) (lf 891787498379329544) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269911) (lf 9297942718657935556624) (lf 1044932977333436466) (lf 1269911)) (node (lf 12027736546106338197510) (lf 9150512902146787754038) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15571132612) (lf 1004403883919212594) (lf 15571132612) (lf 15571132612)) (node (lf 3211577) (lf 891789697402585100) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 286739) (lf 3260741) (lf 81367081975828) (lf 286739)) (node (lf 10805813393) (lf 8265069165716397735952) (lf 990893079265935416) (lf 10805813393)) (node (lf 6107553867) (lf 9150593969139103825978) (lf 6107553867) (lf 6107553867)) (node (lf 16712016101) (lf 105015709139000) (lf 16712016101) (lf 16712016101))) (node (node (lf 756683911430455428) (lf 3391869) (lf 945837293393559572) (lf 756683911430455428)) (node (lf 1540236) (lf 981890277923356696) (lf 1044956066809086032) (lf 1540236)) (node (lf 120410953392339) (lf 122604673597448) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724918087124272316500) (lf 122609103437898) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1543675923) (lf 117659019796566) (lf 91264834207782) (lf 1543675923)) (node (lf 135801968418983) (lf 7896161312436369653788) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549304248285167640) (lf 860288693830090772) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 140754468946108) (lf 909801896485879816) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 12550627467) (lf 1117015865977405536) (lf 945863679390810160) (lf 12550627467)) (node (lf 139101174472861) (lf 9150404811357684154414) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827023) (lf 1004411579695415334) (lf 1827023) (lf 1827023)) (node (lf 3522833) (lf 6789068428839538032652) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7158066364012550996100) (lf 3162451) (lf 765693305882492948) (lf 7158066364012550996100)) (node (lf 160535408844834) (lf 92369445945368) (lf 891816085681651772) (lf 160535408844834)) (node (lf 6241738821) (lf 9298122889031309770816) (lf 6241738821) (lf 6241738821)) (node (lf 893035) (lf 909834889686761540) (lf 893035) (lf 893035))) (node (node (lf 1946263563) (lf 878297594512916496) (lf 107756703318052) (lf 1946263563)) (node (lf 8781505959233624260750) (lf 1117010363385823256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933445) (lf 945860934235734024) (lf 5704933445) (lf 5704933445)) (node (lf 16577781943) (lf 1044950569250971730) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 963877534318641198) (lf 909818391442309158) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 954858789789138990) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 990896931314827284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 1044909887320358920) (lf 2105583) (lf 2105583))) (node (node (lf 88521223348365) (lf 6420169578360718196752) (lf 115454224498736) (lf 88521223348365)) (node (lf 96716463925156082222497824) (lf 8043708253324154880046) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892581) (lf 860285396771553322) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 882782497342357516) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 7453313349478921994260) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 116559507521560) (lf 909834884653596740) (lf 6715398561535624495238)) (node (lf 12249052440094292082700) (lf 9150566958536455831630) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1076488969238724782) (lf 107764958265412) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9731956871) (lf 107214597963800) (lf 101162317971492) (lf 9731956871)) (node (lf 102816619585683) (lf 1008898685977493532) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330785989) (lf 1004393985764278284) (lf 121510330785989) (lf 121510330785989)) (node (lf 140754200477880) (lf 127558314983528) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14295474325) (lf 1008908582051905594) (lf 909820588586516522) (lf 14295474325)) (node (lf 94905178124558541550600218) (lf 1135009371954053178) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767837) (lf 105015708942372) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067553) (lf 7453331357280361742344) (lf 8658067553) (lf 8658067553))) (node (node (lf 778273) (lf 1008898685172187152) (lf 882803390747803698) (lf 778273)) (node (lf 1614019) (lf 9298167915131978907694) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 5369225264) (lf 1876069) (lf 1876069)) (node (lf 3506479) (lf 7748461250260765179916) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 882786896194338836) (lf 7305658333200028598407)) (node (lf 10994736881380117200906) (lf 837769590141796376) (lf 108858899562566) (lf 10994736881380117200906)) (node (lf 663631) (lf 9298140915524447191126) (lf 663631) (lf 663631)) (node (lf 7852679251) (lf 108859436556358) (lf 7852679251) (lf 7852679251))) (node (node (lf 26940249612297) (lf 92369916755996) (lf 111057922768932) (lf 26940249612297)) (node (lf 31339772796951) (lf 7600896313666168111132) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951382) (lf 945860934504169484) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 630578721870413832) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759301641) (lf 1008919577168183374) (lf 882806686598234160) (lf 31337759301641)) (node (lf 1423205656265465884) (lf 1117009267095699540) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 139103322218653) (lf 120959097602084) (lf 139103322218653) (lf 139103322218653)) (node (lf 3219847) (lf 945830694042075144) (lf 3219847) (lf 3219847))) (node (node (lf 1237135) (lf 9297978747454954586128) (lf 846777890384609336) (lf 1237135)) (node (lf 13893165191) (lf 9150593966940080570422) (lf 13893165191) (lf 13893165191)) (node (lf 6912794663) (lf 1004411580500721714) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 8117477196528920117260) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 909808493555646484) (lf 1204357)) (node (lf 15100813457) (lf 8265096187314162008080) (lf 8117513249515194957880) (lf 15100813457)) (node (lf 129207314800843) (lf 7896134310629814681664) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117020816129425576) (lf 990896933730746424) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5033517067) (lf 3539325) (lf 1044916485195890708) (lf 5033517067)) (node (lf 26941189316623) (lf 954876376337989656) (lf 127551134302288) (lf 26941189316623)) (node (lf 120410819158163) (lf 105012487651336) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147479) (lf 120959097602128) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570224147) (lf 136352529449080) (lf 7231952430489609371686) (lf 5570224147)) (node (lf 9076653869361651826838) (lf 9298113862040845713436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104575551798932480008470554) (lf 1004410478975811604) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 140754468700348) (lf 6936723444023752441864) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1286173) (lf 783705503086870544) (lf 107759924707376) (lf 1286173)) (node (lf 16980091037) (lf 7896044228741662457902) (lf 16980091037) (lf 16980091037)) (node (lf 141302345474209) (lf 122606687223846) (lf 141302345474209) (lf 141302345474209)) (node (lf 3293461) (lf 666609716033650700) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3342675) (lf 882786895388868628) (lf 2483101701)) (node (lf 1368103) (lf 864776894657298456) (lf 1044938474622943292) (lf 1368103)) (node (lf 6241738765) (lf 9298167925027583557696) (lf 6241738765) (lf 6241738765)) (node (lf 1957999) (lf 107758515519556) (lf 1957999) (lf 1957999))) (node (node (lf 10537246859) (lf 878307490117713936) (lf 115454224236580) (lf 10537246859)) (node (lf 4362477585) (lf 1135026961187029016) (lf 4362477585) (lf 4362477585)) (node (lf 64327135158341) (lf 1044940126038065160) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147497) (lf 115461539659858) (lf 8121147497) (lf 8121147497))) (node (node (lf 46731190542357) (lf 1116988376039227438) (lf 91267250389030) (lf 46731190542357)) (node (lf 16711688377) (lf 1135002774884286510) (lf 16711688377) (lf 16711688377)) (node (lf 53332555817045) (lf 105013293449236) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056431) (lf 801715505831755784) (lf 2056431) (lf 2056431))) (node (node (lf 103914386137229) (lf 7822122127965194256400) (lf 7785283632) (lf 103914386137229)) (node (lf 96718788228421268019740704) (lf 7896161322331974303790) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876131) (lf 990896932791222314) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 945832893065068556) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 8560117993903508357140) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 136350717116440) (lf 107759924805700) (lf 8486322024707295297670)) (node (lf 44535523139655) (lf 9298276019115222040654) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315726385) (lf 1004413780866187334) (lf 7315726385) (lf 7315726385))) (node (node (lf 13892706443) (lf 113262784528408) (lf 990895278289027108) (lf 13892706443)) (node (lf 12685090995) (lf 7084333436405832597532) (lf 12685090995) (lf 12685090995)) (node (lf 120960574963908) (lf 860288693293219852) (lf 120960574963908) (lf 120960574963908)) (node (lf 2056315) (lf 7785513055) (lf 2056315) (lf 2056315))) (node (node (lf 1677910035) (lf 954870336271843392) (lf 1044928579018293290) (lf 1677910035)) (node (lf 138001260109995) (lf 981890283158061120) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369941) (lf 107764957872164) (lf 8389369941) (lf 8389369941)) (node (lf 1056865) (lf 846751503984590856) (lf 1056865) (lf 1056865))) (node (node (lf 778263) (lf 6862972500923845558288) (lf 891810590539431986) (lf 778263)) (node (lf 1613893) (lf 8043618185729653817398) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 120959097602096) (lf 7047258149) (lf 7047258149)) (node (lf 3277107) (lf 8560136003903971360780) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9739988966106397196292) (lf 3506545) (lf 882786898073387028) (lf 9739988966106397196292)) (node (lf 15772016811) (lf 1008906378532012056) (lf 108859436662854) (lf 15772016811)) (node (lf 5436465169) (lf 9150593986731289870426) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 122609103142986) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429036952849072140) (lf 864780749122306076) (lf 127550328799268) (lf 82209907429036952849072140)) (node (lf 65424767508503) (lf 9150422815860589019164) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120885333) (lf 1044957718492545036) (lf 8120885333) (lf 8120885333)) (node (lf 68727732019261) (lf 6789068426640514777096) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 2214797321) (lf 963886881576763476) (lf 945857082320945200) (lf 2214797321)) (node (lf 139101174472891) (lf 1117010366607327318) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976811344028) (lf 14966161444) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3326211) (lf 74774575972360) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627507527822) (lf 9150422809263519252496) (lf 7453367412465659838520) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 7896071256936496496698) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 1004418177570586674) (lf 15638257831) (lf 15638257831)) (node (lf 3277117) (lf 945832893065330700) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 747678905225494548) (lf 1204359)) (node (lf 303139) (lf 8265105194513416765456) (lf 990893080876646456) (lf 303139)) (node (lf 981897982089117834) (lf 9298086860234290741312) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7181262891) (lf 101162318291000) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3441023) (lf 882796790993436708) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 1117005965339246616) (lf 115456506429522) (lf 91277957943850287122137102)) (node (lf 133605092909203) (lf 1004403881100640264) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 127550328922192) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 837765199141748782) (lf 846767996659007526) (lf 10403094675)) (node (lf 66524816023607) (lf 8265123215508996046876) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439179) (lf 909808494965243924) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 828737101985349640) (lf 1007735) (lf 1007735))) (node (node (lf 85837127537679366701088780) (lf 927820693310210064) (lf 1044943972181000240) (lf 85837127537679366701088780)) (node (lf 516151) (lf 7600923345159537033262) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 1004423674323501094) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490077) (lf 828739301008506892) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3293529) (lf 1044916484390125588) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 1008892084880637976) (lf 1044938474891575356) (lf 10847144912192639614982)) (node (lf 5436383245) (lf 8265096221399022469198) (lf 5436383245) (lf 5436383245)) (node (lf 909359) (lf 1004418178778546244) (lf 909359) (lf 909359))) (node (node (lf 702640716170477700) (lf 963877532305375248) (lf 7785021476) (lf 702640716170477700)) (node (lf 11289920813158002606098) (lf 783718704608559132) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7852499029) (lf 122604674187272) (lf 7852499029) (lf 7852499029)) (node (lf 8121131113) (lf 120953527566399) (lf 8121131113) (lf 8121131113))) (node (node (lf 10182981044251920580612) (lf 927841589735833654) (lf 882798990016774186) (lf 10182981044251920580612)) (node (lf 1531963) (lf 954863187835650102) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 122605479559188) (lf 6241869909) (lf 6241869909)) (node (lf 2023647) (lf 7231952413996934955016) (lf 2023647) (lf 2023647))) (node (node (lf 6936696433977169445004) (lf 783718703803252752) (lf 120954064437296) (lf 6936696433977169445004)) (node (lf 1153027620231151800) (lf 9298113871936450363438) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 105015977410608) (lf 1892515) (lf 1892515)) (node (lf 3162411) (lf 76973598965772) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 7305757411287486660628) (lf 10134560903)) (node (lf 128105521160329) (lf 864786790262095896) (lf 990899677409542212) (lf 128105521160329)) (node (lf 131405532717255) (lf 9298122900026426048596) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380159482921549904) (lf 945864786217418822) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 7600842263877932630150) (lf 117658683621400) (lf 107757508788260) (lf 7600842263877932630150)) (node (lf 103366442500244) (lf 8043564128240474112028) (lf 103366442500244) (lf 103366442500244)) (node (lf 990909030104334484) (lf 891817738975625228) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980599027) (lf 6124949611188743929864) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175955) (lf 1008911880586788928) (lf 828760191729549360) (lf 3691175955)) (node (lf 9224227824150619963546) (lf 954876381975183438) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890978005) (lf 111063492804644) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249050849) (lf 7748515291257270468616) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319063) (lf 7895990169053459496976) (lf 990889780731052082) (lf 1319063)) (node (lf 1026937276495052932) (lf 8043645207327418089526) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564549) (lf 12818677808) (lf 7852564549) (lf 7852564549)) (node (lf 3473719) (lf 8117450174931155845132) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1188963496839159812) (lf 3277173) (lf 909808493958610964) (lf 1188963496839159812)) (node (lf 129205167055019) (lf 927843783054671896) (lf 111057922818122) (lf 129205167055019)) (node (lf 6510223377) (lf 14965792804) (lf 6510223377) (lf 6510223377)) (node (lf 1126035163082014898) (lf 990902975072010314) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 88520417976457) (lf 1008913529384468508) (lf 115456506216484) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 9150449837458353291292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120885273) (lf 76973599350796) (lf 8120885273) (lf 8120885273)) (node (lf 68727329235005) (lf 7748299118475156291592) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 981902379597906006) (lf 101162854842416) (lf 6107144219)) (node (lf 12685107357) (lf 1135026964140097626) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 105014500917286) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 8560280116893024223240) (lf 3211529) (lf 3211529))) (node (node (lf 4362346525) (lf 7896071233846752313360) (lf 8560172056890246201400) (lf 4362346525)) (node (lf 15637979273) (lf 7896134307331279798330) (lf 15637979273) (lf 15637979273)) (node (lf 16577781927) (lf 105015306780722) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 76973599227916) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p34815 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6829e6c20110ae06843d0c8090f414f2e0c086dd090614621adc6e506b52cee282850109ee2ab2523cb3b14960c7c5234b3b86460c8459d53c98bee185a9e3c0610092023a7fac43108963fd29e2d079096649729e1c3c7008604fc3dd83d8894b19f425253b5a76a295a9e0c3d5079e137289cc185016e06fa894c58d0d5a0fc42785029a05244e425c9128a377465c82184b92375129609684a4a77f15642a58b24a77b02c44d453bb95260d9454253b987a618a42e653b78b7a008c12a435d874a0d723e4c61d012616b413688610ff61f229dacb5b063a2d0a9d9c123094d4ec600d8023011d4ebe00f808ea75b018412a53ab8bfe17ec3a353a984e60d6a15fc225057d4e9e15a8ba8a74b0f5409184a4a7471b941ae53a187aa12929cfc5eb00b2181c03d886990d21e0e4248782a73b089c2fb8250a737031c14f435f874a0d7a9ccc3a50dca0d7a9cbc20f0176041a156c3a905594e561d1821107794e4e2ea8606a7230aa49c7c64b0c8e17329c5c4e50a1d0f163b383c4a7134e249c58fdf0862401a9c5d389271610bc7f1538d8baa0f629c5c43527133fcc7f784471fb14e1e9c38f1f01d63eb29c3c0ed01e23b8a961d03302e63c7a442c7350e561b4a42ec4370866497a429c223012e09ba408c84910211f2e08a804109764be43e1d2f3027d1e5e42487968f77204c3ccc7fb0f311e763ad836503fe06041ce884b109a214c44d889110aa1fb43ce88052622068495382b902620c6c171478b8c024b0a233c58901a6119a19fc3a30ece08641e0415f88fe082c3ab85810c7e0e84063833f1096214444d88750f461f2c44c878b10e64e0c14f80f701f21994333826b0bda015c04980330c3a174413787c70f862124442877510ba1eec00885ad047e057c34d81db0e5205ec36b835ea70b1d9c10c83c2a70718fc1d082b5018e0a729c0c74d0db218d42a287070cca223c4488870a6ff0344083537d871e4dee3b083c2a6f31d441d953778b021d5c23f8594a6eb08541e14717817602dc38b8065005d4dce2ec9371806e08c29b7c7bf0f594db69a2875d0e8d4dae10b93408b431d9c2d0536982f205cc82553678d8e1b243a3536582e6131c09f47d3812e09b2085c8890fa5041608581e102094d8e0b990368b43162410c85a0a6c3034c081535fa6be17842ee9264a6bf438c2ec90e4a6bb4d7492a85df25314d762ec85db24ad4d6e09684a885ff0e7c17f53598efe2032989c39b26254d5e1e8806701ba0fda9aac30525850b4601792c705a20c529a9c09f083d4d460c48185083d4d3e44d87caa69b078c0f98102a69716042ca819f269321349a3c8910f39207e40f8824a68b1b8436f85cca68708549a0c0d102114cfe310864e84a7089c129533d813e1082961c22725854cee8da843123494cae99d92552656491299dd33b086610c47fe533ba4fe112c7f653398c4a108420e80270dce173299bcf5d1eea10c47b4533587460f12999c1d101ed4cc637185690e254cbe1e882150212019c06983f6a65b05fc28d532b887210c47ed52e58b1e03749725329813e108a993c6e7092a14ba992c569072e1c52991cf5d1eea112c7755321a64249542248ffca643111c2268fdaa63f3fe4948844b24a14c760688104a637160410693130b2a4c66402931790aa214a98ac21502114c4e10683b6a6231b740c0834c839316242b6859c838f071c0ee81c8a61f17bc02d83e8a61b08c4985c07926131ebc3bfc88b0efd4c1e10b876725d91b5628986f30af508ce10f87ad04651b4636a872d0da14c1637d84cb0d214c0e10f803d04694c0637e86908ee71dcc43f8690a5ff1ac40b58314a5fb171c2d983dea5f712ec08a8140a5f3178411a52f78d6205ac27752f582824bce3d8879590da1e52978c1e103be0ab439e8316a5df1b8c29752ed8b121682974c3d325d14bae2fb825b061201a412a52e98c52029c21052df8dda0d6a003c007000a4b7a973c11f023a07da957c7d3111221ea073c0e501ce4aba972c64d08cd4b8e1d482aaa5c3163c326846aa55f00dc85a4717835206bc05b81f7023a4aba38ac7150e561c5a957c227017e00bc0d481af255d4b7e33882be90df163c233481b9092206a40fc89b10dd2056444881e8edb1db440a47bf91121efa96ec435232120ce3b98832a5b717ac1f348658c0e1dbe3b78864a5b3181c2d386888faf1dcc3eb48178ede205a96bc6bf0c0d4b5601b80331f491ee644587b8854f0ea415347c18f72222c3e047b791121eda969c7b711121f923eac7d5110a1f0a968c5ed0c0d4b3e07d92cd90a24b2e43a878aa59305940b4802ea58f059c0b1802e87870e8c1e152c58dc6062429752c380da09523bdc7ed113622321dac39b07691de631f84790eae160c063820b0b2a212c428877b0ef221043c588730a3603dc21c866481030204043802ea5831ccc397827505554afe281850109ea2aba95ec65b0cb2488295dc4471ee14ae60ef81e703894ade0c28189084508c610f8230a56b1ccc395827906bd22be45788b7056a24a291fc2b3056e275a8c2d23f0cb219548c2523fa30e196c91f48af85660adc45752b38e661cc4958c065255f01a40fb52ad85660adc4f252ab809e0f7a954c4af097a423276dd2a91db600cc01b8f8a9db74aa4779803d1db54aa601a803b00823b72953c20d0765) (ReplayFast.packedGroup 6 0x234082544f8dde14caa26c0b9016a00baa25c47f056e501aa24c10b10b20afc34e863b10b5501631e9404a88f013405f5445876a503c07b54418dd25102a21c0cf021151060c582d306c150fe31f82b3287150f6068943b84e64b8aa1cd413286f21e433254358c6a1d342ae817f0db2103c383941b0a3550ce38387a18f42225aa18c0d3021150be0c0851aa85b09ac144542b81a24e5aa14c06104a54fa69f48594a6674ccc0d154278bee094aa12c21325d9508e0c48530a84318f422d410383d2040aa0fc17f0a92507636c851aa8371fec44a541987d61192a0bc3eb08d21c6e39e84f08cd30d3c13592e28cc719a438d8662a82b08042ca541383fe50463ac83b4a81f1e34402540d81a24b8aa05c56f27f150263ad83b4a80f1d6c1da9319a6321652a02c0c908b5500e4398666a80310f47d753ff83464d242ca4879900e21e29fec2170b3d4fee10b92eca7f3084c2cf53f78b2a4fd698b8876a7e720943c353f18c9a4b8a9f7c643053d46ee81391baa7db20cc40753eb8db214629f4c70710fe21329f3d377259a03e21e2c3a307894f9640887a8a7bf1ddc42553cb84224cd29e2c05d00be07da967c47f259e4dda9dac1db10c11e3e07b86650f1e21e29d4c01d011d4e6e2ef93dca7230fac278538d8db2223a9bcc0c901f1192e156864b0c2d4d9606a82a6a697010c9ee533990e619923fac7f510ad4cb638285d90e0d057e1d2815e8e2f013438b42338bbe08ca3e4c2230f911e7629e879c85a30e9c16852d98ba64b623bcc5390ef10aae11382aaa6430ea49c8531f84024d2a986c03726194c6e81393c4a60b00d49b253018bb24c1297cc5e126014bc61cd931aa5b74c8498f52a7874a4f7a2cec5890b3922962c193ca90bb10e442e48a380724e32450c3a12735227e1d493a89137291c9da489187364de23e5c21f0f951f4e30f87d2911f160c996488b83c64bc2444c3c925b521d602092f890ab1784118484987a64ce2423c5d7046108b610f822c876f0e6c1db429d87420a72137c22304dd09c6111827084db088c1364415879610522cac5810b290f8e1e483e287d30f241f44301873e0c0211fc221047d08f6110823c8477088411d429f87420a7a181c39f06050bf61cf82fc86970e741a542a187420a82117c21f045d0b0611282c090130e6c95343b387360eca1d8c39b07610ebe1cd83ae89170f3424543e587920f921f3c3c907cd121e1e6848689130f3424445178b06145a28dc5830a35116e2c3845a8f4720243d148079012201a3fac8090fe91f8e40487e28fa320243e8478f90121e3a0edc85503b51e7e42a879e9057215441547fb90aa211a3c6c8550f1900463fd80108ff31fec3fc47b58ff61ed23c2c7fb0f091dd64248774907f212441f4835909220d2439c87510e520a643a88288f9b21d43e6487f9122223a421c8911085208e44888228fdf22443f7485b9136216a3bbc89b0eed210644d8840904b226c41247ed91361fb23edc89b0fb521b6436887e907b21b441e47f790da1fda3f4c86d0fd120ee445883a8fcf222c3f34859911221623b5c8890ed520be444882e8e532284394489d914a1ca244cc89d0e512186451872890bf227c394485b91321ca22d6c85b0b59216642c85ac8f5721842d647a990be16b20edc7a903b51e9e3d381da8f471eac0ed47778f46076a008c77700211dd63ba80108ee31dc4008476b8ed6004211ac21f0bb208d29f1c05109aa0f7a1a8c39d06a10d361ce834c869f0e741a7451d8b06147228cc5830a3111662c3845888bb161c22e448d879a1232954c4c525510d6e1d2835aa5df162c97743c584320f129d6c22727594aae1e792aaa77308a49dc53a3874a4e8a9d9c3d527654d563009354a6ef082c9bb53138eb64c4a429c61f10a54dfe10a937ea6a30f4c9a8535387a64d4a9adc67d26b54ca61e99328a607177498141c984260722988c39d26214cf61e9933ca61f0f2498752fd809e4bf2993c58b264d4b7e1d292dea58b15a496242a987520aa2157c3a9055d11ae2c7846aa7ab0f4c955452b8b1614aa1efc3cf07bd10961e98424883f0f4c20f441d87a61072232c58f08c9118e2c7846288d3163c2344313874e0c4a18bc3a7062d0c661d3831889430f542504361874a0d821acc3a506b10956113825484a3089c1284257844e095a254c3d50951128e1ea84a2849f089c12744f38b1a13ca278c58d09e113be2c684ee86230e9c1884315874e0c52960c0d525810b5611582d4850308a414043f787a20fda210c3d30841108e1e98422894f0f5425344eb8b1a13aa276c58d09d90efe1d183be87830e8c1e043bd87460ef2299c58b0a6514be2c5852e8a5b162c29645318b1614c295bc3d3256d166e2c4859a8b3316242cc459f8b12167a9dbc3d127a9172e2e593b6a6fb08449be52f78b1a4bda97fc3a725fd4bae11392eaa7c3042403282528557093c12a85fb05551e963d281da910f010c1ec47bb8f760f623eec8870fb94abe95782bea7bf09cc1ac53dd8d1e4f6e1ec8811110140a608993c2a047408c81453d984220f0a9ebc79711014f56036860107ed4f4e11586e50dbe0b5295ac0d901aa00ba1ecc3c707b116762b5859ca24b063c95a50278962131c2619070894b0f542525023a046409c2669124a04712ec25b9022a7a307fc1b293cf82fa)) (q (ReplayFast.packedGroup 6 0xe8c13083391b521c3c33892f90dfa2a542828c38ab3f4f5c09f559d827e4f5c347559b8e1e1bf45ae559988964f8c6c54d91874a0ea430c861b0502029c6c85597827e4bcc42355958bd601641f45593808204fc9798230ab231ccc3a086d2a72717ac9c9558f8ce6046c245558d8e661d04367558b84625626347958790da1ec2ac2c04b07bd560e338868eab031ccc3a086caaaff0e9c1d4957d80c2093aa77c63f29dd55ee1ce86db10b51f6e3ed87fca88b1d6410482b72889515ea2b8230aaf308a411382a8aaef127c27954818cf65202abac6db0e0d55ce16682e4a99700bc95a94caaae301041164779856a1de2ab7c0b103fa068a122d2e3055a09dc12285ccaadb1cb4278556b8e5e4bb2ab4c0cb2909559e01b85e12acb01ecab1d309046155860c986ef0a5d557e3ae86ceaabb1d8c367555b819a033c01755598ada555e3b193f8a81f503c1db555582fa552e36d834ca7330e049cc55498d5e0c62aa0c74f0a761652a9fc38b07854ace39792b30559528e105847529454dfe10a884f8676213a2e5c21501a2172caa492e28d3f15540d145cb842a30349bf951d01a208a404e95412a961a7caaa80b905064e141e183bd0e5a0cac2e5878b2a7e18d463e553f8c6a2aecaab92c92a7d1fc63ee87f0aaaf555c55d55558d3e08549bf95410156547405d828328ce4e141e187492aa9555e278953eaaab2e0c52a8acf169607ecaa7c55d28651a7e10a8c0d01a24dfcaa582a52a8202aca8e869f2a9e080452c874f0aaa18d4a19943b1491554e3da87aaaaa32af4a198a84aa9f0854606869f26fe550405d8a2eaa8b0854a9c54f38bc60f62606c337109f1d9499a469faa9e141caa2874f040e0854068937f013a552c11b9541045202ac05d80b90506519c2a883c3077a1cb419585cb0f163034574847902b6165442787dd06021a7caa18b1c981b154431a874f040e50cc5ec94f302b6213c3ee83010d3e550c606543386d250caaa7c215063654e2aa2c2152a8a0caca9c554da58e00bc1628314aa970ab4aa4c72f2a45551e164835caa8b4dfcaa080d1042a0e141e1872f055a4d0c1d18731008e172c114809d00c200bc095878b0eca1cb4a8e850709fa13ac63a5543a59213c2aa0c215066a54e2a9fc4ff18e554f62a4854318cd54ee190815b0d320c02a9cc38507795486a9092210d864a92a90c6bf0d8a488a607cc0f18fa2c941b49520aa6f13fc2828c5aaa1705f41b486db2a1554d60b584f2aa6714ec52155318db24fa2924d38910ba49242259280825704ac09381f6aa5f15442a98539164554b624784eaaa5715442a98a42aa53123c26e5527829200baa92c5510aa6152c58b5523870a0f0aa90cc5318fa31dca1a8b24aa3f0cd43979334aa3b0e249bd551b830e0dec0df5519842615b42cd55178ac6167aa8ad51508fe11dc6295515945211cc50855138c9a0374234551187f60fe413254db82c2536aa87c7ef0ffd54360468108a9270e0ca495409841a5022a85c7ed069d50be36e942eaa1311f423c8a28a673157431a874d040211e4a36933927d1541e0fe874d0162527a999c1fd0f1a1e7c9995503816207f423d9502aa0b03240fe84752a0751b4a80d2cd01ed05660c38158a9ff09cc1af54fd81b2092c1565497a92e03daa7dc48f09dd53e602b823ea9bf1934a6f54f7854e07bc18c54f58ece167aa79c20108f251b2a78c6d90e0d53be15a8664a9db53340d054eb8aa2157459254e98e6a1aac35893a50a5d539e0b18310a9cb05ac27853e98e9e4fa2a71d2b5055953861ea83d30a59537e06e82aca9bb061c0e154db8d3e0bfaa6cc7a31059535e0c681f6a7e74fcc07c54d583d221baa69c331266a5346396872f2989533e3d081a2a99b1e7c3f9543382fa1b6ca1981a2a67321443909338a99709d497154c983d214c2a63c76f0b59530e12082a9054e1cf4a6154c584820ab4a61c1ef062d519e1b99466a7e303749f854c18eea1f1aa5fc083005d52f6376827b06bd520e1d29482a78b01249e2802ea9774f1404754b983d20422a5bc3ef08c952d69a381a2a96706242b181c4a80f0834a03533ba6764632a58c2170ebe4bb2a37d46f08b552be09b819ea95b210c42654ab8b624ca2a54c3b5294f068ca52c79f1009528e06480f6a943515c1ec549f8c6a1e3aa4ec1e125d9519ea358273078607740f09466a8171cdca1d47d78102060c97381be8ee31d7ca05415984e64e620abc15902ae0afc3eb8770a93709aca32c17d28c906160c18185005d51961b49464a6f708549bd549983120712a4bd2cb0f4d52564218826a927061c9cc54918e5a0c5aa47c183028e070aa46c72d0e6a1c4aa45cfb91f5e10bc7d954898d521d1aa43c40f290b190c22d54838dd20d74a40c6770e8d51fe321829ca8fb181c3b787aea8f71cbc1565469830e51a2a3cd479089210dc8c55479a32210cc8d354778dda0d7aa3ac6e30ac21c4a3c7c0c70c7e1e3aa39c17d06ca068aa38c36b0ea20ed2a37d3f301ed0ac606382b101ed51b62aa874f0b2951ae139872b0e5e0d7c0f4943a82bf0ad40af546984e6519ea1d873706bd519636d834ea8c71d44a30c3b528bf1c1ca2ec87f0ffd19a606081d10cd1516e31d9392a8731d64a1c545983a25112a2bc7b51025515636e840f0a35021e04380b90209514e9638316a8a3) (q (ReplayFast.packedGroup 6 0x1b14654c5d70c0e21ac3da822e815f19042c980951b521cec3a281f303d602bc9f184d30a5e32a2514c4ff0a0e287a429ca21135213f451440af8c82164c04a80ab07520e8c05783ff1a4632ac9a68dd102e603a43d3c99d0566265a057c0af1a450a8639983a70e820e8c66f41998ba61afc9cf40af8c821ccc3a083a9074602bcabf808d04b2374474e8e0f0da605d436292ad152502be32080af196e36a465285eb007632342eb82310f5e1dbc30386bf198102be01d8641095602bc0b98d0b00b201ec3be87810f7e1db43ca8d071a3a0444087814301560e640cc819b016234cc6ca82a1111235c2150c5870196190c6af87a70f9e1f843f9882905420c0ca42871f069a214a6cac1f303c60e9c08089989abf161c06581da9a6707cc0f183a90202265a68ec03b027d341e01d8d069a1736a46ad4d07822601ec3c08795027d33d64cc831f133932a62348e971b1610dc73940af9b520e9c1d48ca904ae01540578173007601ec3bf87af108d02be01d8e6702e602bc03d85a32ac532a62f48ca9015e399a66fc6cb067902be0b98059079200ec255807b0efa1db41f484e51d5a56640578dfa995316ec01d84ab1952337c3d9884699bf016401d8cd58f06331e0b9807a99530e941d38173195237b416a810d2b2d32a608995968ed719c4ad040af843e044c05788470462178476840af8f5a1ecc3b58797015e050204acda9074a1d140f983a707520f7c0098015002e00c4028804b009e093c12b85b90b7617a43068281012a11a42104097906a1eca04ac3a5074e0b540f88741012e32a41e5809519be33546638e671b66356c6f685d70446187c11884f10f5a4e8442c86731cbd33561e583a5074e0b540f88741191a325465b8c99043e187c2eb84f104624e843d68cd5195d337e1e583a5074e0b540f887411a6634046838d0b0bae087c30f84f104624e843d68d2919ab19cc42c4cc780b20e941d382d5198e35146a5822302261dac0b9877d00f5331e02c83a5074e0b5410f8cc70eda1dac1f481150226334627193a11be9331e3d695708b2736a41d2874503e60e9c1d484690b260f7c0098015002e00c4028804b009e093c12b85b90b761834140842105aa025c2168ca99a3a39546da8ca91abe37c41e48223012601640898d892ae1025e67a8cc719be33546728c85199633441e482250226016404b88471b131dd43d945939b520e941d383a91b1236542c98d9d273a17dc12d8257003a007c21085c11a5f0b5417245939b2a1ccc0f18da10b3e34bc21485931b3a36a61d383a91b4b180403682568b2734740f981e307fe32a40848dcd0b2605cc07889a69b4336546c481f103e61ccc0f183a70e820ea426792ed09de4edc6ce939d07fe096c30a81092a2a36843618e13193a382c7038d0f09ca05cc22b8a989b43078c0f981091bc63adc7458e6d198203c427284571415367639981e325da36243a086cb081255fc04682592a2a367436286c31da1367670c86bf1c4534be73e8d9d1a5e36240f981e307fe0fe465a8e630212375c0b9845701e2267a6cecebd0cb6375a6cacd8903e21cec39981e303d61d049f184d30b3e14bc27793b71b1636547558e631cfa139422b8479188d365622084291d09362e1d383a9083a107c2dc801d04ad36263a281f3074e0ea423483ed07de095a320c6411b3a36542208da49b0b007405f4d058f6a08c2320c6411b16365421e8da48c8336543208d051a82369432a8da09b0305e403d4d418bca4f8a648d4a1046132062f583e28c83568c32046bd8a3e4ca2320cc811a820104ad387ad0f661ec4085879710da050409f8c911b5219040ff86bd0d221a3c1b58751064636241d98d8510020b5c3ee8d812a760afa648cd4100823204ad387b30f2e04fc2f185d71b1636841ff8c90ab4f55c46a055a582ea04faad1c4c71b51568635f84c70d1d566e26683d89b331ec4436868a9aff2e241908a5e8c8319046d08d7f0cae3692320cd410c8217746d246418c8236a235ec6710d7a3602640c11502263664acc8d808c833504320804104621ec443687b30f2e3204acd8d81022619c42638d4100820e9c1d1868f027e1ad419e825f192305cc648559b9a82190402082310f6221b43d6882f0d7a56646cc84bb0f9604546bec68f199b13fc2454c819a8219040988d8505ca56646cc87cb02e232446be8c81199956661d283a71b2304b433e82d49afb0ffc6c5843f1b2932066a08641008232041188d850f6221b409882e50d7a5692640c4ab099a362c4b3c5e525551af61d283a70cd619bc16a812d1b3119066a08c81074a0e641d383a907463414acd836305ba0b6c6c28da91b0217843388da51b220e4c1c886bd199a0a0c6be822f0f6221b4acc896717fa2f8c5d58b010d161a441a3834905e219042ac879b0349566631a8da48d7b3414acc8da48c83178410f86bd10b608bc3209552ab3735041d283a72b36360416c81211b0a36a416a85e10cd65684ad182310f6221b4ad2c6c30d1d568e6a08037008a568c64855a1874a0e9c09082d50cfa36642588da89b2318746c88d7cab3756843ea825f2b351f5615c82e08007000c002826f0faa0b02ad1c3ff1b155666226844b1b3a362c2f29598ab435684acdcda51b121cec39983a32b3636a2ad0cd411b4a324401b822d0f6221b46c4873b0e66) (ReplayFast.packedGroup 6 0x95c00e805500264e7412e8da900f201d42ef82331ab63234680803902e21334208935907b108ce119817902ea3222119c5df008a08c43d988110f0601ecacd8c8880eb355c6508dc11a26178401b817104621ecc3cb878300ea03840748cd9017e065c3e581391c76044cacc8de880f3218c1d383a90bee095c00e805500264e7412e80791aae32846e085e1006e08c43d9878306de08cc07080e919b206e405f436f8bc2328401b82310f621fdc3d987831b82007402a80131c821fe40bc807501c202fc0cb81b706de389a3fcc5e1194200dc11887b30f06370402a8cd901d208ce0bc807480f30e9c1d485f704ae007c00e805500264e7412d825d0bbe08cc3fc84ab099212dc6b78cb51bae3aac022959904621ecc3c1815300f20b8407481b719e11fe62ef88a300720f64642881301c21ed43fc8c91046235240748cca992302fc0cb81b70462354c6a48d6f06df0eb437f836e9147177c64842338bbe0e9c1d485f704ae007c00e805500264e7412d825d0466228c0dc80bf01c23214648c7ab1919321601c8c849147177c4518d49191a332c01c80e9190b0f649ac80789147177c3d542338bbe12ac25b88a302a606ec648804504621ecc3c18233190a32ba119c2e12b3233bc1198dd4992335a4642d59905c1228e255859290c70e9c1d485f704ae007402a8013273a096c12e8da91a9e380c64e85e3008a08c43d9878300f2218c07080bf074e0ea49ce825b04ba32746a780451b52178c11887b30f0620441ec8863114606e425e8e1691470e9c1d4939d04b6097464e8d4f008a178c2fb825700aa343c66a87b304611ea640d87a891131e1403d48639c0e36f466b80590465025e04a809710c6175c2ea8d5690c739142f18d70812f025404b864090b317ac96b47ab808a3242341c3a5074e18c609082d48c5f0adc15a8ba08b2706e40a94485899a40a2208c05900f50f1e02081712ac908ce0748078812f025c6428e44812f025c6d48485192a08cc6d98e6a846732541198d73008a0f1c65d957f04b2387411886c10f5e1dbc9c943c7808a17ac3388225078e01646ca88630eda21641ec83e7099212dc22a84111d823ac4742851f1b1508ce64a82330f55121604b84851ae237ec02295990b263ab2242c3c71b5212146ad8ded1cd6087c02295991cbe19bc25b82310f5a1ecc3d8881110da228c3488ca50c622162242cdb52b3212146b98eb1008a164e25b8c90890b56642f583c7074a0e9c1d482331ad219bc25b848504ae16e42dd82d5004a04841408d011a8a010c111861d27ca0f62242c3c7074a0e9c1d48055003a007c03082d5191a17044518281101635141118cb68467011410f85eb078e08c411987b30f5e20443b783d927261a0c3178858812f36a42c98ed1090a01847278e6d012e3302242cdb5190a0e941d383a904ae16ec16a81212b3236a466884851ab6397c4448d1899a335cc7588d371113011442384b9294112161d283a70752095c2dd82d5004a17a42dc84850f57195c6a44485878e087c02288470f5a1ecc444876d102210c41ec8cd10c5e10843d5885908aa12141f14db59bfa195c6dd45938b2632547224daf813a0a026d6c1bd050d3256765843d1d39164e64a8d790b26321672486571b81164e6d480450b2632ec735957f04b2387442387af0ede1b149c94593886233446a585930c3a195c6d64593886233442c9866b0ce61eae02283a707521eac65782310f6620441ec8447089612ac65a8daf19091eae1d383a900c2095c2dc86571baa111c2258dd70d7a334a2c9c045078e329411285930f5532966d483a7075217a42f5825700c2329264acda9192936ce6d486571b8d36be28f809f094e108c00f8da18b72095a444c039087a112c218888890c700dc431488980b21eb43d9876d0f06222403d80790406032432b865128dd365601b87ad108d352e1d283a919bf18a4053828099a3195c6e64c959c9e39b404bcd79008a025a431c5931025025e2f5805904621eb43d987af0eda1e0c3b783e900f613fc30340958c8236a41d283a7075202542d785cf0b6216cc2f2825700aa007400f806105020b5464a83db012e39b47688dff1af23b546dc83c90bd6089401b861d04621eb43b6885907d219cc27193a11d6d025e1d283a705aa0ea414080971bda352c6fd8daf1bfa0f242f5821f006e187411887ad0eda21641f4866f19a1025e1d283a705aa07c43a082250ce213c49d0809710c6337c2588e5e90c71afc1d283a9050217ac6ca86071a8a32dc43140978ce2399c6b88ead006e1394258811b0462025c2454cb78bd60f243b688591112187c30e845508423a1264cc7ad045d32566608cbb194a32dc6468c95193218741e485eb0d7e087c3388d9da98e181a6cac5eb0c0e21ac3da8ce899bf399c6ad8ded1cda00dc33886bf0d1e561c4234cab80260f7a2c9c7b5108d02be00b83de812b19042c98095015e337c6554d5f82261dac9eb93048ed7174c3b54d3387d2169c2454d238916347641988189a17175ca3e88469a0f2ad429c8ab88ef3060436e877899d300dc4234cab9b520e9c1d48cab273a1022655cce907ba36a472c8cab00b207cc0f183a7075210242fb825b0212358c12b8e0f006e00740bc807b017e1dfc0a787af2ae2348a66fc5931b5255fc1ff82591cb23a747078d630bd6)))) (q (q (ReplayFast.packedGroup 6 0x44c6704e138d7e168c2d3934a9b8f010409f4c898bd617b46d585eb0bda181425884bf098e38246cf8e6b1a592ace2f585ed1b8e382455984b11b552ace2f685eb1b8e38246c386051566397c6968425199e168c2d385890b16228c7328e551b2636ac644887b110620bc3da8231000a123428a8d9f0372384a6e3c6051566397c69685ed0bd6361c36285a30b4e388c6e38dab1cca12ac730c04527b92ace2f685eb1b0e1b1439f86050e621b4c2c6858b0b1e05d44768ab3022a044c704935b1bde4edc6c14ab38bd617b46c381750e7e181439886d30d8a162455c858d155e13d42c585a30b4e163c5598d9326a6333c6d5803b2b3e5682704c58d0b1e366c9db8e609913168c2d38c88992716342c78ca7276e324a6c3c58d0b1e38249db8d86999f16342c78cce9d1709649d6477d8f6e1df272fc58d0b1e397a741c785103939f602b95649a5b34e467b86551a4d34366968db91a1939c62588c5c9caf082c9674e198a7231ea6bbc057261910de26a8e0e884b10dc2128d6181560a2221bccf7086e395c6b085d7007a35dc73e8e710e721cc43878e189ce316242c58e709cfb1ecc40884ab09aa0f6471984391c9935de01e88469ac335846bb4e7388ae38ea6b0c4391ac139c60dd85749cdb10ac7544e6b89a2371a72fc5ed0bd6350e6a193b71ab9395e690842d1a4d10de72f8437088639da6c9c58d0b1e17b42f58d93276e395a733d4d908b539962c6858f0bda17ac731cd8d276e38b26d5c58d0b1e36ac9db8e709cbf3a0421c8ec49b3f16342c785ed0bd6367c9db8e649cab162c2c793529c8b39142c4858d18ba13f46324e458b121634720c5072a6d38ee02d85ef07cd2aee3378abb25f533de7508e3b19ee11147674e3b8b16163c9a98e8308563b3a71ac507189138be62084ff1875382e0cb8e0a9c571ce439885890b1615cc2ba81bd0e1d02be2d980ae8ee71dcc4074e278bbe4f0a711c4d31b8d387661382b3177d38662c4858b0ae5384e26a8574884b162c2c780a70c521092705c6f30af12ace2c4858b1c16103c5594e0b8b12163c7054e0f8b16163c20f841d002a16c41ef4e0b953a13ec54f4dfb856e37ea703c58d0b1636e2559cab309f62ad255dd3d70d212ade0a781c284930c5418b82c704921732514ca2915762acc2aa8ab6957714f42a48aba9bff032ca3f4df59bea16526fec5890b1a163c6fe8a1f08da282a6fec47b0b1216342c78471188d37ee3ac863d041211dc6f6cded076d37d69fa86669be321e432f4deda806200a019c03301d23736ab1807e9b8f16342c58123094536e61ea935a99c30bac15f4ccf99c24edc6674db58aba11f405881fd0e9a0dac15b9459295136ce58b853b162136a6377819306bd36561b5836914f9362e3a886d928c135f6a3c948a9af3089c1314a3d86fa4e8a514ca3d2a6628fa081c1dd0205214e5148852996b174cad048358f2e20d465a4d7380b608f26b8c5f71a1d1f6641a87d89adf341441b4d698b2215f26b1c6e30a55354e10f84bb0cde04543e58d5310e9356e97a82309aa71eb43d8882f10da35f26a7c6350d11351610f88749a7716e41294d378c52108a694c397051d3466144828f06f20a02689c1890a65343e18282549a031b943874cef8bda53e266cc5eb0c0d335616b826899971f0c9814c958e6a1cb43874c838d6254d23dcc279031e0d6237cc11b058233c411846418f721eba1ccc51f27650a5e02294f284430da43484141995e050432084ab196d050632084ab195e1a0c03a8de91a26332c17c82fb05ce32547248e4f00821a0c6f4811319b20a0c6d882310f661e5c0a0813f03f61ec443687ad021618741b18c8300ea08841cc83a9074619c4160869126020d1c1a486f919aa068c6e08297124e51243cd4ccb8226010467c8e4e8c8332bc6658cef0c8133e62f0867104620afc678c10b0f59190666c82831b621a0c6f48d1302260d8c03a822107520e8c6788cf90c822e847278391072621d47248adb177e1eb40ff86fb02163352320c2831b62190403a4cf99a26131c7274cf18ce2393a677ccaf196e13142618d3a99af07fca544cd5857e0b041768347034652944484cd182363342650c5e319413346339848c8ff301142f187f9046133362188cf899971a0c1734cc185da0c9265dcd4b1c5e10ac71a4cb78bc61eaa14bc07507320a5c14c93b48d071a0c657ccaf1aad32d6666813e995f35cc21e8d62994b1edc11e46838d06178c64ac5e11c9d324625995a48d0732443418c95098a1eaa650c0450461327600b8025017d325602282310f662044acc8d29095e0f62648c6831a260104acc8e3b04621ec443687ad105e045472784bb0cde35f43e546838d06170416d8c9519b232441434c95ab3232343d54a5b863e0c8c52d4c91874a0ea46d74c8d898612bc75b4c898d821a3a451c0452942211a431c045108e1fe63d98811098a0f62320c2931b81000e1a0800284670ad415b8a5e812f4c24ab84095822a04fa03ac641074e0ea404a8097273a0974431807504661fe4022803919191fe66bc85e304621ecc3c183a7075217dc12b80550ff201ec1d383a9273a097466047f9874e0ea49ce825d02f23302119c863074e0ea49ce825d1b5238ac6ab8ca1006e08cc116436f8b820a02119c7b30f0601e60bc841080eb218c1d383a90bee) (ReplayFast.packedGroup 6 0x79c977562787d613aab12c18706f6588e161835cac43089c1158312ac3f210c44c561d8be2185ab0dd3dd06d205f4a76561987d657b2756c6491d59585e397873d2c2b1854365561385960d72b08c3392ab9583e046936aac1b061c51e560b892a19fab04d4a70765581e0268152ac0b0b1c189560387aa0f44275560184560f5433e85cca9a7077c38d488b8662534c120888aabff185436955fd866a4cd2afdc33507120efaafcc2c7062957de397873d065e1b3aafac6dd03021462a7ad4f5101557ce1148227296557c680b8431203557be15c867eabdb124427555d389e2574c27555eba8925254a2a47a18f4206829f0d42927c1572e3a586872b9557a628289fcabcf141c5d455e5865a0b0c97f55e382d60c629e6d3cd0b2957861208262abbf081c10189ceabbb13f45bb55db80c611923dec7bd1ae5576616182e6abaf077429755d5865a0ba2ae9c165094d57461618a3ca633056c95748098eb64c6440455cf866a535aae6c5eb1a15572e2ab870aab930f6c2f34dcd806e3732ae3c29104ad571609481f6ab871c0437e921e8deb1bd442d47c1852635cc3e08222ab833e2443a8f02ab7f4b3411855bd82d60c5aaddc6411ae556e619a83c4ab6f13e49874ca5994a1eb2adac33504d14b36a7a87ac99331efc64c40f3a59a03ca6b9c5ef1ae556ce0ef84f0ab63077c97655afa50640242199262ab5b07fcad5c36b1121533e42187fe834f05fca6794f0834b06940e581a6ab531cdc397870eab4f15543e99349034d56960899304ab474edc9ab82a686a70d4c17255a189fe2d52acfd2bd2426195c908559b80d20952acbd0e31f5210cc8775577892600baab1ca93186a140c612555580da094aa7cc0d529f11f6e3aa82050fb5536639b872f29b154fe94b8657253154f632b9254aa6f54dc32d8659212954de8448657210d54d6397873d0da554ce34c815b276954c6030805f0631206e7d280e91e2108f63e0823c8f7b1ef440d930eaa2b54c432c9514aa63440c32d90f89e1f10c478755178872116aa8ac65721ed436e86d843121cd541e27f930e8fb754ec3ed83b29e1b00d478654f9813a0a9aa7ac7bf044553960f78100a9b315ac38654d7842a4cd2a65c72f0e7a1b2aa63c18706b952ce06882a6a9532144439865ea9430a94327548b81a2521e10781089f473e8c86e84391f413e8e22584311f455216932928508664032a3fc20f037d51f602184cd0ce24e6aa3cc1131c2551ce2d985af060a343c00f82d48e2f089c38b46f98ce61be2665c03d199551c6abc94ca848b4e3c122478f856a1e3a168c5c705a14bd635492f491471754451546f8a7654c234fc2010d3d51b623e9506a87f1d64a1f546989864d2a758cb3b1d613aae1058eaa9cc314f47305461808208c2a2cc53d2a794ace06c92b2a8ab032ca43544b86fe51a2a24c18128a90ac610482b0a807082ca254ecb82ce3b2a9f2c6a92aed4f761b4955482b30e040ac53d78426545a9d1c1ff28e14e7e10994b28fa70804a36459d8ebe1672111c2230fa520263ad8808a58b162c962539383ba07a4083536f8bd617b48954abb89762aea9adc093269b1874136534b8bbe0f62980c51f08454bd62e485c7259200bc1f984f0a5e3035c23252d78d625392967c5f10be61d1a95fc2112a7d3b462b38ed0a55f1a6417f502984e636a276ac09d01324b8a768c48f031214ba767c2130b35019e03381f69d97091c18b4ebd865e0ce412848e18b1e034c0fb48df91be23842e6498d83fe08241028992930b261427e898c9d6b08341028ab898e316042c28c709d634afc55c92bf09f231c2756c6450b993aae15a80c708fe54049bb4ea18eb64bc222ec0c908ee18f422e4219843253d2747c72f0e6e1c32741c75d0d9539ee2c594d69cdb085c0834e658a724dda731c4c7098a394a730c17f1cbf08040d14e4583fe51ca711c31f063a2ae2057c0af09452aee0208aba9c2719c415f4def9d0601da6e5cec5088a3a6a6d9c82f0915369e272958e9ab701046ad4d9f9b662c4a6cbc1130ce24abc3b54875843e21d49b787d29b2709cc9cc4d8f88de2d8a6a1ce7b1d2a10ac75a4d2d9d1e39b476c4ce190361eca667c1bf0e1e15da63dcc7b192716342c78d4298f731ec64980370bae08c46d585d7084a1ebc3b792d6992316342c78e6299134bcc6e34c7b98f6322472e48638bae218a644cc7b0cb6372a63dc58f0b1a4edc6cb83fb1b1a10f46d34ab3822a32422d1c4bb0d1d10962f585ed191236ac2128e651c26397a212c4250bd617b46d586bf0e7e181439886cb1912168c6968aa709aa2aca2d1c4250bd617b46d586bf0e7e181439886cb1912168c55984cf154d2ace2c58ab50b122ae429c8d9e8b4710942f585ed1b561afc64485a30b4e1a3c44087971c12397c08a8dc6884b1cfc30287310d96322455985eb0bda17a47228def084a04c40b98ce109ba324c1fd8d8f04b2018468744258bda17ac6f78e090e7e181439886cb191239146d586bf15661ce42c584251a5a333c72f82dd029e384c73284d51caa367c3888d930a2a2c842ae8c7a9c271afc2d185a71cc137be2f585ed1b561afc64485a30b4e16342c5860507aa4d6c6708d2d1cbe388c7308e6499c317ac2f68dab0d7e32242d185a70d1e21ec0858ab30bd205cc6498e131cca0fec6c78def1d16)) (q (ReplayFast.packedGroup 6 0x28a4b52872f257e58f43979424915b5a94514872f2d4222b4b4dc72f22760e4cb1e82332d365ad4282862ead6b0e4cb4d872f227608cc28292acad371cdc397856b0e21586610281fb136922b63978a292d42276c456872f227657a611982030e5e44ec05587371b0a59dc02380bf013a026cb5e96b4915b22b4397913aa55b5b044fe48ad8e5e28a44ed96a52d4258f4b4282330ea602ac45696b92c9e59cc1918a01a4221afc90a48adad0a08cc457875301561cbc18d850509fe4ab4b4d80472bd25a7c697836306f25724b0c85990a6a22b44da8a0113f522b64c688ad056648fc32b9433135d57a6af496c185662772b5fc09d050d5af61bc835ead7710c493e5685ad0a281ab52c72f22765a92b5cc26904c60184b2a56b790fe1c0a5c4c2b717115a9651496a52d6d03ce0798594ad6f28a439796a1a2761e9ab21c2b3135d531e1f592d6a74f04b425349db8e5e276c89dc3852c8534beb50828699eb0de469749dba27617c430280ab1452531c30988af0f4e08cc4ed96ab19ea593c9d382032d6b0adcb56874b2d5e5ace15a8ad6ad5f0ad4b57954f17215ac6a528bf8a74f593c4578cf52d5608cc3d380ab0ea64e9c5039673936a27c40fd9672ac9f1cdc39e83792b670b0cb27835ca74f08cc3d383230ea622bc67a96b093b728a411987a7115e184ca63913b0be21cbc39e8cf513b613fc9d38d8504ae09841fe95b325d95ab615a8baa93b717c430988af19ea08cc05596ad0a0a13fc4ed56b189fe14144564cf58e6e33d2b57c2b52d2d59d61c882e0a98f28a4b534cf5872259d4a6349d593aa27a24f6c9ed19ea5ab6191832113d127b650289a9063a27b25c4c2b517112a0e36c86db15055aae39b872f07261c3a4eac2b313a9531e1c894c7050d5aa6a12963ca2771cbc89d8a29284a1cbc95f96a78f4e58f4b52c50704655a1615989e6a98f08a46d794c70b9953661498874a2770cd489d80ab2d0a28a43d388af0be208cc28284ff04064e9c30994d8ad3b20140b9879f0349536615b8753056a2b5c4928ba129b258645d5864f0c6a15743119433050e0de45c8568594521e9c89d80ab063608cc28284ff0c26276e11988af0be218143a988ad136a22d44fe89ff03f65364b0c8a070c9e157431a862328660a1c1bc89f0915b18dcb4282b3135e22b44ee89df29b258644f389db06d6224431a846f1be15a5e31a8baaad1f4e9c956d2ad13bd58f6b1e96a6a74f0ad49d3513ba2760cd45148232ac7b0adcb1e53a7856e2e8a956c2b313fd1e9eb4b92ad274d08ce11987a6ac7b0ad45d3513bad3a28a4309833522761cf4b0185f12d3e58643278623050e58f41fc839305ba5a92b1ec363227654b41c996a9056e0ad460d963d2d1d5aa6b4b85072d4f278c1598a02ad2f4ab450256198e7a5864756513bad2e44eab52c4dd09c2123c2bc56a389fa2f0ab1fc5072c7d5a8604e80bead3f006401380bead3b0cd4b2c569bacee36160098d84ad330e440a281be946728dc18f8a3294df29f418f8a6e919f58dc18f88ceacfb0e4c147494592ca0c744a24a29811a28a2b38c37905861ee2b37c2b3176159861c8828eaa17542c3fe565b8eb20eca70cc0a32cf131f670c8c7cab9f258c159893697f31d541d94afd95fa2fe41b48c36a9d70d946024c7da9d631f270cd4eb1c314efe091815285fb056c17e4a298e5e573c08280b5017658ac043872f27f6038439e96592c0644a427884ef07d60fccb30864f0b8a188ca26849d09260f7c205828707260f7cb3e825b145144eeb2d966f0a0659c2514c575227628a49df9697ac76141c282966d85662eeab32c50709fe311c58d8c73286a31aab2cd6652cb259b427d8a8d05662992b2cc50709fe5962b32d65b2cde13f4b325695a472195c91b568facb65a3cb375693886641dab48c2b3179d5a3e1038c39186251be31a946ead075a0c299568d8c6a4fa2b45d68b0cb6195c7ba568b9ee619647c2568981a61192b43c46f161144eeb43865924be44ec8808f810bc635dab43d35d1ee243d46bb9130ad0b0acc10281ff14615a0e29884970af95a06067806eacff0164986530b806e4c2c116567d87a21cf41308ecb00da5952b3dc20d2cf54efe9df9670acf708041038a369d973b2caa656798c460a02b2fd65f15f953960ef94e4acc316bcb30567784ca09a41969654aceb188c14356738c6a553ab38cc2505662ef2b37ca93056629aa83fd07f211210c4837566d95220acc5345543ac06550ab15c1df2c5559ae54881fb15f959a61148288accf17746e6566597860acc6165659acb22f0260dc47908de306ab31c2012b4d59862d8864eacbf0acc57044998e6e1cf42e3867f093200bab2ac7450e6e1d0c3979654acbb1884210565b986a0acc5e65659856630aab2bc09b013207dab2ad3ab04ad594e27d8aa2a9730774a5c5651858628f4b27c1e7062959361ea83cf09ad55de1ea9576ac9725842368954ac9300940a9563b8a0e58eab14c1df2c51591e3bd9574ac8b034ca865643866a0efab20c1df062958fe27f8bc0ac7b141c5d3563b8a0a308a500c55f286a2802b1cc37b298f0b2ca63563791aa0c8449e54f78452089c11594f6ac6b0cdc1e25633844e0982b18c49b0cfd58be1c39384ac3f161ca2486dd2c3d58b618a831302ce094ab15c1ef021158a60f78106a5df) (q (ReplayFast.packedGroup 6 0x1d6415b89d3138626ccaba574f96ba2bf45a3874d2ae95d36207863d0e9a18d42a286d90cbe21dc3fd882b0a365d2e0e8845aae932afc1598ac495870d9c5615747814e337caa3802eae8b2be45f98369183d2bf65628b5d06d22d1a57acaf515f95d0e2668cb69577178455d546d856a51b20c7c279031d528631194a0ae0f178cb8356f983725be2b0cc2032c3157ee3b095faabf31aacafc531986424c62af6c6a92bd951a601c9468ac731d8c9fd55bd8dd258e2aaac6b12b79527e3009554a7cb05949f24e678b0e399a41ac11510694cae23e949e82af056c0ab4fcb888a10ac7e54ff3a6563f667f9843d088a10ac7ec4fc7ae865d1421e84451f8d5d167e6844b23f15d0e9099201087e3f4a8fbc42b23ed5d062618cb6a2c71b0c36291c298bb131c665498598ba3192472c8e5130a23a2472d16311ca13fc4c051638a0e13ec46f4d97a35a40e48d48d9722c5462e21d842923155beeb7d84c3098a410a926c47908de25ba8b5d041238245ac6cb91c4883b188420e4ff39fe610b421f924c9fe73f8c2138ff2ae7f12e465b573d97022dd427f8a54ae7711cc6208507152d4c6e85a908f996e4632813d31b204e1314257908eae734ecc2b493beae6f08bcac38692ae6b079c29757338a8e154c6305731972a2e841b28ada831f063cb5e53db8bbe010c26693db0d25363e23c8d8e8bf7085c9b0410181a20402128c5fb04a15cbe13996bcadbf5b7cb704c2b985630d29fbc75727ee1992b7ad6f516b15cb652582b314895776aee8a5709f62942aeec5072bb95c8eb9196e0ae570b0c1ad572989f22dd2a54c75729521652a50c5fb29415c9e2378c52adbf21e4b6f5725a8225c8e43c96e6ae4312cc260929aa11b131c25f84b121195c7e1148286ae3b2cbc1598b52a1ff4c6c81384af21fd5c4eb89833cae37231c48784fd12255c6608a84b927855c5e17496e505c15c561749713860a0b9ab88cd7714ee5c3e2f091c4ae1b175c952570b803e0952b84d337084e10f47b657078bb6175488157058bae17742f19262ae07109c89742538bf6094ab80d0f9086243aab7fc03927353df67be84cd0972486a7bed203097647ea77fcf7d1df63bfc25b8f049efb5bfc26684b91ef95bfe7b284bb1ebd5bf63388690adf7465c2639036adf3013426893beadef19bc34856f385ae5bcab7ac2b316655bce18c833cac6f0d94b1b4df58eae37d2b78c64526525a22538c31f14e14cfe22f933ea4b75bbc93284b124b55bbe25784c3253d5bb602184cd2735443602c805722194e9e33e93a6add7010477d56e98bba08c2b66c5db26bd59ae02c8057225558ee1b28950ac3f0e74b0f4c11885610f48c54bef98222fbab1bc17d19ad2f6e1908bdaaac73f4c216920a946728ccb664e23aac658ecb1b4befacf659aa53bc5dd1aed28ce1918a32928b388c5f7832314ed233e4678944adc31d641db4c2b985613fc5485637adc22a42467c8cf064658da5ebc17f02fa2f5ab73c7590cc94fd69fa8662adcb04840a956e392c6141c46956e18a022a2ab6fc7590cc1317662e84fd154d5b762f68d0aaca71d6433094db90f2504259dce411676594c5524249865a58841244ae995d2536c58e56db84ea02d41444c11acf608140ff8a3e95eb30441b3836b15e930466088365164d5b6609684dcadaf09ccb6ac18706fe0d7ab50c5452d415b4e36d817d0f415b461398381050d5b3e05582848f431e8438356cd95d20c7452056cb840a07fc52056c984e60de41434c31a89230c2b63c0d1011a521ab62c241065a5b0e0468260ad830a9413047f58fa61fd4a324bef9c462fba5ecca85063a2f62b41c18d2d0525164a288ec9827304c1b3836b15ed304e594836518255ad6553831d17d933d667a82e8ad5f2af418e8bf0ad5b12542be56a98aa2165270cc7450e86188c1408e19014207da9ffc2b72d594e262b2870ca49305f423d820b27fd21769c4924910ba1134224924cad431d441b39449283655d29ffc0b10aa64ffab3bcfcd01d23d0a5cbc4ff172d593e1148284847f016c11f41a78aba069a5c4ccdf051122b6b5a88ac93b7053c0e348ad8e5e44ec456967d13b62e2415b96ad2d660adc15a832d2c9e2e4445696a90fe615743cf817d06d255ba4edc8ad2cfa276a514c48125ed276e514823317125a14514832d2c9e26ccb0c87a70ea65a84b60967706462764b5787ed111a276cb4d56c1ac8626d2b57c17d0db60e7431b873d27ba519415c829525fe0c54b4781550b0a1a5c9da5677945222b4196964f2c320a2451489b30f4e1d4cb3b56a9a85a5192b52c7ed29355a8691f89f0936726cc4da836913e12e26397913b17115a6e31a957497135a6c51487a704662e241bc839304060adc3a996b32d5a02c4b57569b945208ccb0c87a70ea627541908b8906c622b41bc83932d0a0a24b3bc26b0c6a59dc4da89f113b6591eb239464acef0acc448923f2a1626ba5c4c8ad051d27565c489d4ace7158ca1147cd8f9a1f7aaf4c047017d276e2ae89b493670d9c1b589b2915b5a94514872f115a4afcb5448ad8e5e44ec3978a292d4a5a84b4d8a290e5e5a8445689db2bd122b6514968504661cbcb5088ad13b602acb3b9672ad73196c32c92a4acef361439b9677008e02fc04e809b2d7959ceb0c87532ce61964159923f2a9e26ba456c8ad2d6b) (ReplayFast.packedGroup 6 0x165e5558a0d0b0a160c6378be508fa287410b85970b35283655585a1144a330c39185870b06073c38e8a0d09de13ac0ef859b286e14d458c856d175e30645838a9b189e3144191836b0c6a30f6a2f83b2975f2834512962696330fac73f4a0d944a1cb497681df09da166429a942527f61a9455585a107d6161c2c181d3039e1c7460c8b07141a2a6c6278c5106460dacab794a507652aae5128cc32f021d7c9fd92ed03be2aac70f84ef0d4a0fac2c3858318792aae2c1858508fa2872512c5830b0a28945d78c4518de5e043b8875f18b2128c58c93fb002e00940918a1d155602fc09b80b11991311651285a10b0a160c5d78c291bc2330c39381cf17ca1d8c636868718b2546458c836b188a14d437d859b2ca6085c15b8a1c988b16145d78583144a2f942d08c290b2e166c10b8a1d056e37622cbc5850b06161c622859708fa2874b228b7297cb16842c28583185216649fd94250a6a287458c836b17ca4d1c3ff82b727452f960e9956e975f33ec5128be51986161c2c196b107d613a45d797bd1cfe1d8c365861516c15ef62c18587198633ec5128be52d620fac3af93fb2f795e063af9780975f161c6618cfb144a2f94b5883eb0b062ebc10b97bd88fa28325d7c58707d6160ca8c8b070b42306439181cf0b36167429a8c510c6a36d41b59463141a0acc5d7960f16c15ac62d085870b06387ca8c96b10b3650dc976859d099e1cb43978401080613c430b81ef011a11a460c8b07141a36d462856b1aa3216842c3858303a6073c0ef81e1042e13c403f872d0e7a1664bc084690a6a314460c8c4f15362c1c506836b06465ac4ab74e1f8b0e160c70f81df03c213c403f873d08d230f661e8c4f0a0a2a6a70fd43725da1cb4397875f09e2503c73f4be58b765ef4976872d17ca12841f895d297cb5ef4976872f286e166c2d085870b06167426797bf22520fc40f7816b080211a45f2860d1832314454d831d067a18d470f57bf8b7616e42c385830b0a311425483ed004a108c23157bd8b0e160c2c281df03c244a462283ed0c9211a273fc5870b0639fc61e57bb8986391a512c5810b06161c6268e870b0a31ac23e8a2501a611a439e96f109e253940468b7a9a2b345471e84cd1a55345625b8d14af7316142c0968908fa287abdbc6e30a65345625d8d14a993118c232873729915356295852d0e6e5352a27c193289d336e2c08587161212ac54e8ce7026e38c468a842d02a6013466d57b58a6607a423257a188fa285273fc5870b065e8273cc42b1c95339e21d84b7087e109c2668e7f19ce347cb7c8e788dd71b9c37585ccaf67034c23457b194461a1c51057af814a108abd6c8130f6a202c41784cd1b8635146b557ab81a64e5abd2c0190056054ab24c0152c915e8e2f986a90b995e86627868718a14fb6027809f017d4ece26384b127c634aa76bc5a70d1d3b4e06d802e9d931afc6204d31898e34c2746c60508113a1e2c385830b0a160463583eb189939be3af859899f733ec6f0c6551bc139463b1977e9bc3196c6f04ddd803e054a67fc5631d9d33ee67d85e51d9a19646ee4cfb99f633fc7254cfb99f6330a6f2c063080133ee21e8cfa9aeb13449d94cfb8b9e35d40228de5087633ea6f2c4b71bc933ee21f842719f537961ec93ed1b8533ee2d88ec319f63a1c35e8eb29b87160c2c2866f090d34f604f802e99ff19646e14cc399865e847284cc39bca34f47468cc32f4a33fa661c3ff198617942c385850b02013c1ef83f9095605cc7378eb98a16016441c876d07c93a367698cc31bca34f47468eb9091316142c081730966142c244882f10713a36bd185b11dae1114220842b19fe3b2435e8e8caf475e9467f804f2f460f7a769ced31bca34f402597ad07be5eac75c97a3899e5e8abd6ced31bca34f42d88ed7088a11042158cff1d923a3435e8eb92f570fec73784b31902347424457a98132027c4374c818b0e161464044898b06161408a8488af4f048c0174de5af465e847288d411bc95e962228ed6af473b242208ed69bcb3b4c32d8de4af4310f476b579f81e235da15fc673057d5e763b083beaf371d5c2ca4809841a2022bccc3a70d4e1d1a69bc0a71a6d4ac69588256af2f1ab427854cd82fa5194a66956eab171784ac554ed82fa53b4a325795a12241dc2179082af2746f48d384391f7119d633c86750e8d5e4635487470cf213cabc7c0d525c55e362fb8254af174ca4376862906bd5e2636c85410e055e1e0a2814b25694fbe06593ee8d471a8c35085cca7971d9419b93caaf0b18f423b866481f3082407c5783842e1d9c99a57818ad61662bbfc6a50d955df61f59391281f07bc23440f9a81e03e2bbdc2b72dc15dde3049776aef31cd474157778c1e4d12bbac75d0e195dce1f5951280ff1a94278407d80fe000403e52ad8ec61662317c62f25595dc6bb882b7056626fabb8cb2d056a2712bb7d579005e4ad403082acaedb2d6c15b89d0aed7089c157576984125c92bb3c20907695d96a0780f6aec701041188139a5e604e2bb0c5c70b9255cc017575f88ee5112b4cc1e103d202eca3f96990296556abaec4f110a55d6e2b88714aeb336bc14357578e561cd43655755a30a4602ba9c3930e2950de3b192ec82871d64a1b83b0827b050c002813c9b13087c02b8d8904595d466c7846f138e58e45b2574fae9e))))) (q (q (q (ReplayFast.packedGroup 6 0x166c28f85350ac63b3458783f907fa0dac7258cbd0f425eb4a3443e38b0a168461081d3039e1c742cc93fb284a14d42b08a15161e317c0588aa306d60c8cb04418d814a165c66185850e5e16649fd85610abe5e84059c6b508fa5ec2052c0a50b0a16041f183eb031a330c0598de12f762ab420c8c710c2a2dd220cc50503190f8e0528cc30b2e02cc0c68b0708c6119439e81ef27225ee20c6c0b3014a165c67d85850b0206341f183d107d60fbc1f6898118b61bac26b84dd08c214d42b28567026231cc58d849908320544a9344998b0a16044c081cf289e21bc605873d1d5a57bcb0d43e3831a02942cb85850b02287462d83e308324bc21f1c59719f602940598401080616042c28a1d1306260426e83e30dce135c2b38b1b0aca31cc024951317821264234873d0cfe11f409094bf143d12662c2858101a651b450f43e380923ab42318469082e034c06d85cd0c1a023a0c6c0b3014a165c67d857f0b0a16041ea818d08060f8c4c08c5b092e1254756846308d21064294851f03c207cc9e284e0831b0f54052859719f616142c083eb07da260462d86eb092a3ab42e6841725ca21bc5e081e901a614c455585650ace31cca368b1a816702942cb8cfb0b0a16041e780b3031a12641f583ef1302316c24b849507ba00bc756841901ae21ba24cc3cf0b0a16041f1898118b6125c24a83dd099e3ab4a64846908323b4a1f1c49b091e25e4512418d814a37840598cc307c6063441887af1b8632c46b584898bc24dc20c6c5850b02029467d8de10b2e02cc66183e309120fe450e8c5b102e20ec284850b0d6a063432485f308d207bc069847d2eb906362c2858113020fe41e786eb2f6a1ad41ee85850b0226041fc9513079e161c20b84190b9a063402a80db07ca11a430b88ad1b9106362c2858113020f3c017818d264e13541668499281e04ba244c3cf0b0a16042048cb91d5e12241f583ef07da34d44c08c5b0dd6135402894d50a5e106458443e38b0e16142c083fb07fe544c7348eaf1b8620c440b883b07c64c3c28485e91b461b0ca1482591c3502ce0598cc319f6165c0528569079e378458c8c1907f25a2423e8aaa9833131c69a4b1989562eba555c5850b02230450f83eb09362892059ccc319f6165c052856901664f8ca6a456989560f7c02884bf1a62147c059c4c7096234aa052c5870b0233ec6f085970b0a311c4b78971016615a40528aab187e330c26384bf163234c45d7c05107bd2c662c3858112e225bc67d8585188e165c6f08569014a02cc55592ab27c633242168d1e9557123c1ee8a9b07e20fe43758cb91d5e14ac24484d51a6902962b480b30b0e16044b8896f0b0a311c2cb8de119f62aac61f848f07ba2a6c1f983f107f21bac65c8eaf091234d49f1852f014a2c260c6802e955715a405985870b0225c44b78585188e165c6f08cfb19862aac20484b107e60fc420d8eae955733ec2b484ab0b0e16044b8896f0b0a311c2cb8cc316122aac655841a955716042c3860915552c262b483f90b0e16042c28c4709d61a94555cbaf1539106e24e849b0a3e173420d802f00a212fc6984569816616142c08587188e165c67d8cc30816100c2fa83f3155630fc2b48b07898612fc2588e430a3e38f22b4c5870b02330c67d85970166102c20185f50b0a311c1f98aab187e15a45848c548ad3330c58c85870b0233ec2cb80b30816100c2fa8585188e0fcc5558c3f097e34c4583849d0ad12c662c3858112e202cc201840b0bea25bc67d8585188e165c583849b19860fcc55586eb163200540c8853118325ce462a4c198b0e160461f8b098d0e2c225f2c61516c52c662c3858112e202cc201840b0bea25bc67d8585188e165c583849d19860fcc5558c3f005e052c66d4b0996c618546294b078b0e16046618cfb0b2e02cc20584030bea161462383f3155630fc4b789710dd614ac29981e7031a13bc3528c530d0e15a462a4aab8b02161c4b789710dd61614623848f09ae13747688565155614ccb41819102a200ba555c5870b02159462a8535155605442c3858112e225bca934aab8b02161c4b789710dd616146238ed1161204c424781cf08361734bd1867f05720b2cb0d8c008167161c2c0897112de161462385971bc233ec58380b3091e13740248a9b07fa391c21e8ecc8167330c67d8de10b2e2c1c2c3858112e225bc2c28c470afe30fcbdd83fd155602cc27684eb1a2a079c0ef81f102ca5e8c299841b278902ce2c085870166022423e8a0e8167330c67d85970b0e160461f8b0708022aac2c28c47093625c44b78b1903ce4b2454e80b30a62106c2e68609175f14146294aab8b0e16044b8896f0dc61bac62a8609155502ce2c285810b0e311c4b8896f187e2c649648169198633ec2cb8b070802127428f856918aa1a1c6298615011e2ebc0598ff2975f161c2c08c3f19b6330a2b4c5970ad2330a58cccc319f6165c58385850b02161c623849d09e201fc396873518a61a1c62a8b190a3e15a62b48cda9633161c2c08cc318a61a1c3868c54960f161c2c0897112de161462383fb00962a6c1ef4aab8d0e314a54dc48f2bda54b427687350d5a079c96485cd083614ca512cead08c611a420b81ef2f2e1732230c1e908c214ca2cbc5870b0616142c08a250b2e31ac6268e87143b13b427581ef0e7a11a2506c20f26c1) (ReplayFast.packedGroup 6 0x1a6ca8e838d1352528c055828e8d371a6c475d6ab15791a6e397869b13520adc549913b14ad1a6e52b864d153e11cc6e48a411b9652cc3e98857100e213443f93471096155410087570b0e18dc14888eb048229e434d8a8528ce2a4c1b588911a621a7e1bc82848d371fb42aa86db02fa51941b4957b2aea4cb434f869b0d3a1f226e5c26b04e61fd45424dc98e5e4afc54982b717d226a26e0c9a9056e2a4cafd8a569b632ae43268a9f08e618dc75a94072e4a18d455e8da38a6a3a3a6b5c2b71526355e1c59395066a295a69ec4e12602137269ac66f022a5672683cabd0aba2902319c47915260834683979b10a221cc4268823268e18ca698ca93015602ec5198d2b9c8a39845428ab51a3f0de4814486bacfa02ac72246339136023454988e9119e0c6c31983ad0566041453580ab0176034413482611466184c12181a5048a513409895728c67226c04680e115261d640828f29015601f43c2886b1a3e18cc6e690b49a3f1994331945b08a5341e2c88a930a6a152c2a885531a0e5ad455e8a330312053c1ca820f038503ee02497a681eb03d40e680fa9a2b0e7c0ad87a299f711e4a374cf3898212fc8214cf1987e11dc50b4ce788f211bc54e4cd78ea205fc2a48cd699b70324baf4cc984120adc06493f308b9330e35582c7063132f62ca94ad0a3531b621892dc98d71d9419d8385077d2a063b288db866e0efa0afc15f149d2366374961282bf0cd463589a118da28ec1e28aa519762aa42aa838508fe4ddc0af8a810fea09ac143415f98d6268446d88d928ce057c5314cbb871a5e72635c21518d654e265cc215181932c63a6969a99570cac1de4ca586e20cd41de4c7380ae17546424c7188fe4fd49bb4c6d84220e2c1de8c6b866a293a40fc81f28a9317e35386d298b314842504c4d989a40347f2843d1ffd315622184411fc50afe08d82be98a3046c67882be989f175c1174c4d989a10fc2259298989b499422292569893312421f844b25293126931844524a5311625b8cb69833182c30885cc930310f44c04c0b8bc6175c8ff4be9817659825efc4af0986400a58dd295085a4a0a0ebcb1b09ee075a58dcc5f09fe2aa258cc5b90b62185a584c5bd0b6a185a583c5bf0b6e185a558c39105152aae114976a951f4bdc3c54a75874e058cae28a258d4e0c5250fc2c5062126e65128a1f02820a1c16e8e491aae177450f8a250d0637a46d8861d1b8226e403a8e0305da08bc3d687bf0216393c136800d1c2528966b08a1f997639224dcc075052636c24c0c3d725b610fc21d900692f3081410489a6917b22f472a8e811d3610ac76248bd9b9633ca45dc4792f351f3608a84bb0cde12323e1c04f017d08f611e826c8f431efc1364727994a08c2391c1890426158c0e1471d8a822292373c6a509d5165e10780bb038915a610a950c867f0cd419f4529ad324e5a24dc75f0ac216620c8c191161112660238d3c88cf08541de4461842e166a20dc41b06460c7c53a441b951e0c845ef43b5a8ba0ed220cc6eb0b9a105c29843e3aae2010408987c283af141455841d383c64bb20e7c1930dde0d720c6c4012b0a1022059c47d139d02966618cfb0b2e029405981cf25da07840e9818d08c250620c6c1d3014a073c97681e303c2077c2cb85990abe4fec0598cfb0afe11f445e88bb031a075c39e8ead093613ba0ebc6eb0e8e21bc35484170b99074e0528597039e16642af93fb0b0e075c0e941d998ae141455041d7814a073c97681df0b2e16642b093fb0166330c2c381d90d4a01fc36583f9198633ec2cb80a5039e16640eb83e283b311f424c41d78a3e4ecc58341cf816602942cb8de119f6330c2c3872d0e56580c20c8467039e3b3c2cd81dd03be085c298852f225213c41f981d3160e106c1fc97a51831074e23e8a08839f165c05280b30e5a119c20c875f0b4237843938587039e158c0e98c1518862c0c31a847d06d62d7c50496532c1e0acc5d641d38b2e02942b1853508321d7c3b1872b0b421c9c2c381d303ae076438e85290c6a111432c8c1f18ae2c3466b836306ca30140c9835d058636a481482b917d209ac5da831f255e1f3414e45298b0e02943af84190b2e158c294856916cd14a62c38cc3014a1d8c3af84190b2e11f424c85630b42378434385292c1e5d422b4c419014a1d7c3b185a11bc2330c3938587039e11f424c960f0a52307c62b8bb50ad20accb6f456986462a82294c7270b0e073c3438635183a2ecc58582b306d6594a24cca130d0e2842233c55f29f6077c2cd441981660fd6397872d2ef906362dd85bf07ea2892059c0a50b2e330c2c385850166063439787630ebe312463a847d0c6a288410b84670b36147c2af8e711d65063605285870b0a4fec20c80a50b2e16642af93fb0b0a5e8405292ed03c2165c2cc8de119f6330c0c68b0707c7339c73c8e30831b4f8c2b48c1907f21192059c0a50b2e33ec66185870b0a06341f1868701661664976856103c2312c230886e8167330c1f18687031a02942cb8cfb0b0e16143af8c4b0166119c230c569160d0f8e05285970b0e16141f18c3b0abe166c10b841988fa282a1f1c0a50b2e0f8c2af97811d9e166c10b847d0b0a288c4dc86350aba3b0a1f1c597014a06342d08de119861c8c0e981cf0e3a161461083e30ebe317c23e8635142a034c10b846708d2)) (q (ReplayFast.packedGroup 6 0x175626284c32131164e624865b1892368c2ea865721f20114a2b85d51c9e0f6402384ab098a12f484485932521393e2ea8ffd007e0f6426192989b4731241fd8da30cb64952724c42b21b9368e32b8c4987f60ff462483fb07fa3924b82806307a2011c727802f1b461eac72f4da38b92397c6d18e69087a130c94b4e69895612bc25e929d15724a8272fd2530cb2498a727c09f1b46391e9298e4724c5368e6d18e47084e4a0a624cc492012392e6248e4b1ff5391e21e8e469c97312421e8fe09c930ff41fd90e121ee10f48814e478856492a721c51f0af138f62be85791c63147c26e4e1fad0615e2242c5df090920762e0881c9c3707841564e03870e4e526f4c0d3019a108224fc3d107e2059424f4de1813221ba24fc4ef093e17326ecc5071665372e4e7850713293726865843d219d370605b96489b635afc1474a8b82be2a2a41ac4b31069368eb5d92949b0312bc65b4d6b8d7e46da6abc75d2ef21c3a6a7d1b70986463269dc0d1055934c635284ee8a3305fc28c4d2b840214f42ca4d0788de5d32551c47d29dd1eee3dd813c951f1ac4af14a1d87d65eca40ec27726411a2602b8d808c5b2a3c9db40118966004209dc44b027611148e645ada5d20a222d5c423079a34ea1f4c6250a4a108a1e6cd3727e2107a1ccc255273a0194971413b879a04ec2228439089a477c82391d927c613546a085cf0b66478c8f0839923ba003e27285eb07921afc258866f0b56003c00583e91032205c43685ad0c5a1a221e6c445089a10e409d881d23be411c8ec93e309aa16cc8f190c30d7e4c0c3d887af10da1dbc31a92d909620e648ee413b888a04ec1e6881da3c20fe48e943cd8ba211342228a1d02760f34255803b23a60fec8f18aa31e6d0f368ee84cf23bd04ee50e84ab088a355c267813b079a477408a85ab8cde176427286bf091620bc43d8d4e879b477400891e107fe3cda09dc44523c500460b98115079a00ec02c84e51a0e16ac2d383e9103a1e643c28011027602b403b4d0782e6045401d805909ca122c698883698bb02c409e4aa38d7e05cc69a4a1d887211346838a1d002e043401283df0b622a8c0b98d2b18ba476c98091e49a57431498090c09547287400b8d0707be179422290c323ba47840b984b31a5528765518d07088a287486191dd02e604546654d318f321e1409d80b100ed28766ab8a1d088a10e46984d57888a11348ef4aa3943a111421c844d09662a8c8ef8d3195724762551c44523b928762228439089a17042d983df002a287425991df23b24c048ee4a1d8b660f7c00a85c11a0e111421c844d02e634c48ef91e123b20fe4980842123a6477450e84e5154534c66838173088a430c695c5d1007633a43d98dcd0f2e1e0c058807b001604ea683c4451a0e3cdc22283ff218647842ee91e326061afc3d8886d0c6a1a4a683c4c723c52ae628f84a6956b169c6854a7983fa02c43c748eb8aba1f5c3cd96a5050d23a61b29412912f0c7415997228faf05f41b481a28a33080429e979b295a1462319c9d3056e2d721c7c4d52c910bc63eb82f1112e0e3c9bd8a57287a18cc9dd88e88c670e3c44b937b15260bc406882ad14ae0904b078ab90c6611e4404855311d35b1c52048979b820e3a3ebc393071d1dee2c69488871f2af41c78ab90ef62a4c3eb89a9112e29042aa836b11d2037454f84750fa621349a393bd1a5523a62aa82f125c650ec13594cd1509225e3eb8d6b13511f5e3eb942b14811f5e55e877b15260dac1c78ab90aaa0bc406892e304d61d3ca1e8dcb150a51943f987ed0f3e223472284452ae91dee3bd85cb13511dee55e838f1572519c542877b109621343f693471aae29042aa836902fa519472f826b01560e14145477b871e2ae43bd8d5714811dee55e855526ed1a6ea4082d4871f0e3c4d482b70d350e3e2c48abd05e20ea447688e901a2085c971826b0ef64e145498a57287a09d45428367071e02ec3eb94868ef70d8c17880d125c609aca1e8a8507220e3e55e8a411a0e51943bd8cb085e30e3c55c82f10d37168454942f191d6295c34d8a412d960bc234dc38f1572193454f86350e6e1cbcb6b8a8527ae368a178c69b0c9a2a7c2ae846f0c6a0bc41bc8a8485e3193454f87590d360d8c2c386372aea223444988970fda55ec439880727ba197cb2d82f10c0a0c6caf08a788d37193454f869b15261d64ad48abd1a622904b65836b1b621574a1a8ab520522a14aa89575015622343f6949b050936c6ad48635157934c63268a9f071e2ae434d8a932b522af439b86372dae2a1431a836708de34c415b89a901764e7c6d1d6a1156934c69c09725156a08242b181890b2e26a234dc38f270a2ae21c7c38f157a1a6c2a88d308d371a6c2c883631b620e145494d318c9a2a7c23987570e5e34c42ca885110ae4b2c4038dc91b462a4a6e4c38f157a1a6c39b941127460d9c52096d71509368e1c78abd0d36193454f84730e5e4afc9ba8a411352372cb6794a29a6308041068a4127b22a4a1c7cd311482368c1c7864d153e11cc3ab872f0c6e4cc455a81cd02b22a120e6c40f0dba0604a248cbd108a0734414845a871f34c4520869b0b220d8c1c78db1152534c6100869b0c9a2a7c23987570e6e1cbc2a9859510ae201c6988a9328220d8c3874d318c9a2a7c23982010eae154c2ca88512596) (q (ReplayFast.packedGroup 6 0x103ca2a95eb104e20944a488431096145447c8383030e165c2b884f312ad145644787191a5513ce1e783d3248a0f542579278870f058407994b112d10586079896902c225841c3802900361dc405f416181e625a40b08d6312ba0e1c0558023125222dc29c8eaa82c30e1c05588b7004624a429a81611d5625821c3c8b701e625a43bc8961070e13cc2b7888a89e7008c45783cf07a635f21c3c0f312d21de44b084f312ba008c45783d307aa0e1c7d985151f6d0e1e3bc896102c2008c4578fb882c303cc4b484f312ba160c01188af125222dc06383a10a6a15bc2b588f912ae11f40fe817f01ee525c3c38789070e4d3c420934712b24e0c0d188a502c209ac1b189492e5624f23bcc8b7004624a49f985351d5622dc079896907aa1de44ae92c511151de645b88d50a26008c49488b70a6a4ddc425934f270609ac2c880f312d215d43bc94931291235607989690ae2222e05888f88ac30f4c1ea97b681e718d42b080f32cc223e22b0c56112c2235429a888b01e602ec47c48d58ac2258407988f927ea257429d888b01764fca445c023125218fc45b88af108b082c23f93f68ac303cc47c85610ada18d44ab83cf07aa496a2b0c0f311f2517c4ae854504260f441e9859f0e5e118c31a927312aa4a4422b9280870f0554a5f40f381e60e1c4b082010e9e1574011892907a60f544aa964b0b2a212c4268825268e21fca2a956912ba513c4a487d70872515a1c3c02312520f441e9856081e7008c49483d107a60f5407983691292513c1c389550ac351b4b4488b6870f25742ae80231252103c9c68845105211bca2a40f3804624a41e883d328da22dc079968912a903ce011892928da22dc31f874d0aba0f4c1ea8587286a2574a2789491962223446a957a8047504c01180f3070e172c4aa88f912d2161c31e874d0ac2222c4a486db0aba18d4658846f111a4bc4abd896111ab3b34b1c8964911715841c3802301e6172c4b4941312aa23e41e983d5289e50d44ae4561804603cc1c385cb12d223e41b496c912910e1e01185cb004652c41c344f38ac2358a1c3c9612826255423680f311f2154c0118387129205f410083cf07a63fcc055863d0eae22ec0e6884d12ba4d1c6b1856512ae52bc46a4387ad5650f2079d42b004703cc671888b11ea008c4788335078a23fc2838c6b1201008e1c393cb05d6008c2de83d107aa4e149ca93d9066a1cb412a929d09e6528c48884fb122d23d64628387272a0cd4464488b99c603cc47a888b0656380c4784905a59621442ca48f591ea0e1c9ca833512090c2e1858254a99b084442754c981561f5a4b9c50709fa25cca07896aa97f0f441ea84ec99c7065c67154ad879e0f4c7f954a583ba0f02655c211070e32aaa51c98f11ce13fc4c144d9879e0f540a784d8a9374a449289495886249ea801c369200551be27e88c49ac70f4c1ea8d62a8b70e341475421a84252544474ecd87a20f5434c8697127a320c4ac428585860b820aec6872f110566139828481e722dca0989550c7a11dc06483cf07a20f4c0ae896104161d5c671815912d218d42a88ff3295202ac30280f300e210120acd41312aa0f54962815912ba252429c81cc99c700a41e7801b07a63b320aec8b712aa00a400d83d307aa51bca2d877111f202fc0ae895d0dc61584295415d916e02c431e847701920f441e983d5081e05fc6718e6711aa05540ae948989da2562a2dc8b712aa11dc4b4863500520f3c00d83d31fe649fc92a80bf081e10bca2d895ca8df080c46a545f8ac64fd2a2dc5632521515e1b49574a82719341e883d301ba11aaa07c6a52c054fd60c494e0a7e70f3c1e9885ca7d3141c27e93e912fa1a944bb53e989fa580c4bb52e181ba4b829dec2c314494c46a879310a777060c0a281c2a76708441c381c2a73f11e431a93f6a72f1e2ca6f435386a60ba27d1cfa32b2d4e4632c87f4a7030adc5ac536186d2591a998c3672ae92c4629c85530a962c42742c44b08663a12978c55504024fa296ec5510a962dc2481c9030566242246dc765070a236a6ecc9cf056a2cca6e5d2af1b960ad46ec52af948a0ad44ca4e1b9c360f0a94ec1df03de51ec1e1524b8a0e5bd24e3c47d08de271a915cb5b169a0d9c5c249cb89fe272a34fc2730d3d438628090e0a4071a9caaf46d38eba1b4a8fdca55170214145b650e1949e141c5b750038e9e1554b23462da5ca18b2725c2a50511283e23c847d08de283a724c2dd051d1eae3d590e3084e43ba3d5c43d1c91164ea6f965d21c100ae1fe951507f6397c0228593004a005c0158ec300c60f443d58231095612bc26284bd0f6654dc40880fb1c96196c80151e587220b9a8efd68f0f4e13fc11951db8b3616640f0872f25c547662189208a1c34ba415450c59136567a835c7632849411e13b8286a0074a7421e92889fc3265415b8a4a805700ac2c94ed399be0de4ba34ecd817e3fca762cff3014e0a22761d7052e0e438c2e890e09c9f0e141474e4b9cbe393c32b8e4b251e5be49444e4fa5164a5494893bf0372393a72fce5f0cb654f275ac7a7046614143174eb3846613f4b474eaf9d5e4174261906a9d5f1314263922a9d37537c9744e8f856e2d4a743d1852d293a0624984dc9cff5774b9e4e79966a0ad44e84e718e6e0aa2734c7611a01368e8fd84b12405312683c84bf20e5) (ReplayFast.packedGroup 6 0x1e7c11582e5026224ce2ae93d0925f22fc492822b044e0c6c4658323063a24bc49b4571845615c418d96748ae324e42b8891f0db622fc49283670eb208ac1c8863505ce053c465892b040a22443ff887f0aae1c1a497c597123515c6115822906fe15c2494c479122f154ca0349118ee224ca45fc3852e3d1fc698c87f127b91c660c988be8e1708ac114837d06b5167610b859c8e131c2c38c870891ff1cd43968371294a0d7247ec39105d114a600d852891f31934b2e48ed8bee09749d648e780361cd4bbb8e8291c70cd470148df8c7a207a46ec1b911af027ca2346078bda175c30348d599e640f209ccd45008204e23e5d1af236e40ec3e590b491a323448c591a7084e4642468d1a5236210bc8c648c9898612c492c48c5897e12f4256925c8a87150c2ad854f18f122fe11582290dde0d82457c5330a5a1b8c2be488b9d1e272240fc7591bd91f9e23e846f133d1de630a83390b8f023413445c3867632ea2dec63f103e5b9a2dac7e70f5d15be3b195fe8a2f1a9c18b44e7a972574226cc05926151166a428ff5249e10e47f243d586460814bbd43d385660c7c98941cd8a7211b40e643d1ad5634ea1e7c8ad08c50e0e417887b2ded0b8e1bc802c81e720ac3fd846f081e5d2ca0e40cb86f65372016c2c305c500a61b493ce80475adc426401b879e0f5401180290036135c4b0401b8052006ca07895480530f441ea801b09da077c01196030e5a167ca0783cf11ce263c28284d712ad006e01185c70b6a170c2de80290196237c4c1801b2aae13644c3850512ed006e01183cf07aa135c06588fd0b8616f42da85c711be008c01683cf00360f544bb8153026e4aa483984ad20e1032e01180cb2c9a4ab449440cb80460f3c1ea80cb11da13dc26b88dc8197008c1e783d509ae13e43bc4029804659344ae4023915e15bc22c802909fa231428b8383117e008c079937f1191008e2b7845909fa11cc29a820d2f3621349a388af295a02ac1e983d5017624bc72288d1289e222c0bf8022805315bc22c88af122e52b4014801b0196244405f40cb915e15bc22c88e7125252b429a8383117e11bc05d892f03f6235431a89912a3a1594079888b02fe103c06583932d5624d4273943d11fd235645788e70ade1164a5680bb125e07ec49480ab0a6a0f4c1ea88d5289e15944a889910e9a50ca46ac8af0ade116448b888b081e238c65b88d4918b13ec27e88ec917f25c44b988d6915f22bc2b78459295a00a400d88bf017e065c46248bf879e0f4420088bf080522be83589688adf503c47c83d107aa13b40ef8c832c061cb4a5681bd0ade07bc39e83cf07a6100420180bb2762097c12e83c3055a22bc8b79175084e45ca47cd4ad0052006c47c80be927b4d1c72248ffac7623fa47cd40f07a20f5427683cf2c56100445fc08d1611116622c80f311f20e3422c80f311f21d8445f94ad0052006c9ba80be91f322fc47c94ad0156260c4c4874f11fa080429a83d307aa15e431a944f2866253247cc8bf08b203cca56802900361d9c9fd80be917f2504a5681b913064f044ae44599292116447c893d12ed116601683cf00360f5445f898908b2260c2b5897702a6409a22cc8bf131223f44a486b5295a14d4014801b12ba159405f897f07260e0c22c896a917f23f42e185bd0b6a171c46f8205295a02ac29a83cf07aa0dac4bd898312ba22fc4b584dd026211ccad3497b929225a6a568029003658e405f49498b8616f42da85c711be261c282850712ee260c2b5856d129226224a0c56d128225da4b2cda3098612bc90d49558a0625524b0d3e911b925762c885c70b6a170c2de892912ee140c46f49498b8e16d42e185bd11be23f44a4898692031d64159866691c70f3c1e883d307aa238a462c8c511da13e448048c589ee13fc462495988e618f4a544957a7d225ea4aac50111d92316462856d11b924064be856d120125064a0893d8b8e16d42e185bd127a237a4a4c36b03fe1d5429a85070646260cad6855f100a1ffc4bf879f0ff621fc0bf81a3271a10e4a78494192ee171c2da85c30b7a261c28288de927b140c8358982925f51bc47f4929922e25ec27e88dc922f13d427c88e6922325ec47cc14f278123d631f93f691e32f7c7ee84b11fc9238e92384e5248123561e883d307aa439c27290ec919f11f453c48cd8eba340245fc3d107a6500cb4488be905b02c40cf464381623aaa28bc3cf07a2100c20086152761139e1e883d307aa48b4272923088b305fc100882d0047171c2da85c30b7a237c207846d01962334011875b0b2a32f44258721104a210422c84e50a2d032e20783a128aa190c06588271cce210c2738516905b08040bf8583079e0f5427e898708da137409888cf004603cc497833728aa032c901882d1a2a2502467c46d081e08040bf875b0b2a4c7c425879d016220944a688bf2ad25aaca1e892e8adf0c6c2b748b783fe05fc0d048a58db21d44382488b91c613f44c54789aa1e4f723bcc4ff12f9165e35383128ae3061c1ac456f8782233a10fc21f0bba186caa982308ac35aaca0645158eca0efa279c5df19090e1e39a872b0d9d08fe2f7823e82c31cd438740f382c203cc1c1c3d107a65a22079c38312ba03cc4b4856103ce358c2b28957070e25841e883d509ea52221c1c3872c9625544b0816101e625a401189290a72)))) (q (q (ReplayFast.packedGroup 6 0x10c3dd4e7789ca4c3a73ac03d2b15396e2f096fc9c6f19bc3388d6d1c0e3532700c1131c0138d60b98175193d37b60208d0a9bd71b3c0354da388ee30fa6cac14f276536263c181769afb16242c7817319cd31ee02b805918f520e602c883899db19bc3388a179c7e381c6f548219042285c22084351ced285e74484291d4920862c5858f26a6208467e84431d492086220844d19d9146e50b93f9136d113e0bf840f089e2084412884108b61c8428d4d798aa23a8251ac73d0e5e1b3a47fcd95146a0d9c51b42ef865623fcad983150e560bba6b2c0472975358e30a86d09a6715444044529872214a2692cd2514c6141c5de4d258a02140c5354d15a3f64384680cb6f0a06295a675d49f25ad338e6718a9f09f62a62671c4fd1c6920e62728173022a142c41c876d105e34ca66bc1150972122a664c63f1305331e2269194997b11ec656c551280d2a8e3a686351545320ebbf872b1da1316631a97228c87154c3214c19891e13b24c2c0b11f6901ae59d8eb11309019e035806697bf183c30485cc96131d5ca0a4aab81624cca54dc1930dde0de4b114a7983261bbcab084a506b928ce2a888ba87131d841c4871086c35894161894d06c1287e06d802e86fb0df464a437b817a02dc384402d86f600b24c8c48f29f6159497747a988fe082c9f340018002002c09f43e78f520f9a4c7c6e30e1d262e3a6863529e1262626893a4930f157c2cf81df29f5260e2a8939e82ef00d466340ef81de05dc03e401b80363b4a4bfc01b29c5207600d881c81f7006c07d497d8036306224cc01b0931106600d84188dd7006c375497b80362a6a4bcc01b2f45064600d819092ef006cbb74185803606124b9c01b2eed1a8e00d86a292e3006cbc3496f8036514a124c01b049125b600d8eca92d7006c7564969803651c24b1c01b2ab5091600d824492c3006caa6495f80364e3a4aec01b2789255e00d944c92ab006c990471780361c5a4a8c01b26d9253e00d9344929b006c963470980364b22040c01b010100be00d802e8b9b006c2e6441d86d656b4a2e870881e7151431e86350e9a1b6407988950e050f3697483cd083a5e3a472d393015116fe2e485b70b8a16fc472494b808219c4ac545978456089c197859691571d3445547c988821f222b8c7510ae1232625f88c892931d4499849018c7e24024a1c477199125061b58cd6927f1b8c9c442d18b920b4249cc32f277924de33c8c58926b00f442a49338bae5182498c20d12f124be104977a925b058c50f492b86fa5caa052c0a51a4924960528e36923f0294656491b814a3a7a488c0a51d3123ee0528d6491e7029467548cb814a3a8a461c0a51ce923060528e92917f029475348b9814a396a45bc01b0522067495a48b5873e54ca459c3692da522c610093cc91570ad49954157844a055a454c3d72e11229eb7897b2903f0eac51942d18d560b423edc5592e651c6626397208e171a84b0846f9863a1f6a1e0d3f12b450d8639a8318869b473c09d8fc08693034c43743478ebe51d219dc0371b110a6634c815b0742160c0c081db2a661f8414c830085f710d47b042f9aa021652001c67300061be2177c1df07810aee19d851484730844a4c419d833a08e4af9870a847308e40ce82bb0456089c11495f32af20a9c455873d0c6e1cbc39b80c103d20784a7b83612bfa1d5c45a820d116622c42c0834705f20e4c46182ef072222a2177c6db041a0e7c2c0817d0fa6155442588090fda1ddc177834c85f30e7c1158227045247248a482f922390aee15d819d044e08a4abc82a70e5e078417d952312110bee0ce823905760bec1a48d7911a6141c30a896286930ce4b7142fbaaf208a411382a703c2547a15dc239041616040ce82bb044e08a43ad8719056e207ca0483492af20a9c39e8637018253dc17d893e903f1c6415b822b045245941a091428e33067411c875b04160aec11582b7068e501ca04834912961c644b6853d0a7623ecb0689748693200c439880510561e3415b863d26f21174333807107c23a321a3c22906c60a1a11cc239033a0aec4b789130c7a161c1158227045257ccabc82a711821c2c39e872f0e6e03040f481e129ee0d844a1894f05f657f44af42fb873e08ac1138229056e1d6410491652286443c17cc34706920be417d93b48f9310d42268fec8eeb18dc40f40f9819203e2385c239033a0aec3ba870b11811dd611c819d057611fc23b896e8e1711cc45c469d8aaa501a2b8c3672ecd0aee06e864d155508e60ce95f32af20aec11c42bd881e508215dc72f27f259a41148dac843b087411cd69f2cd108761c8971e833b08740ce88f312220674479821d072e08ac17388cb029e140c495419d843a1c2c48f88bf124a1d6411581ff02fa0d941c982e705c204c418d83b3100a1e7c0ce421d927222fc492857111e60dac0ff822b125e56ac402879f043a0b9c0988239123e1c644988549116d08e645f892506d607fc0be819d833a02acb27421d927215c4479892f06f2247c49a88cb0456089c10e891b151e0cbc49684ff126d087645f892503fe56ac3fe87ed28ca4f7436d817d0ffe21fc402879f10021f741b58759114e087415d82bd02b624cc09a855d03461c1c996809326b61f243e3869d0eea08e41804933917e24940ff95ab100a1e7c4994935917e24940ff95ab100a) (ReplayFast.packedGroup 6 0x11d603b948288e701dc9d5443780ee1c5a212c07726cd0e5603b8950858301dc973427f80ee1d1a0fbc07703ed0886110827f16da13f45b4427f8a065ca2110ca4f14a213d452a41ed8d461b3a04ac5d319361a3a03bc1ed00ee025421e84271d1107b603b8095087e10f472a8cfc83cb018412e9426812b01dc04a8cb71acd025603b83d7193d01de04a807707f60ffc67b81e51d52397475281ed1d2a003e2e9800e83db025441088bd0b12162c73584cf1c5615cc2ba839518fd079604a807707fe1cc439f86cb19ee16242c786551db21afc09fc4792e4d025604a87310b12163439f858f027e311c54e84ff18a62f94365413f9c7201dc09f8e2d00c63a3c67b86551c9904fe22b8e331caa39342228cdc812b025471c846d00ee1cc439f86cb07fa38b436786b5193e394c676832f11da363471d881910da1a3c2f08d58812b38e4239858d0b1e338a03bc1ed03ca01dc41088bd0b1216342c78095095605e465b82211ca6135409f850b1559088603b84ab196e208445e85e12ace35c40058c7b00b2564c67b8c9107f2135468d40958e7e079418d87310d9e324a03bc0771a06323c0f2831b104222f439885890b1a1cfc3678d7b00d63ac471b86c309aa5bfc6ac4077991e04c403b80951c0e285c6bd4095991e07940bc80771cc6356401a81311ada025408a97190bb61e442d28e931b6501de647803503ca05e418d8d871ada12cc55987910f261db4417877f10761a2403b8d7a83cb07940f6ccc503da323c2c4858d0442322c2638041167609fc338866f0d7509feac58c8e8443323c2f081ed104222f47358cb30cde12c4110868f11061ed46478821117a38ac6439303197d08862c4858d167507b664784ab198a07b465b8ca283db323c2f084ab104222f426a84cf191632cc020866f022a07b424584e5194e0fe421241ed8956208445e85890b1620dc417879910f64bec70596f683cb10dc0f68c93095610dc0f28821117a0b0411081ed0b1a09fc55781731a7d09fe09f8d7b1a1a09fa09fc821117a133c75d8d7b1a7e0454272803702e604fa160c1e5104222f42bf84ff08ea0b042678ebb1af634fc08a84e5006e04fe09f8dab0f261dfc08c42c183ca15fc27f82c108eb208445e8e6b09aa3aec6bd84e508e915fe41088bd0b1216342bf8aad02e634fc110c4d5044115fe2c6858f0a0e142e54c846d1d510b066bd827f9ca634fc26e85e32786381c70042219a2235ea0fac4030bea185a0f2c43703ca0b6416e813104fe07b441088bd0b121634758806b09aa053c0fa8d811a9a35646aa811b007251a49cd85df1016203c085882f10da0b04ac7822109fe13ec51f41f5806e07d4212ccf7084a1afc68541f583ca16342c481ed00d6208445e84d51cfe16242c68eb10e8607d419a825b196e333c6e241e58f0209fc0f6874303ea16242c681e51d6201ac26e8881006e1784687833504621ec4436868f0d7e33dc12d8109055a15fc2854d0f8b1207b42c68e7e9103340c6b6803502e6045404a87910f2e20bc440848b196a13946ae83f919ed285e6878d4c8f03208445e858d0b1207b4735806b099e1e0450b8d0f9a063564242c1730909285e0f68781104222f4735858d0b1201ac2678eb1142e34360b98d0c942f16240f6858d1d62285c686ccb71a2d285e2f085890b1a3ac408995928f03208445e858d0b1201ac2678eb11c0e12046a68cb7142d1ce62d9861684ff07b441088bd0b1216342c585a50cd638dc338866f1a4e3434758806b02e635c413f84a9099e04349e18cec84ff349c6868173006e37dc6cd8e0905ae0c1413f819919ed09fe39881e504b60f0c19e41ed8e721cc40f6873f065e0ce469087810d9616943358e370ce219bc3048d271a1a05cc6b88d2d1bee366c11582d71a1e3af45ef801f04fe0b52696c58d0b16381c254970b1b0534362c6858b1a19349e41088bd1cd60b646fb4d21904222f4398873f1a42349c69f86cb1af6183c9f18d109a4f35f47544d218956327c7078d2c8f031ad4398873f0d9635446a184ab0962131c70787811a4e34842158d388f0320843c088bc9b03208445e8d6d1cd6340a6a1cd431ace3a646be8d029a871ad46a14d51993e5bfc6ac8d43806e562a682cd051105344665b8e52993f208445e8e63193e394c69f84af1cd63aea64fce63104222f426184b11a2e39ac71f47819cd6350a21bc437193e354471a80371a2238146c087810f2a361c70a8115096604fa6c3c821117a1cc42c4858d0e7e133c6f54d81806e04642088d869a23178cb8c8e151c0e38942428de6886f10dc6884d71806e39f221bc821117a39ac70a8d51086e36047024437904222f421b8e0d1c4210ac7084ccf855a596264dc86510f9324e2c4858d00d5176e34487810f0a1e544098ab307b2176c69c4c7f904222f439c87310b1207940f6858b199d1aee2c6858b193636e465944759ca633146d5803708ea53ca2bfc5890b1e339ca8484ff1bf9142eb2c8dd288eb4d6408cc03700ae01ea08bc25b1ae101de63f866f104215fc6498e9300b24e2c24583e50a1601dc35d81170232032423a820b27be1652751d35902ed3a7e4d389a309f626a274cc8211a8222f213fc27f06bd3a4e6b684e5192502566b680951a053a3e2c6858f1d1b17d41fb4d1d89ca0d0673b8d1d2b1d000e1a080028f77)) (q (ReplayFast.packedGroup 6 0x4adeaf9821ca56b147c26785b1084600942d984a6a563022c042808d043a00ba239c23708e50a6636e82988b7b0acc2de4d35897634d244bc63f112d4aa615b9768a53b0da4a764961ac422582939d03322de42acba1917ea4b306cc0d586baa49f02ac17482e1035e06a434186ba9f9754947e58b12931326248ba52478aa615445695241802a4ea28ecd241087a4762920d20b084e484a918c09d050636bc01782d383160b4a849c14f288d363625e8d8c9d3318a474c801a9893346c6244fe5a1263f92916cd9104f658026c6c4c31b19486eaf38a5ea42f1374270856709513a26744806aa3fb465c8b090af129640da8fdd5311d3d47b622391b08fb333443ec82bea3930c54b10894c98a7314c623c4ff188d462e8c58fbd28023ed28c5d18b231a112c8da518b888a10fc8ca5071a0e245d2849d09308761104900514989b60f7a876cb6f16a60c8c5274ce388da338a873cb5917020c8c52a4fada19632dc8fc4989a2e610b47d645318a662624298496fac4225ba870c533099e14c2849d21323f2111c9075071a2fa10f48b74be186460c7c53d4945928a2f82829c393194d3fd68f991ef087a47b2169d71f05a60d7a7f8ce7f1a2a550c27783f32aed3fb6aa18e7e9fcb48748fe843d241d3f7609481f6943b287473f4e779c6a44d259fcb3f149d3536a978e7695fb020c4ab4ac395fa2b0a5a7cd4d14b12bf657e836b06ca2d3a561cad315862b127e5c5590aba319a7e0c18b12ad3e5616483589f1707fc61e4f7b86ce30f27b0c6db187b1d4461e4f5f8e2a263c2ba4f358dd619fa78bd679003a5952169c27b05a60d7276cc5c10c4e3b4e708827e9c1f383c66f4ecd8e1213ba618cbfb18623072219c4331dd210c47774433889610cc7b6459595960dac5bc40238e9e008c2ca477b8ef609fa765c23700ea0184a5c88209917096c12c8c8a9d7758a40838319019a08ac162802e9d631bf47bb4ead88563d6a754c3ed08311c4e39b87129d4f05140a5802e92f31cd44bc4ea59ebe0afc79a447380ea11ca10fc3cb043d33ae6758a8e9cd715447354e9f874e253401781f702520c6274cc1912f5d3a5652a8b59063a2d0259fcb53063a2cfa5aacb5516b13a4e5bc8a5909fa2e0a747c2c102a53a2627084dd035a148c2bc4e7d96b22e045a58acf0eaa58da73bcb7b0a8e2b3a735c55d159d176e2ed97970b99398e0218f8a9bfb05946fe4603abda173435686029cbb42d48c687f9207539561628162964728bc52c8a4b1282294a29bc5371645394e160812b09b939362158ff09c7f253419e4e3b9f1212dc7bd4e39a26a5c0c8934e3787e600ba71ad123086244b2719c173203138b62108ff29c5719c487d4e258b823842710cfcb2ac5386e4c7857c9c2b154c7504e118be61aca521c8ff1485383e46c93b89bdb17b46f64e0d8086403a705c5dd2e1d36ce07f8db29c1305d40bc8ef49377080c4dd4e0783de4bac1564e059b060982700ce7f1a2a37f624984ec893f4bd424f93e496ab292c27e8b549bef5ab42bc4deb8dda1ba45ef4de78106510a6e9ca692c7e2f326e2cb4b0db62e0a6d9c0fd058202026d5cd251775366e2ef85e32d9a44126c6cd1b2125361e6928bbb14d214145e64d838bee162a6c0c58d09b935f616b82dd025d1ac6358874292f318ac4bc4d7b829200ba6b3c7351acd35b635186ca9acf18ac68b4d0d803a34326b2c4730b1535761328269065a32fa6acc5d72ec5333e1d482a925c601946674d5580ca09526a8c31705ae0c622c4c75d0b1127064ca831d1381353618e8b449a0700ac2004ccf88e60952227c547089d1dee3bd86ad0b9930d66678c388c070fc43014be197c2340c61a4d43840e267269fc0e900f934e60bc81751e0534b637596309a4f04ac9d04d23ad26420a690cf931f3610c47ca4d1b898a131c26092609a2f1abc35585cc90a7214c74f4d118c4a09fa687c77b27713436012816c9a070c8454840df83c607cc08440a18142037a5c7cb8f063a29aa67ec1e128f533de081947e99db4ba47f946d3994e1cd43694cdd9e2e05cc8104ccf97c60c8454a4cc5ae3e07a40f08971037d0c2e2ff830a997f36942034cb38646306a653c75d0e1d328e0d981ab03ed327e12d93c885a70b4c2e64c9baa26363a649c7611c35324616582e0991f330c19e4c8b98fe1022644c215020d321e1828da498ff0cb46d24c7b824200ba380c6fb0e024622608c05d2bb52f9e1d282c90b1e00ba5f2cc892ae12ceeb5583949567078c0f981068a571bac2954aaf8e6e19fc4af4791822a2acc2728db30f212ab6092816c953b307418e8be695331c0437f929894eb29d482984cf20a929d626a84d3242d285eab08cde92db1c2427645318dd614c24aec4e5022a19bc6918e7692a30b5c14748bd8b3616640ef956c910f4cec60891ab084e46520b1c163025d22064bc954285df0b0c1b882ee90f753c4a0d93ea904301a403281f68f3307a49a892b70c8a11a23c9c5d325a11e062ef88868e8f0ce43684743865a25b239fc421083e189429747318e6205e40b990108e633c240ba8ef280ef1774117406780ee019a38bc07729751aee03b8d648d3701dc34d467580ee29d22edc0772f21163e03b96568b1b01dc33a458b80ee4ac22c4c0772f3115fe03b92ce8a1701dca40412b80ee04aa27ac07712b9) (q (ReplayFast.packedGroup 6 0x317c041890f1b963804aa2889b1a06551404480fd01fe36f446382c12e3e255a700cdcb121e022462f80fd01fe020c1d382c12a8a255cb8f92b71206231a6e5c90f0112317c07e80ff01060b74b8f8dcb067a0e8c6474dcb921e0b74b8f808918be03f407f8083074e323e1608956921f340c4874985811203f407f804707524adc4c2809d005e3534557c28305bd0c2e647940d06162aba487cc5f121e372caa24de59a9a00ba6e5cc5f121e172c1d1808901fa03fc041832b2afa02d41c2971f12ae353414393a5110d35360928fdc921f022462f80fd01fe020c4878d23118e5c7c4ab812b1a9a226c25cd16f0972330a6a6d71f12ae0b1416f48c7811202d407e8047050641c444d89610e7a1abc9719429125a255c48a88c706462422487cc5f011202d407e80ff0106011c19e83a7121e5c7c71f89571cf60a1c69b8886921f0cf41d38c5f011202d407e80ff0106011c1c982d7121e38fc4ab81f71cf604ac97b88870b5647ec39693fb1d11243e1138a8f122a231c27f890e9a470e9c44d8dbc9a433614688c047035206bc38b4cc78112011c047806100be4eac18b4cc3996e42aa644c2131b09317e04480471bc930463b18c5e957313f45db4ab39a42348c21c844b20d9262698085c11571261615594b283070e9c4a68e7b03ee060c2bc444988923ebc66391908893261422384491f7926168de844b1f7118963108625084a2c6238dd2410e3610824bbca352c3923963688a351fd5212671884e08e3700aca8997708dcb18846884645acba2122059c4790165180e18d86d08bb70484b6c418d88ca118ca8981e103de3862083c6e50501033619e8cf48113063404180cd031a022402583fb2726180a066c18d2c5202241fd85db00fe58e41ff871b0da20c6c0c680cd020e083c044804b004e009464488e507f65a24322828f04ea0d8cba496f51b1e154c3e4c80916a91c6e0c680832c5202241fd85db00fe58e435a93930c8a012c1ff9669051e00bc1108e7502921b444a88d7d1cc6133c3e4871b24f610e47fc471b888a10ac7f745db831a020cb148ab30c8a022402583fb12ee009401380cd11ca32247368d1507b659f413e96db0ed2596438d85da92ef02240c6804b12ee085c73693fb0b4203443968d190b7250a475d889b067a25ee710938a92ef0634b14808900960fecb348e01005d1916216818d2726022402583fb0106180eb3493b2831b022402583fb07fe023c02e818d0c06393ca658cf28c0710b4a6584690b5910b63018645085a3ef2322c44508563eca301cfb5234a10e48da418d8112012c0478061248208741ff86030b420634bb68cf32ee23f84323850511160f6c66192d121890636044804b011e01841fd9241031a164c02e897708d2191468c49778b5a063604486030b42012c047806100be0ffc608818d1312226c18b872d284a4c8456889c7130a27420c6c0890c06168419e83fb07fe25dc0c684ab0096023c608806112a24f34a9849778112180c2d0833d2482012c2d8895112ee3462301c08912f64cac6e5804b011e018410e83fb07fe2074301497b8112012c047805d00c2017c920821d07f60ffc99593cf031a49dc73f8ff1282e25ecaaa84ed0e5a1cd420f889b099e1c347018d4d2f254f3e04483fb07fe012c047805f00ba4cac92093ce885b10b48d553cfa79e1194a8984690c4234629e7c18d043a39fc4bd92d709da13c420f833d099e1cb439a979307124afc6a6532b87b634526e5cdcb1cf1330e047806100be087419e8cc326554f363968599099e271c68e53c5968e0acc5954c8f8b96323c97a4f93808a3e4a9e1c74d0c6a4d829e0c5e71ad94ef63909462a6eb0cf49639374a76315f4a9485788113393c8c5802b265a4ec4044808327263fcc9d9d3af05114ec68c5802b2ee20a24676d51319d94ebe97497b32a261cdc00d53ab8e7a33ca9d4c9d11b6a2d6a9d2c59326cd4e7e6508f9304592126424827ea72f47f465b900f215251f485f538fa72e544a9c6c57b1b7213729c5cfcd242610e49044b4f969e2d721aac35506df0dbc16a424d84ee09329c4c6a712c149de8be91750caa45ea7f5c3fd2f653e6ea8992e89bcb37940474e7589560882731c02b07fe54547318e75007a01047cd4e759a1657342d392771cea3faa731d095254a252c8f3403f807e398a7c9c03d00823e4a9bfd03b216a46dc8b284c712954db68e09041217a37b488953679a6e073c66f4c8992c632229acc73d0e6e19fc4b54977a59e490404789770e7a54c239cc5bb0e712cf65268b3d063a2d4299dd33b16b94d461b38b4aa68b29241b38a58a6770acc59b533396922d4c1b38b70a6632d4c5b8836b159112e68b79033097245da996d2b712054caebb8895f19e7490496789772ee12c5e114812d1b2209e40174af195e22c5c1b38afa91ab33cc46a84c7237d3476887919b22ca34748d74da388fe368a990d16322f61afc8bf52fb92d611a297ac95f05594bbe18682e4a5cf53f44b442abaafe0184abe80d10555093612685cca5a3345c4b746039cfe3454af6895f0c054b3e00b93aea597138426e855f09511806a4f860107814b2627f8ba8a58f0e1419e41bf83be06fa472c0cd11c916f623785bc912f081444b498b8a8a262a4bfd57912fd20762d8881c848b4adc1224955a56e2552962c4772809) (ReplayFast.packedGroup 6 0x47c041824d265a5cb4b7a8e751b1e03ec27e8df31cb20d04748424d9b1e374208fc05d00be0ff40f9874508d2078c39992ed07520e8c08f41b180ba017c04480ab07fe050208fd771019b283c6e8405f8112063c02e83ff00be1714b8f821d256e2c1c08f82dd070a239448180cc823f017c02e8089031e0ffc95b971f070a240c08f412b88f2244a08fc5c5049a34f444340cd8842221a02fc089008e017c07f808f0612047c044804700be03fc04792cf00ba0ff406681df00fe0ffc18583c3204e4e8425186790b82361407f821103661c6ca11411f80ba0ffc0448e5d008e033402f80ff011e0c2cb7d8d8501fe065c0d981b1249e1b2423e84790a35017e066805d01120ff41ff811f00be2bf40958e530dce50dc110418388f22bd202fc089008e023c690805d07fa03340448047011e017c03f8717259e0ffc0c182a11b0a062425190272796222a150c05d07fa0224023808f0e2e0ffc6c281ab0f3223420c1c05d0112011c04783ff054103360448047019a03fc0478183061306bc6c241838112011c06680ff011e4b3c02e873907fe0c240c185e92742409c1e1c3c3111517a60c18089008e03fc047805d031e0ff4aa1873d19e60f0e1088d848307022402380ff011e01741ff8183191201aa0c1d6fb03c2077ca0b8e5d19125cec67840cd8112063c023811f019a0b0457e8d21005d0336044811f00ba1ce458c818f07fa011c1848183019a1684976859b0e5a1cac397875f2a8611a46798d27267a020c05d821f0af503361848089023e01740c783fd008e033457e812b12da01aa066c089008e4b3c184805d0e720ff4066806a831f02d492041838112047c184805d16320ff4023818325da166c395872f0ebe11a499e818f010602ec57e857b0256087e0c88532831f02242cd8047043e023a0c1c05d0112047c18483fd008e01ac0c780b503062bf20c7c05d01121ce41fe83ff008e49049678709282e063a184c089008e0c2407f808f1a42022402380ff011e01741ff830b89c206cc6c2430980ba02241ff8047023e394c57e808f0e2e0c240d48d8486130224023805d07fe047c7298afd011e0a86270821fa4b236120c7ce5d043e033696b8cf5019a4b1c1e182e70e5a1cac16a818f2a850936b7d890c823f07a407e86ba80bb022408f805d01fe303408f805d011203f407f8083049a0a84015963901764cb44ab86d12996560418d83091a765ecc6a6812b2e925bd46c786e70aa60b9c1b187c88543047c368808900ba03f407f8083023e0a84184c2dd2e3e560464742a185420fec08f805d2c72022407e80ff01061ad4a6597b32b020c241858956861308ac184430b9a9a0c266c7937e8543047c368805d011202d407e80ff01060a8416e971f12ae03ec1608dd51372378c6228cae8543017408f96390106093415042d18dd614ba150c08901fa03fc15080890156050407e80ff0d6a5bec72e890d12ae35348fe843d26d90a8605d82a109ba04ac4ab971f11de242448983631251018e32a904080bb0224023808f00ba047c3b292bf1b090176044811f00ba490402380bf2b02344202ec089008e023c031811f00ba490412686b5017e41aca658cf308d2283c8d9910f216a37b481d42abadaa0b52126c089008e018404780ff01fa55fc11389571a9a0b0408f824d0cea2abc155424d8112011c030808f01fe03f4abf822712ae3534160824d05560a0c173424d865e047a0b1c62d293d047e0448c5f01fe047ca9c88c7023e16840448c5f07f6011c0b180b526ea4b1c396971f1fd9087e6738ce308de314a0c1c12b12d9058e195811f8112317c07e80ff0106231c1fd8047023e4cb40b189570306022407f80fd218a0e9c6a694e683074cb405a833d25ae3a7c396873d27f634ecb2c416398be047c996808901fa03fc041957f12ae0b040b18183130a55f20c1c08901fe03f4abf932d12ae353416080b5008e472439e86af28522abca0641638112231c1fd8c5f01fa047c996808312ae03fcabf833d061239ec45382c10256353496b8047265a255c19e8163031605ec184831b016a02ec055818327f611843a4875f0a6a15ec17383db06c60a0c185972d2e9207ec0d1879b268e21043ff83b3186213fc5fb8c292892305a0c1c06b03060b9a08fc08918be231c1fd8047023e087c126889b24ed093605a92d712de1cb49fd8e7e843f047c691808918be03f407f8083044e255c160812b1a9a093444d957d05564eb4819917722be4e3c97485e90ce642ac8be91730082087a126c08918be03fc07e82270106255c6a680b5118e0fec02392d705a24724396873d0d5e4feca14940d049a0f6c035411f8112317c07e80ff0106231c1fd8047023e02d419e92d7198e5ecc39e872f1d3e4fec2df4cc7816a0cf496b82eb1cfe4fec230872d1d3e17142db822b267a4f8c663411f867a0e9c175808918be03f407f8083008e089c18283090b1e07dc017811f032216ac663d16b1b2e10ac8d98d6b26fd060e1c9818309b5317e0448047011e36144638c5f0b4202240239241043a0fec95f872d1fd9317e6b38c5f198e43126b3c089008e023c6c288c718be348c04483fb24b23b3c6b3889b22ea4c84a844d67a5ae39fa62fc089008e023c62f8d849a071cf46b34c5f918e0cf404483fb25ae0e9c92c8ecf1cfd243e70180be918f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x489a3ded4671cf102a60f381ef0151053689887bd24d5051e0a68147005d4cb606b886ea657054403552e184b60964205516b82ea05e477e4c21840e3082643cc8704c91aae2dd86ab2c5922de45b895f25c53eb68b582689a1f3eb46879214a5b753f4125873d12dd31de15a89f0886f08dc03a84368ef71cb43bd4b25964a151c63b4a01a5a228024aad3c90e722552968c6c30d8a4a5a0fac1f508152c862a98539164127d6766870913e94b3e0588ad6a58713fc5d1524f93da02c440f4b778ea6197a184c30916ee13e452b430989ee0c2263cc55d18f10fc61f884ea855f4d5c9db82aea23b418c7a88173223919261f6864908c5447686a8f512476493c88e529b856e5aca93dd2370d7e48ea739c025025e125c211424f8f164b841274253a5ca527c1294ce199c239ca93bd25f09fe498623e846f1421497e23e846f1415443e81d91b71e5242d488785e102e635c2892d125005d06d681d91b7216a46cc0da910ea35b46b421491bea4b3496426788bca4b313ac276872d2b61455693d90f522aa4a4c43a9084a49f17846b84e7b848639ea8a5c24312d1441e091896c99fb166467e859a9bdb537c6f64d738f7e1edc111914b1ae6441a920c33900b9287e23c8a1ea44f035c23451fda32632dc85d51fb941e39728fbc1911a21476604592b1239309d47444ded9bda23e24fac72d13e9469627d82b510a5462635f96dca2d709e416492b0a1af19c4862cd99045d126606b849908c9416e10e8c9d09310236046805c87770eec3b44ff1a7fe5a127f7c95528823a227f6c47718ad3fae9b18f229fbf11bc1598c149fbb03c40768ee49ba713dc4d14c798a8e31e227dcdd31fba13ec5354fdd9ba658fcb51418d99be06327d9cdeb06b93e2e05d81049de726e475dccb7195d3a6e74d8cde89e74c2c86f84f321f53a7e2c582649d231c849fb4e89916e0a9a73dc2a512d139d65c28b810aaa2b42736c0b1157d398e84d8cb72215396625090269ca71d4c33244fb89f6141c5324e318c862cd2715d357055938864d082b71515386661c82b71459382650c82b7184935b63b18d6c8203085c0804e01a9a64bb2041c083080903ce35f80f29be73274b034deda5d24d926f2c88b2eda14147f04ddd8072010c7794dcb865e1e2a345c6bf0d1536a611b807504520a8c12182751bc9349e05b8c7f817a00ba315c23700ea18aa588cc7f293d25366428f0a86832c44693834084a7119423180db04a51ee63dc894c9b0f388c1598d869b2f22dc9714d8d9b521ee4211446b82e65c62128cf11196e3d72127d49f049e0944032846a90c318fc4304a1f88fa28aa239c47304fd035e06b8a1e9af7561c2d241438c7e050a4fac77b09dd11ce239864e936f27f44db836513e902a605487088bdb17b4393494d929a0c62464c477183d15662ac855715a5231646288c890f321e4b70434196220d026b5cc2316260dac6334d67867a4bdc0354d4ba1ae32dc9134d3d97064d445ac48c991924984257929a9a4f14fc2ac8b1e9a472c9c2a08b1e9a43004c6ee4d17816203d243cc8790cc5285650a8b148ef71cd439e87410ef50d5e05383570501344637585329a1f47e425b920c95e32b1405889c491cb105c68b447588ea2bc4472494f929e1c3a472c47511c933ce1908bd297db2fb418e8c24998f0c841918bdc9987570c91186ff2439323e4e989c506ce270a4e0c9c1138932268c491870df6460a62fc0a7274931560dc944698a727144d6836b13a5207e40f8ae7146e0c8457f4c498aa2008a618cd4b1a1d30a60fe89a69843082c1008992982f015c7514c138ad61c52606c0bd016e25ba604c58f017d2fde9a28a4a96df330c8b74b6996d2293c27f8b6e961f03c49854afd84f65af213ec27d017d2bd62f48af50a0206b2578c27b0b9918c6170863105d118ae0a2843684fb027c13e862a955f11347e64a87a3b248048fb91f894872bd447f8507035923fe47f8a43152a0d9454341ad982606b20cac01f03292a367a1817320a116d619485b5046129462f283de942b13fc5874985829e0ba2037c3f300dd26067838cb71e4525669c3967722e9243631a8958921317949e449039a2e0c5a477c99513a20c8c4e248e5a8ee1732468ce0925850e662fb8398832b00740ca8820918f58b49ce46938986131482d468d82c61022160c2c12c0d169634985a50d192226911946924011f6e10296e08f93204c005888882a305446bd476592d60d2238dc821284d1c5e97b878b09d613b42ff959a8dcf25ac23146cb970211fc4e845378a86153429b41ad835a2fec1b48c388d7711642638ab28d5f5d5c82946799b1a312233ac63528ad17a62f48af1184e0da45fa41078c4e041a339c36b1f1518b696d84a39302128a2f4caf106d60d94604458d942a268427f8a188a370de4aec44a398aa497c2228fde878709dc68b43418fb62c4a185c30b068213dc27f8a8a86832a4c27c8c24861730b4546850518410c262828a5085431b2c2c68bde849b38ac86141f78bc24a920dfd0f3096e43ea0dac6bf1bd906c6ba28c130362290c27f8b0483630daca7541ad98262bfa0c7cf930461047e54684fb152502260f381be81074b949db405f836a06b40fb405d811202ac02e83ff07fa063c02f83a307521d040f1873303e61d140f880750d064bb423484f10362) (ReplayFast.packedGroup 6 0x10f485743cb8a520a6414381ad0c1a184cb8f825b065a0cd4173922d079656a44a7872d1a7658ac277965887970a1c306861305ce48b405d971f01c21da419d8d9b1dfe52e41e588ad1c1e148423a8d1109be0d5467843cbad9234ec6f687370a660d542bc8d4b09be17a219dc0b901760fe41ef9149297258acb408579275e367a0d6c529053206b20d8d71f0ebe253a0d6d71f042e379c4ab810d0176183430980ab04b60b9c16482cd025a173423094b9270a0a1c31486270a664ecc2bd81b10956137488783f924b206b447f90d317ca40d20d6cc8b270a038419d84ff035a434c66e97111e4106c6b078c8b270a03842bd84ab09ba0fe492c81b1079623fc8698be51df2449c81043cb867613fc2378bb30566307219dc46f160a2ffc62581fb11d506c6070911d11fe06c40d684ff082649fc1e5833a88273da431a840f18dd0cee93f91351eea43e4209833a8a4315f43b48520877752e405c971f042e4dac9fe81091b5e1cacaa38962876335dc811429987260414294825b01c20ec46cd82992df626047318d7700ae321485742998a520ec46cd825b050652cc1c88379066a0ce419680e1115a0eec10b8c8b08c24fec0848de72c56100c3a4872d01823a3427782990af6127428f8957033a19846cd86591fbe17548754661a14a4cdc2dfcd771ced0a662af8e8105310eee1dd85211b0d0ec605c839106f214a43068613066a0ce4196836304b618141fc83df297258acb4088d3221e0ec41dd86610af2133c60c8d7d0b7e255a330c3f901720f7cb1594b90cc2034c4539689282e105c99385bf0b99198605c83df016a19846fe924d12ad198667385bf1c4a338c6cf9665181d0ec6b1594b906c60c6c645846127f6133c3a48d7d12ae19841d8846f12a519864018873033a11bc31f86610c6a25d2469c25b2c565a0414194b307220cd419c832d01c222b4bd988d32cb237f460c89570af20d549268d4291a758aca5c839106f2085c23093fb0212133c2af8749018235f414cc957033a573c159819d11ee24ec469895b128e07ec14c4e259c4a4cf26a1cf7121ea59ac6a1452189c213746c085790a42123c7694c8b842e50c2323d28b086249e2294c1050a52191c16b94b104560ce4196808704ca02d414384090816322c03693ab01a22c5c166824507b63254766cecd00d53bfe8118eff00ae43fa74fc21726d63a7a87fd0ff261a3bfa893d06914ee404a294c64705ae0cb4132912719160994082822b0a520b5c19a833901a2090c4ab82c9059a0914ae4857d22aa23547e585e9230545565218e86a24f085c9b582872c56041413280871d3e3b2c5f385b91b5d17e62fc933ea1d7449c8718d771ec53da689690eb14ee3da28a2c72b27f5191e13286471915387e21591a69643133c1ef464785ce041414180b504ca089cb158393072252e4043829126d6090c590940d27e200bc323965d1c3e5a0c1aa915527ce46fc81e90b9228a21d48d353e7a6d6339cb4581732a6d4f9643a9282964b3c4c7b695c11e352c8639b828328191c265908b2487e71c241f99680986f195c7bf4701ad2230da37fc6ff0e0247129efd1bd0dfa46fa424c8491a6d4f662198173156508f6149805b047923964728d029c37386c2ba4e9fa9723a7a9e8c4ad097e4a329e7c47908de59ba869d0d3085643629e6ce872ea94ece3af870e951f2a3caa483f69f5f5c0486f443388663eba9abd35715a138967128644a75b34dc1274c23acda308a9afc4a505c9381670282689b37366c9af53ab844e01b401753a588f25a1a675cceb07ed43467a6930b21a1429685290a1052642d2787cf0f1e254e4e4738ca68ee7177c3b94e9786aa3a5a6a1d30d1a8617749514d438bc24c32548d7490aa65bd237ace0b217a174485d40038c3a000a0fbc2312dd207da328c6510de924c64988d42940724c4548820314054e2ea8a8cb71cbd4e268ca9387996e42f29bfc63517054dd631a89d2a6db07bc09780d6985307ec614536584f60a1a548c9311a862a429b1c43b23294bee21e8eee9d5b3ab47b14f839f12111c7c142fb9ec60bec7ad5081888e10c48404faf9ec63d6c21c8ee49e6b1afc79a4493804a124c7664f35a32e32dc85f4d438416350a296c73f0a5939ce79180eb1f5d26364c68a3694e329c45444e6b9a9e4c6a5b4c5eb19510c261848b68916715744594e1f8afa39cc70f4b279eee3ffc07491b685a7009416982808e071d2c3814b1f9cd63cd4569435586aa54bc5938545163d33c62f48d4a941333c4236847b14113cd62a98b829bef15e46fb8f34a5eb370462a40a185460282918ce8d080544960b9811896531d4c3a68b2887db0fb497d4a3faa5628fa870c783001601ea167c2cf2249416e54b847713413106620847714312f6e0289716953b2f6c54e4839896620e263ccd8520b50d562a98c788147028c1aa4afd865e4e22356d2b725e9036e06d94b687e31ab41f843578c520d5a376c6ed15f939a61bb8e68903b4adc40e4ed9865a017242ec53510b931ee1158c7a8a6308a4918429986420a6224fc6eb0a610f9e2d9849e87930f241f3401b8452006a4bcc73d12f1367e37590e09a47188c76c4be784562f9a3c8c4b30f2114de6cf85371a454d5e5be853d17011b9e3738465059a035a9a8c60d0b992f6e1918bda971f2e3c5d4534587de)) (q (ReplayFast.packedGroup 6 0x10ec2139280991b184c9a84c8983f607f40ff899c961f0b3417046ad81a21ab2575c0d10489290e30786d0947f043408a93a125111c4601b80411df90d4e17283531b211c0684c87110e011cee0bc8dcc8e231cec1fc907d0e223c1480e805921162c3c8214897a64e10623a2d51919fe52ac1ef473ba086425c32b9098868305e41a04711a1320ffc380d079087a422a37fc0eb26191a0e21c927c8a9708dc03a8d8500ca01a46514521802a027c8fb44c98d5234b225ad3b7062511a664486ff27bd0c460b3831083d752342908394819b4a6c4da406b80d632bc066806b13721ccc0f1859f2df2323465b40cd819a5be403589b9191a3aea066c06b137203346eb84471bbd03360358caf1372013406681b703d611a425584c9096a4efc75b446980d63bca0f5c28300ea01ac4dc8ca10f5a1efc02280ab0d063b1c6fc8db705263b0416e861d1c2e09b4176800d19f10336066806b1c5202ac3418ec70e661cec38883a9074607ac7f886fd1d8107ae05d8e290e661cec38883a507462b0c170833914850336399873b0e220ea41d180cd03d61c0405d855d2cbd07ae03589b9088e10ec1d183a90e661cec38883a70aa2154c2a58e1d029e28fc5758ae5112e2c02066d63d0aa23fc2035c06b019a07cc0f1893a819b074c035873b074a1ccc1d483a32ee2378c06681b9036e375c6df8711097e053c99940cd87520e8c03597710e8a511cbd480cc83a71ccc0e9406b9bca1d140f9873303c60ea41d1806b011a0fec97684692d4e0332035c1eb03c61ccc9768de500ea08dc0f8874100d6544427841eb83c61ccc976873b03d6134c26a814f0a5e037c39d874503e61ccc9f6886f141e1c3474b4de58e661d04b0a4cc3998647d48f886fb23e536866d082809b330e4c1c883851601361e068893a98e7131425e903c8a7314e42a28b829817302c78490cd219231cc84e4c0b981632dc79f8d77222d35f623c90e6835b06b41344d6ba3de48dc360923a9a9734a4b614d43811a34a606f81ac9a4700f4b6e4d1185b60c4a44fc55719611aae2ae8cb0858f0b1c35546d3a816227a2d1c66f0b45182e30586d299e31d747af4781899a1e02672c5e5175d338e070895700aa4c3266ec46f149924ce4998171261201f2666ccd92b2a13fc2084c9381e24c3262fd16d1926317c8f44c93999a3cf41ff8c92999b45b466691d700b2431c8f585dd261a03c48f14ccd87f2324e8f191d1087a47aa637c28325c5317e32d91e2981b147c69b4821a5e604f23fbc8212f191f1636d836925e10db63e287f706d9253e60692b9062d18462778089ae3e0dec044439781ae5062083c397051e0e5c38a81b92eb6325499281072e3e1dc47418610820f041c1cb87152cfa06e43058c95264a5d6cb8f87710c230b9c9d380b7017a3b32305d71f0eba182c308894e8927550c2498e36820f041c1cb8286820f34a41cb871503724c94bad80bb18be1dc469b937d020e22bc9728de523f5041e694937d072e1c540dc81ab264a5d6c05b80bb18be5dc46378107194d31be9be8b191b5e58349d391bb21da49ccae8833c915f5c7c4574c5f872e5d6c2f28d29017a0f7a62cd5d31cb10a2e994828a98375e548409073086a41b24bec70d18361b8436f897c983b098c02e4c1b910a1c32607c5e11b3208c229fc53f2c3d25d631e863f176525364a689749803051c0354bff83720b02180c301046e537a5f2c40f25892bd629a92ac947b1a9c2b749878e9a18d4bc2497587d60fd4a4e846892b718f42378c5892a75c8c402878d1056545c07b494d87d61cbc7004947a8a20174082493b80ba0422475c2dd270a23aa47fc7570ea62e02475c2dd00ba23fc475971f0292258c98a48ff866e345247bd231081523ae0268e4e91a70e8c1d3889a915f25cc653426f8c3a09ba01fcf93007d1e263c493a2905b0acca6d89008e273a146668ce48cc3178486245758bc208bc3d8886d0d1e560c33791dc847b17bc11e4533a4aa491421a92508a53111ca4a45218e5e1c4a279c38d1925137e307977e87e7097c02e43cb8aca1c521ddc55f091e261c2cf87352bad0d0601b9564867707a49b6429993de281c51686f9135509460fe882c835b0ce40d641b187160a3a0d6c105079652e412d8335035a0b641968299009a02d405d828718be06c4309860d04a24efc1ef88af068215d4a4d8715118a352c23c8d6a84a3317cb1594b92e3e0384255815100aa0fccb4080db07f209446cd833b18360eecad48d3b279e221a1ddd71f0ed2348c2e688d9148506c616c828718be02ec05a971f009a085c08480cf12c6054409183bb0b7216c48fb81b10af611821ddd36b017652e41dd43cb866a06b41968299009a02d405d828704ca0f2c26f8d21277e102ca5c828707be16bc12b96c909e61c542ba88af25d25dcc03544f395ea4f3226fc14908274eac20443cba972099405d80b505b20cb4b8f82171d3e4dac76585b902a20eee1dd8daf039e28f42bd433ba1a232dc4a6429985ba06b2128c25109e6015c8508cb7224506b619c8105079614a414c8287017606b430686132e3e096c196833505ce48b419d87152b52253c29a8d3b0e921cb4a5c8e0f069234442ba84dd2c5602ec05583f9221e13bcb408c1b274a338c4ab846f2c6e0b24600433b81c20cec6cd91bb1cba26049c48e631aee) (q (ReplayFast.packedGroup 6 0x9fe035827e940702349e349b9a9f6123cb9a406780d606a475381af00cd2636919842b2479150e10b82150ed114de29b94590a86318c2aa8c60931301744758cf692a7155410087d326921f5a4a5c209056e18f40648953125d24d6a368db5165924c64af940c91a7436465b9228918f005401287929043005441045ed8bae17b207fc37f01fd223e1918bf890d30de40acc0d1256e05620e3c2130ada44e4a478c7f038d21863159660904300948e44793a29625fa07fc273050d03f610b8d86810301acb8f893101fa03fc0408d4d05cd1df61bc828f1b624d942e682cb2b7a511c173428586720de4142419b8336208449a47738986131438045299b4a4bdc9db442f8a5249fc21792908b57418c83485ab085641822d5c77320ce21a4430905d0efa418c2f29069202617743c983f927da027c9ea83ff20be3be402c83412092096c22090650a96159c2d54869a04240d4831906920261774434979f1df121a63b9906710c20ffc82e477d9f221df483446e98c521082169d71f0b9a0a0437482d28f271e4c82e8861a0d210f483147938ee6419c0468ef901c241a41fc905f00b2404c2ee930c8efb11148314773a0d21954831415984e64b8c15382430e6e05647e0835e8e8309cc7f747338c6a309a389c63514350af62a382bc8e230e8443046d384e60d640f486d28dff10d488145a384863a221e4cdb12bd20a3a112cf1f22ea45f48af910922fe45c48b9910d044a19c42f785d907910ea61d48cc714e60c7c54543a997da2a9a1d2c77d047d0e8e2ee85d7238107ce85e842b216507c63d8886d0b45078e2f0887483a72a745388a9e828317746b840df8bba0d0203ac4f918e901ae0358075046e0ea41d181d303c6037c132808d2c7a0e94b5340df83c6050403a82372a2201ac0f8874107520e8c1ff861501be13c48ef41e380d607cc0f183a9074624ecbb843a7991258644c643a58e660ea41d1977f1d6501ae6f18d4900d634242f087111b7a0e9c1d184c7074a376c6a287b30f6220d43cb886d1baa56646dd81132b064c1435a8c9704be0cf21d2cd4900d634242f08041108e1ec441a886d1baa1dacacc8dba80d7378c6a4806b0dfe376c1d28cd28dff01ac669814100ea378c2f083ff192e374402b86fe8e231c446ed871306365632389c31b028201d411b83ff04c2234a388c6050636564403a8605063608dc13188d2874b01d435f8d2282830e940558140874b26e41d283a917121c4a0a0c06b02811b5650a84f90a0a2c72346c5f7118d11960b88e2681af035c23240eb9f7a03ac8da461b80ae05dc35f88690f25145e07480f11ff912ee078807c891b010c266848c811f0234047448d8ee64d2a211c1732e590f2622b861b07910f7e3889019006a3c4214fc553162904ee31f829e82370cbc28b4115800611142268683252e0454843928f27c6135495a90f7251219bc25893030f5a1ec4417886d25f248dc0dd82db0276334436a8e5a822b111408a926d07f63dca08ac115098e05cc222844d0d064a3c944851f099e43dc9d38ccb022604ea08ac445097604540b98ccb21ed000e7d386831ff6110480280032002029e95a84cf07be005400b89888007402c0018de51f31000e0018fe900a23fec220900509aa4f8c34192b5014e3f14800900b0962369c41b87b500ed000e7fd8441200a1a0c805805109aa4f8c95a9001014e000c0dd8fc5023619bc2d883fb1dda00dc258828d091a144cb248422851b17746b740039f8a17747eb86fd00063eac9b392e92a260fec7768db32b0e4dca001c5dd0005029e2db900b1ff61104802868302420b6c7eb86fd0d1a0a340538d37005e0084397864d2b5259e44a5894d111e5b924a5ca1f1c360234506428d85b60a32346d2e905191a0e3418435940610c409c842b24a504e6501842b086a4a5c6b285dd0272135426790871aa64a2209cca03085610d494b8d650bba1a3484384c702723dcc49bc17310eb01046a2959321c21eca09cca03085610d494b8d650bba4bf43469087098e010495585af011a0fec9368de5251204e427192d7126e48dc0de82831b0a46cc8ab94d910ea571c8994937a52e08d437e87ad0f621db4436930f0b4a44cc7458a008273131c51f93a1094a24dc2508c9d23c259cc0cb894b1c8204e2346c1b92df21a347b9808d1be51a3674e807125ea03846bb81ad0d1a44ca6f2c5dd1aa510d6501843508564a3a6efc76d105e0f9420784869acb280c21590f689db57b427592f712da13b46fe872d0e6a026c04e81df116e35926d9c4b12ded280e501927c8f9b1f3441b8c298f6a351241ac7b110da1ecc020866f106a168a501c42b0cb246a2341c683088a3932341c6831ff524c60358db287cf17041f345c99b0e4f82294c43d0a5100860108dde89931724264403f87ae00fa152c2a51e2d062e0c58f948253280c2c8893081430804614406580ca0282051c129014508a61148e988dcf08ac3734499808e12623dcd71f0f7111d6b8f847487cf17241f34ddf80264d1245bd2b7116d375e2f090d69b7f5c7c7d9468b8ba61a2a6c6d2df1b1913262dd84c89b6f064c37796bc9a5b10e4a17460b86720e4c3054caf8aaa29e63e987f5109a09ac9a394c905110b8e19682e2911f158c1bf8a7888b703240bf840f04a21e6c412884108b61c844474427887a) (ReplayFast.packedGroup 6 0x217e65b95f090b706f417443e382e60f8a41dc447087a43d241bc0372dd520d605e80528a2f42e48ce85dd2cfd03ae28b80ea8a6710bc299482d809a048421b96e4901b314403b47a5a536590a167c22b1b620a1c05c82cf05010c3e183830f04c11e8e90c92071e9220e482c47119e3e45dc819883922e11a6e27d811f10a611f441645ff861e17fc12a801f0d350676148819d12bd047e615811f09fa141c61640a5814a1c42328c0a50ca11dde05293b48e53029445a46cd814a55ea2dbc0a510bd161e05287a483b702940ed4585814a1dda2c1c0a50f45160605287288a47029444e4509814a2262250c0a510b5127624e8e0d215d12760228041206d113622691b526c646f2226c44d231a11048c8444d887a47b21ddc75d12f90e5e9f883cc870706246ca42ab8d9a221435382aa851b0eec396872b137107062b1818904260702093c0810522308a052c8bf024e131c052844d11e6049c1c188bf09625be446041278706113447988bf051a249409388c11b8620dc3da839709aa02946a288fa872f370c4188817106e1ed495585e511f6246c64088b907f633a448f412787061134479828d124a013c2c385830b0a160405384cf164216dc0938c3f18c2316c24e8396824f0a344928383089a23cc0278b210bca246c26788bf0b0e16140938c3b1ca23b22093c4cf25fa253405793a10942148c093821711c10a361c188bf11961134479828d11f508d640987b504690a3614688c10862230c28f86bd0b8235d4ba180a4851b01141468dc28707232c4888383088e24921c1c911101a232c45f8383014a20d448d86fb0a1120d62c385850b020ffc1fc891f117205cc75c4383889a23cc488880d119622fc37d85d9106a134c46083831b8520d637d92ab0bca246c284c6bf0b0a1604284883d1076219c43e92d8889b232c41a844d122120d645f88cb106a112c4924835906a23040538439118520d62588dc3106e1ed498188fa901b12fc45f45df8bbe4d2c9cd880d0b4e21923bac5e11069128625093a10ac6327233ac05d1f15182e37d84bf1cb5180e4ac8fc707f2182c30186639e923d0c2228ee28c17432c7cf8445219d180e30184d9240d180e2ee930d00b248142228fc88b970164649456fa192112c86740af815e12822b0c68325290dd60c3837503850f461049764866f179413442c19b5a0a22142d71d11160a4404041018202020419b862e8203298c1e8810106360cdc5d0831d17161a9c142955f177d0a162b086050102277419b8ba114c6040459783d1063a2e2c1608285172a15c440188730c6a198a2b0c3d10c06040219bcb2f18d60f42160c31b14c60f4404089dd05822e8418e8b8b165e1a9c2b78560858302044ee85a10ac104061608adb02022e8459794cd07a10b061608bbb02022e841e881970aa60cdc1d7857d22f10ebe19b8cba858304042d08ba082030f44160808113ba298c1018101075e1ffc43f88050b962bd43058adb01022aac4ee460b87a21d8c3b893d7177e262c5dc45cb810211f44ee42c194c62eec55c8a63010227745dd820302020f440ce86a50b960b045df875d11ce3a0c13f86050ee90b060408cbd13b904060808bbb07a20eac160876306c6067483592ed15b607741b588d9297a2efc5ef8d568203182c402931701022774531820326ee14d4ba981008c170d8c1d5808113ba298c10183d1076e4c4c3a88bbb177e233416045cb810211ec4ee456188f62eea1e8cdab0ac2298c1e88ba1010227745de847d129613fc5d6894d176d15861e88ba1177a0c8c53143d18b4236aa1a3c38505d10b065d08b952e620d9c3b88bbe820328cc5df40fd87a25b441c980d100ba521c10b8101068e0b040ca895714e20b9a040c0810b962cbc2b080fd16d915862c880d100ba521c2b08ac9149e08143ac83ab08f2154cbcd884d10ae21fc40383b321da2cfc3058b710c6a262c3e28b6b15362d22305c39319e1158656483ab26620d94b688b48853f3e0461b8f2c82b329c41724081963a172c1d5829f06c605645f485e9051e0f4405a80b92e2e020412d81ac853f2c7406885cb2d8a2fa433a856107a20e4c11b828f0c1602e414f8217058236a4173429f87560ea45f7965b100a4c5c434829f17d61be4632429f8a0e0a7c45d4869954a28ec2a988ba8ceb2c742e5960f0ef22fa443496c507560ea45f78fcb0eb2596c40287ff262e21fc45d8b1318ce19d46034b1d963a02340d64b1d811a34a458e8bbb165a1dc41c9828f167702e4b8b4b2d963a2eec2e58a63177e2cb4191861517792cb60468c8b175a18f430285cb0eb22fa456d846f0c6a37c4ad64b1d8c2a3492423c74d2a9d172e2e5884719721de45a945cb95162c742e58507260e2eea58ecba10d6a388c588c08d26d5211e61285cb17791c6638c908d0e0107de42381f689db0994588826880d701ac2764b1580d63a3a0d6c06b035907ae03581ea954f01ac5ff47f780d61fda160c06b05812a7e0358e04953b01ac604447380d611ca539c06b19451c6e035871a832b01ac0ca4a7180d6353202fc06b00bd18960358624947f01ac59d464580d61912372c06b0dc90a8603582a0942b01ac6c04a0d80d6360a34dc06b0d35163e035858e8b1701ac2c548e180d623822bfc06b0afd142e035850a89eb01ac27a442580d610921cac06b0729)))) (q (q (ReplayFast.packedGroup 6 0x113c0028d8f22ea108c7a1444fa7c6134c296844e88eb551405a94b91b1e2b0c239916b27c6134c16d852d06aa48d2239ca59145e5cb499c8a54861f0dd404d9545023e58e45f783870c2a0ffca5c82490bca18141878e95167a11cc1748393169e491c4864473ac723a545f793e309a614bc3868355121a2d3a187c11f070e026cb1c861506ea0ffca5c82490bca0c3c9f184d30a5e1c34227c3551b1e483a187c3750492001417482e507260de46c884db0af2363c289920d21961f3490a411f8136551416a80b507fe58ac1fc85e5023e2c644bb93c9120634ecb40889b12ae054417482e5072604b473f85910e221e8c31a933a823f0b5404d80b506ea0ffc1fc804f0bca18143068261023e113c3a18247061e0544172411f87fe0984306809b2a8a0b5405a837504920fe402785e50c0a323408f82e92ec20b941c98de7048619dc33d854308e5047ea5c933d1b3e02d407093e302a211846f382430c9e5d4c08f8543050611d46d7411f97de5d4c143835506c6047a227c2612a8a52e407085c10dda1acc5758631153e095c1b1839303f2085c00f854319ea1b949f1849f06aa047e08f84fb2cb218fcb2985171e590b5604d80b507fe58aca5c83f9009e1794af68dfd25ae22044b6912900fe1bb4269861705aa34a4172441b918623021bac0bb013503962f085d92201026e2f292ab00d7026c035804f020e34ba04dc09b02da08741fc804f0bca039420d809d11b6113a0a0cf71210a44c494890f502e60502072c09b02da08741fc804f0bca0dd405b80e5089f2c644408e7e81cb0dd41ff816d01ca053c03582e7016e026c10e83f9009e179430482e90efa0cbc3638d912a86136c0d981ab0fee44748878c8f056e2d5220dc06b050d0dd60358357809e34ba04dc06b009e026a0b6c06b12ce05b46d8909282db259c0b6806b07fe0fe402785e505ce1854306821d05d2575419a825b221e36c414380bf245a54644b682cb823e0adc4294225a7a24a1c258929282db179495580e580d609240278a0f01375464697406b843a09241ff83f9009e02ac2f2839307220a0c1c293ed044a183430a8967095602fc04d80991b3e01ac9f18b210af2164492c80e502da234416b825b24ee34720b6c7e70f95039630a83ff07f217941eb91df0522091441082410cd6096c0b680e524c2497c27f87e681cb039400287a3219648346f2921481cb45ac40f89ed03a60bc4072844f083505b6592865907be3d0c77e8f670f223dba035c5e5009e0fe41418385044a259c1c880bf193a36140b6861500d65a9c92c91de82db0264122882123b60904af6816c80d71794112860d043a259c1c893ed009e02fc04d8d9f1b0a32742558615070a09241ff83f90c0a01ac26d82cb117a4b5c5078257221d0b2e1658db909520b94335825b221e46b40f985e1045e1ecc3d8878310da1a4437d91131e624494820406b87220e141d38d8527da0a0c1b1821d009e0b7416d84d304c201ac12b869b1a0659042cd42cba3be235485c903d237e3cb40b981e2844b1794955839127da0e14141821d07fe0fe402785e5193a36141668e8905964f8c16e82db09a60d5c112872d12f216640b6422589d605b4aae889b2ee208921abcd0306250b36bc6942725ce57dcb0e42cb87220e141418249193a013c74483ff2ee2271c88742498596092410e83f9009e0e449f68c9d01ad0b2e12485e507f2544c16682cb1b620a1c0c6827b092a0d5c324861686af4f549f6936706ae1e64bc590932c4a159c1ba833c892b0fe40c6821d2a26013c2f28deb0c122f7c29895bd27da036a166c04f05d20b8437393d5013e424a165c60d043a0fe4a89804f0bca36c4143818d26ca323416995bd27da035a0c6d5130319092606983f92f6617c42f283ff2a265a2445393d50e7a54b416586170ad25ecca8988ad1a525a249ea873d114e1cbc9fd8621297258acb19824912d6225c24a93e311a21f2c23c89450e210b2e39793fb0e7a585c367832f2e364f5439b873d013e25ac24a867f059a0b5c165836f050d1a7637d9234891705f40ed87f3069d121e1cf839b073a2f4a22bc63514b111561b5869c8457564c3d9800b1b1100168288457102e115447d8f8f119623cc8258005209e0fe482683ff1dee01642f293d50956013c29a8a750e02139433783e5103220cc6d3848709164114289810d04564ca43109226902f23ec7c788cb11e6412c002904f07f241341ff8ef700b217949ea84ab013e107c28984570a6a29d438084e50cde121c418881708de0f9222bd059088241520ecc1d918850016479904b1196179447d8f8f08520ffc9558a751dee0fe4255904d0e02016422b84e50cde0f946ef88190f5a20cc245800510aa4042465c8cb206523ee222905891e710f482c48e19042164a30fc61f0479232e828865b20ad1fbe2ee937086eb08441ba45098fde14222fec0f11b9912d697f83f70bfa12d2461ca6f064633ca460cbd917f522fe94886fd252522e652c832316b90c461238310916b2e3c52d8d7e8e1b1d74473870c88334c9c45a860f0c12106245ac40b08120f6c7544587a96a161a44ec5d310e9226635f80411a8a342c3d885a710da32d2445cc1f056e284a442ca49063a2ce2434c55116f505b610e8d2702da086c54e486784962bf2432c75507a1130663984c1206d) (ReplayFast.packedGroup 6 0x4e609c808d18f104e602e823d011a04e414995e904be15a2149c05d047a023409c829307920b7421a85290ff2498a149c435244104e6af483fb07fe0274048862104b204e421a92752506456c30f913c827304e48e0423d85260034149808d2bd2027411e8627050e0b7432b925510c64222313c23d150d0a4e32d8887047b08f4149842b0cae0032311d2050bd62804654429387f6023411e82930bdb45f432d9212852757a404e80910bae017412c835705ba0a4c82091b522264684670946085270a4c32d926e85270a4c30f865b22b10a4e32d9134847b017411e83fb011a57a404e92692416454412c8357235644bc16e805b0526420c02085ec847b0fec023823d013a023405f423d811a0174af480910caa48248a7926704b21874006823d2259188609c922081ef18fc23e80c7115603dc3c688771202199c3a98c388be327b445a881f0c8625122d4c6230c4e109225cc04d003201448c54019809201440268019002a004c0a88ea7097216a413082690c2a180c08285d585120a3c1c2862d095e3fcc68c930104820ea492788f08b5301340098019002a3a9c0a88049026204141478393070a0de4144826b0ab70e9c14286330a72150c56282b71359150e2ad929c8a73270c15b8b468a6322145a344b9809a3922257c6291fe5127e25b90fc891b09a413085f704ad0ed62ea9077098e499206bd689043a035a01dcf931f4200ec80a430384120adc1814161aabe1d741c9816086a73c4c65b8f6286071d441da88a485371d3431a88b284e30a6c0ed423586ae0a3a0f8c3ff279906d69b78ca8833707c46a24111955e484a087c1752b2500368db8235207642d4263800d231a0a5c6148812801b08d481d90b50082066c8ba81750bc21b0c69a91af05ca0ae42638dcf1a8a16d4ac987ad0f661ec40068111021e1efc3cb886d0fd204f42d2868f064a1e240ff93a30b5219b41758801100a0d4c3ee81db22860c0c14d8270833708d481d90b51a8a1ecc3cb81b51e52066c9829181022612320dac235093e0ffc12c81b4893f12bc8b282d72302127c0cdc235207642d42638173095a46cc04d819b1f6912be85a82352076044c25787950f623512257c23520764c1424f44ad82e6131c44e400782f21b0c17683250fca1fac0858783000e1a2211ac4af046a12b485a91b30bae46dc35f84b922ca560c441887d0f6a1dbc6748cd91e520fec8cd44b9846a46cc8db86bf236a12b485a82db23021bf46bd8076895f4c6c256cd4f095a46c425f91b6895b12b48d780a72df210b2256c4b1236d08d611a91af097212bc2568531231912e685a908f097245d485a83f907fe46d48cd8f290bba14e2298cd41236112e625c90b5236e08d48d7866f07e63ca429892f9236914c685a85e1006e341211ad0b5046a45d48da85dd0a6246c4223918d07f20ffc8cd8f290a7301641a042358a6242d48db853907e63ca401b91b1236a12fc11a918c8a73134c67245319a8239aa11ac235052d12e616e9180891b0b5c8b24405a2d62a32186d3592659020e20280831b490b36337848c8237046c0b3892d04ab255ca72416d82da0acc545416d810238820acc0050e6205cc65b8f3e80d70a0c1744069861a23b4b1581df00d64bac0f7815900d20c34bc681e703be283429c825525d601ac0f78237044e0b3469385310a86181417282e919ea05b415c836306f20e4c141867d27e212e42c58e090be22f745fa8afb0fe2309a2f8c6f9056e27aa2c5c9a1151637ec54b4543800a05b41728cf50cfa3df2186c30d00d64bac172425580d601a497585f70c2a095229cc06b00d24bac2fb853904ab4bbc12a453980d601a497581ef03be14e412082e505d229c4556837919ea364426e83f92bd914e6975806b03be079c2fb92ef0b150b3629c811d84ba0172035d2eb00d2047403582cd0a8601347e34543844e0474034802f00d60b342fb825502d6280ca1382750c02100a166c5e500a20b32035d2eb04ba180c12e85432c56089c08e806900a200bc0358dc08a87047403492eb044e150c026802f0ad3027c543454384ba14e697586028a634cd41de872f18dd14a621a90948a2f01146ee40438086010478644eb86c62ada274c08d08150a362af828c893f017479444958eba24fa04bc041012e01ea23ac4c712b9113e22280028853110421491aa884718ac4b882ac86eb087410f8d131b090c3e29c886916fd0b5634192a0859f18d450f4249a5ba2e0c2ab8b6c82834bdc73f411fa76e13a4294409b8bca4aac04d83ff07f258ac08f82271a962c1cb1c807f2e35047e04d80b506ea0ffcb1594b901c209241fc804f0bca047c69482cf02824f8c0a484d302a20b7416c89630a5a1cfc02a9681262a24243868dbf06aa0b547b8930b21e90b560c1898c859f0ffcb1585e50b4258e49fd821726d60cf458c861727921cb46f395491aa20b3a0a0c09b07fe047c69482491b1e026c1ff811f1a5202d41ba94b9095609242f2814105aa182436386c9147e19146cf857906aa03969498f71210a43d4072893685ab1ce49e486ac8283026c1ff811f1a520b5473f809b07fe047c69480b506ea52e412485e50c12236c36386c91d7a28fc322910f1b3e2a442bc8140823f026c05a837507fe58aca5c8249009e1794aa2811f0c2a58e41879203144a24e457e92db08ea)) (q (ReplayFast.packedGroup 6 0x297c9f78a88893f4e2421e90af231e20348b042bf81c202346cd810d042e17042d883751a522a7c1759783058a322c6f385b90b8a1ac41fb8045093e3f7c04040458b9608bc3d6810b008a3d74b3f9242808b011465b82bf18be12dc8ee42bf99f20afc94645cba1be430c87981bf0fb1127e2e58659093d172e10b808d1a522a7c16282eb1b3608bc3d6810b0b96317c15f925d087a4a7a2e5cd9b011a34a410b8a9f045e1eb40858de70d620fdc16282eb021a03842e58e13087a38ecb3f84b723a918de04681f48b97043410b8d29153e0bac35882c5045e0fdc3d6810b1c263a942e591ca893f441424f90e2883f322c20f44eb9b1e003226fc1732ccd000e0019008891f0bac3c543f19dca4bec9914383920a345a199c3331479092687a8cb724a108660fe820f816208f20a1c559020e00b62ac802d049214d4767402d8a6a00b410c8559005a14d41c1830e805b0fc42a8820f0ab214d40a1830f26fe02cc4e7814f091e2d6415b820925525c8c69e831b005a3a52247c63f1666123c68f8d3c891f18fc599848f1a3e2d2a247c9cf16b20adc3a897670ffa1fb40a780b30c8a479405582b9288a0744aa5414387e2151410785590a6a55640bd814316ae292c14695a0828755640bd874b091e053c10980cb0286137c4e6828d1395137e24781692ab205ec33e8419829e10620a1c99514a63f8422b8bf7149208240e083b70db611f405587fd2e46050ca2287ed0c6e19a4522448faab205ec31a814f091e292c02e8d38891f0c8c529841987221c8a1f8c5592a32156429a83f1061d08e610881890472019c0e143f1829e3a4c24784da841f15642758249061e083c48c8b8314b2141c749817b091e3b441f8872b09be1baa107c4eb061e09242ac85350aa206246ca808d14aa4dfc489818916b2083c10286a90832363c5b1863d2e4a522cb7a46a982f61b2c0a784da8d37322c5af44eb8a6a1182107c20f09d515662ac86d3163e14d434d8ad30a8a1aa4566469b8ab21b4c2ae85470d362dfa2acc6d30ab22b242ae8b708d371b4c58f85350d361aa651792ad0a261b9c354469b8da6157458f85130d3614d452c92ad0dcf13fc0bd46d387261b3e29a87148d97123c27f8b748d5b0c8c0b446a995960a34566469b96fe0a345bc4691a99e507a33eca5316c2253427f8b728ceb1a9c197955c8cd7141c0bd466788fa003227ac55d2b5a0daca5341b7942e34da0d7c067009a02fc16e8db083531afc3304067829e05140db971f035206bc6e0806709ea194e201809b0811194601291068c530a1c0db82888bff0de431445a38e5a17fa238c01325b510be19a834682d311bc4a5406f82d201ba213c427085d0f9e00985a286eb4adc498435b88e20dd2013c02706b50c262d78308807f1aa41f3403b807e00ea2ddc045106d1486102888e8043007c01044c98b66132222dc5bb1bed0fb62558c588737013c3a243898ca619421bac54708b50d6e00e852082870acc0a143519fba39ca0f6ca4303d90c262dd83ec85fb34a419e4201a7e24eb4a6f417b82f62e042d0820101fb19ac184839316b608041598b352eda05ec5c0866b0612245460980fc8403080400642718c6a155c106d3bd2e4908060bd8b8108fa11bc4e88b6503630234645417b88f206c4568817b170a08345a686db06d2080433d420d82f606c41848373170a2b441008a33109a208c1068b350c7e164473a84790c6a52a4302898314ae0a3c055850308a60f5c9c5420d82f606c4a33830882f706c42c8820d070205ec365827105fa2d6c1a8902904e64d5c750892b11350d460bd89d1036238c456842fd82f6274410681b115a2519c71842718f7a5db20bdc20d2a3a2d6c0bd82b32da22cd20bdd51d16b606c456882010b22083412796e10ffa4d3cb55943d166a0d44b55943d166a20043ee8805049e54745ad839b14ae0e04135939906b624ac0bd82b916860bf40ad827086a35aac6ff8a1d16c9093ea8e831b06fa226a106cd01169a16441a88b5b2a3a1b2c4e881b115a2190c2a98b351612212c65d8841065608345be942f289210345b2824f29bd0d460d88ad102fa164447f836508f2154c458880902620c6c1c982e8841b1b8c2b28388836306c433a89d0836306c45ad8351020e2e141068b350cce32f2106c1b116b608341a8810719922e120d8c67d13a2082c1a88107170a295c0d880ab0aa218d44c18e57217a31c431d80731a150d4623c8107170a2454335838b257e380c395872f0cfa274473c820b28ce2d3419586db051e0a1c0558423017a09ac2a886351466212c42687ed1046479422882b91b2210341a8837503022df233ece03071602ec4c4467b8aa25a32335cb5b2eda0acc59a805d2915199e48a836324561b4ca2582c901b2349c662464f8e9e5aa2184cb8515a24ea43338b5b011a0c24159936b16690c263338b8516b62b441b581ff0612157431a864e86132d6c1848db513a10c265ad836b27461ffc43f8461131611bc5be8b650abe25341844667970a18d45688b5b170a2e041b581ff08f233ec69987c516fa226c54d8b4c8c9f4ef4a1c464985d212e4b8b4165811a034ca0b816502d2095220cc08d083119161c889da8c53061c16192a686fb0df4b28462787d610d2310c3930c3f22bc357443592d65eca149c5e10bba4a6211ec635108d) (q (ReplayFast.packedGroup 6 0x4d74373825f1eba4dc43d9878304b6448c02b925724aa044430a8d7702ee41bc38696a71d6a5e049ff86fd05ba4892386d1f9066a1b9e9ae925721be1394088800d0056527c7ae9123006e4dc402b87b110da1b9c6bb97710b420ad46ec87270a06141c76b46e789ca527c89190df001a00ac7ae935d1ae11aee72f800c89cb003472f8025080511b61488275013e4534111924488b30174201443385d60c14a3c91cc8223437c070808d1eba044421991f882230234694811088670f9439d43f3a9724d0454f4111a1be04441f2c5dd24a9044608891f921be01747ae80e10e75044600690df00ba3d7401b80e124aa397c2ee9257261a35dc00580552246045cbc691cd05d633e2008c97b0cc600449028fcd022210cc9078baf014e0fca008c459014e00449f18004802300d40b980111f9e3f2441c84e500b211b423d8def07c9116622c84450886487222ccfd308823f42008c445240e004490c4433a40a3f34088920f27c6133c1f9c00500224832034c06906250d362cc859b0e5a5902169c6a90cb20ed2040c773202a131c872400180020a248138679181a1aea000c00106360a3c72796612cfa0de41448cdf1d362124148808125c22b245a98b71169227240ff803b82fa0b4a000cfa3156600ec9cf87b30f622044436800107e6228c4a8834d0ed61162000cfa3273e1ecc3cb8ab308664f64000809687e73e8ca7983f31c8d1b9606382b50f511b4e26993be8d9748fc63b8b908a2b14548d246a98ee6495c263906e8d23003420282328cfb374c4d4456f8ade3e7a2fcc8f90bf1076e23e8d768277076c3e7813a8cd318d42a88c70836f3e6c0db465189f214145104637996604fa2fdc9ab1456141c51645698b325964226404380864052273d771001909267f8855d019900b60168248898349843f3846f08fa0c8c4fd443ba5763dd2125cf491aee446a0f2c39303ca16cc2d895a9192a092c12d828f050e36c46d7863129fa10ea125c24b0e2a07942d8828f050e36c40128daf05c20b9cb7c8c5526f64dac26086e30aca329c6b344c1adf234dc0b18652849732540f285b30b6251cc318828f050e36c46d7824b087710ec25c896083cb5b4411385b10b6632349ce81e509ce5b4411385b10b663234a138381051e152c38a44a38d4e4e7224cd33711523ab2034c069062910ee1c9971485f3082c17c436d81a6085c5538b15009217ea169c0b109e90a6eba493c505364cea137c773196d09760508c21137508ae31a836d04dd047646d866a81ef31cc2609190811f283c29940278bba05cc11596e8804b02341ff821d004a0ff42d0811d011e017412f8615010a0974af48c9d18f212642b480270b3614cc2cc81df2922074a013c08d023a009402e825f04ba0f241c9808d07fe0474012808f00ba097c30a86130c1a0974af48c790ad2027464e91d9079216841d380ab043a1814169843b004e22d44f682b501ed009eaaa831305b64b2c9c6935f004d10ee4bc8d031c210b4e10e82d31a0622d44f682b5110d0b4e44382330f4e0c84b0289d484bb3b3c0dc885a811f011c030825d011d047602e802507fa02341ff86151d8a16848c5828919da10ec4a691de804b0b4c012811d00ba011c1ff808d04be243c04f853307ea06f49ca43f5811a0e141e4411d823a0fd425182d3004a003404683ff0c2a5dc4a7c85932bd20b0429944a387ea0b4c012808d094657a41c8828689470034a7c96a687eb0fd4169808d013a57a40238283043a0ff402e825f010a4ac4174865118010fd630a805c85a7017430a802500ba003412e808d07fe3fcc76285931c9e5a9a012c08d0166023450783fd05a6544c10e83ff01161854309860d231600944569226804b009450795131fb2128c8c583e9234a22b414483f518610b4e1f9808d141e0ff4a89821d07fe011c02e80850c2a184c3068499004a327448782d32d4e1132169c0252a2606f4160818d26ca0b4a2e2c0bd016e2bf22dcd4cf0ae1149e282817a8a271a449d144778a26416c23b8c4106463052289ca1913420c8c4fe44eb8a6a0d8ca0344b786f23242257c6a10cfd03363d280cc893f313c650957120e911cea8988ad2f6510ee2578e2c879f544c1e743c3a98a0f0ca61441fad82530a0d7c2dd035e0a3a1bac4ab277e23120e9c9ed08ee074a15fd10506ea0afc9328cb724ca4a64626925b08765be49514375857e49941da8cb6857f0ffc95292990cb647120a0c0671c91047ea9086d102f503062ee970c808b02d405d808d008a030472182bf0176023405a8045018215e420b8141023e1b94aa28768823f16c405d82830b820dd41b1872d29ae047c0bd924b08e5047e14185c10b620dd4046811f04c105060468d2902824b1a15fc0bb011a02d402280c10af2105c15f808d1a5213aa15fd545008a12ac04680bb016a03042bc841701c21da4372898127120afc11b8a7700ae09848578b192e0e321215fc4ab050617042d88375011a398c08fc11f080503062af841e808b0a0c2e085b106ea17142dc8363016a14d405c80bb01560234070857d0af6085c6458d9b0a26149c28f8de70212255c0608637021a34a454f8d4b2f060bac11b86b1058a0fdc1728131008a0afc24f84b708de2c2c27b8b04896f06943cd9347269e1ffc25b941108de04ec5cf45cb88de2a2225bc1ff03f6) (ReplayFast.packedGroup 6 0x15602a80d1928e023404d81ac80ab0f5c02a800d01a208ec00880de8477038411d908902e60a4c6e6423b81c21774b33930d00b205cca9b83f920f503464a3805516220234a5c934321f218d406f8e330286034449d81f9017602ac5178457149629546c988bb149224f442640df811a4d0c1eb89470176001c07d80df2d922b0a02ac947016a02e402a823b049640641eb8007002203ec233823e84970f5c80c801111d603ec11fd33b001908ee4a380b9016a015487c8173128e02ec0558a2f148a115c0a1863f2a3a52c4b968a4b17de29543ac8ea11bea58dc3028a490d5e093a02ac0e100aa4c2c070805900ae137c11d405587ae023407082931aee4c3402a823f204a59ac63d801107f2445489b91330d7e375a11fd49f284e102211dd26f293e44d2115c24b219d0896748802284431374142421f8cf20a120f8c3811199014e25c805283d71b2436385a9054106ee5a783670a6106a67c28eed08723daa0c8d0bd238a470444c904080ff088403f8d1482231a0cad741038c6a083207dc009000e1c5426a811101f6041c5ed40fb8e2a135408380fb1a8637cc14740fb820e1c5426a8c95051e0d5ca588e831a29037e06f80fb03e234a4147806706ad03ee07d8103247207c47a8817b21aa00dc2ee82310f661e0c93d83f9245e104427f85070a0a2de45c1925916e1037e0c891ef247207c47a883f9245e016406f90d4832307c47a890d5006e48dc91d8d6b156a303a081c1111d0e003207dd71f01f64f342f2860927c607aa07dd3cd247243542ee81f11ea20fe430a8a81245e016407d80e1261903ee319800c802303ec003810300221a7491d4103802248e207dc009000e5c7c379828f09aa01449f181b90b6215f42bd92f527f60db4b7c8d210e564cf410f40959eee3dcc7b7866f0351004654c88be800f0024008800680f31eb430e87a0807b1b0c593401185ba00f4500809b07fe28041fc85e500221b0c7bb90fb164e4a640bc9666807b0b7401e8079012a05ec19b8bae812b014452886d080f301e404a817b07f21b4204ac07907f200f41344079807a10240a785f70bca134c26a803d044e014416d80790a560b4437581dd03ce06442cd8c190136040c0068095048618548d2409582f60a2425793b880f3134c26a822700a201e4006809501f60d541dd870881f74ab42d0859908c21e9c39781490f250256949822521e901e60bd871702320e1cbba8e93061e18d4948406184d205ea01ec03d07fe4a5c87d8ca90bd60fec938403d80c2089c1ff807921ee178416d822f23c200f43d8867101f621b434784bf03764a3a03cc00d0cae0184113809500f212fc11580fb047617ac65490f8847706ec1fd926a837706ec1c7422b89624a2a04ac5a719520b6c126407980f202542f583fb21d101e62e99589189d001e004800705ba01e2112c2250ae901e63688a0104c605ea01ec22b2511001e16e82db01360ffc11d83f9000e3d0c78c8f371ece3c4477582ed007a08fc3208854800f0a8c96a80792196428400390c280f3178411887b30f060bac88c807922550bae2f082310f621fa443687b30f061eb43b682eb02f201e466091d285d717848e392052b0656dc6b842a38d8644647a1920521964b5442a85e10f5a35c43b6950684770ffc90a8f77226e317c96a82ed07f249c41d28078845712c42ba417781360a3a08cd2ad121104466a0871482173dd47588f5081270b0c17e406d812608aa01fc09329824d6a004c4e524aa0034004802b1eba0ef4148803f21be495c9ae8037046205ec3d687b10d861edc43691f900da448c02b8d710e4e08ec28285a705d64be4963922480db1394004803f24ae00340158f5d21be05ec36191f926ba00dc11887ad02161efc1de806d0f164d541758433239a41bc67c84b9021a25a49d5846d1c9500fe1de803f0546537a01fc6b50d7613941de8111043a0464746817709720a8c410881d007e2f7a151c6b521be002427282a31b9647e2151c00d09ca00240158f5d24aa177401b82310f621fa43d9878302f21cec34482b72246123c193417789c6139492a800d00563d74837817321be1774a3087b3107e1aa4287411989ca4954006802b1eba015408c906f02ee1dfc3d787ef21bd046692b800d09ca00240158f5d00da0ef4009801f1d121aec307874100aa49542ec90df261a03a47ed828300ce489454088af1585043e25c8c7a8013043c27286bb077a0ff47ae800d001247e49ae90df26e21ecc3c1825b103a20848918111043a323408c803f02e60064837410f877a1aec00491f904b6448c9ae90df001a13941fe8f5d00ae4dc43d9878329be17d408883f70782004c986811901d205cc7ed906f0506019c697400989ca1aec1de83fd1eba003486f83e526e21ec43f4800927e21cec07481791fb60a0c91283ad06521b0c92b400989ca1aec1de83fd1eba003418d83bf21be0f949b887ad0f7e4edc309873b01d20d047ed8009001611b4151803f003241bc354810e8547139435d83bd07fa3d7486f83e526e21eb43df82910bea044410e82450b9a0a8c30c826d22990efe27286bb07fa09821dec6bb004a003408883bd04661b9c0bc8f5c877b0e14373831b1c0619241749257077a077c1df872d11b60f1465d8111001a145436184ef29f6134463e92508dcf437c00691f90d76))))) (q (q (q (ReplayFast.packedGroup 6 0xb40468c8b024711bc57c40b5816a0234016846f191628e205ac093008a58e429a831b005a0814237863502465b843ff887f1292049409f80b515de253427f8af2816b4fec3968045011a0414b1c971f036202e405a849305fa194c16193b70f7104feb1c81b11615049631a8535040a5b843ff887f129220043ee857b024a2c2c57b894d039e0ae41618ae8824b1b54282894d1605048e04682b319164dac56c4093812600b4046846f19162c32049c093049e06c460f409381260234016846f19162a82049d639008a02340918365024a15ec09f8093039d04fe016808d08de322c6024125a7f61cb404681052c725c7c01681b108de315c05c80b5092613fc6254123808a023408280ab03fe14d418d965b2d3a08ea043c0d31b1d0116aa2808d020a048c02292e9010e049454340458246021c09f8947008a049604d8125005a171c6c74045817604940168fe5150e15e499e8db703063fd402287791b1d048e046810502460fac0468652824704fc043819b0246026c09285c71cfd048e043802d02464af48384123827e021c016847903365eac0928fe50afa2a1c2bc841702a21da4091857f005a059c54d818320e23fd4b7a82830782544a0a8c0b501720234b198c8d20e211cc1f781512ec1059e2bf8a87016a049439c86b304fe23e40b3419b824a5eac5f78779128e02ac08d8acf17062d649bf836b047a47cc1bc8b4a823711e40164087811a021c3bc81ad03ae066c2cb811b042a094c22f949f263a3b5405c886683371de4092819a842b54d4bd941d78ef204946c7802c835b1de4092802d1b1e066c2cb8779035a183c304808d0236094c9dc86270c0210d20d6c2c72bf2077c6c3419b805a11e474a4087827e049404681ad0b8e021c5f48105016a026c046962b024a06b430686132c66066c3b4802d08f22514afc87432d8a1ac43b293b911ca15e42b441ad9afa00b20b0cb0716324f24481413f827e0584092802d033635f4b5583490042034c1c9971f0612171c14782870c26255c58793b8827f05841c996ab035a3254016847908de5c7c092808d020a02e405a8493027e00840a882e8827f00b46738c47027d06b61c98107042a0e4c0838b3b1f8d059eb7a9070824b251c0b38125044e085c04693fb0e5a021c05a874307e5059e0928217011a52e46c3949f0e3606b2092d639024a5b0c0468c8b02f600b42828cdc824b059cb6196392f06226c9fd872d2c4204920b3c94701765e0c0eb808d04ce567c0b380ab0b3a0384230855f18162c8c26a88d083af251c04d9639005a0234b6181f50b9e075c32c907083af0234070822a82cf00b4046846f04c21a6a092c08d06260c5c0b3812504a901d60eb8abd00ea31a2127c46f0059093618581691c5e2a5a125c58d0ca219f44d0423b84763c2a11fc4a30d1908ee11d8f57279a3d44220842b1eaa3d3c6a080a70b563d4c6f28f5884773d5c7a6843d1ea107164258b0883870e4410981890ac607140e1814f29d107161c881c503864eec21b894e844307fc4a0851306d610e46c5421597b60ba20d6c08d0811066e01681658c6e339a089c1131f4a32dc2618ffe827b141414b41139fb605947cb8fff1f4a17846a287af0ede044c0b98eeb07fe0fec7fd88591fcd044e7d281651f2e3ffc2638fdb02261afc7fd83ff03c63baa089cffd02ca3e5c7ff8fa51a8a1ecc3cb84c71b8e044c7e1813d032e1ec4436883f0eea3fdc7ed85a50de61bec7fc84cf094a138c6b4850c82cb3ffc0b28fcd0d8600447ed8ffd0bb201447d297370cc212ac2d38ca914a23fea0b2c0111fb63ff42ec8fa5045e1ec443682d91f8619c4305868b1ff235047fd4163818e148c3bb87d105e62282091c5250af1042e842929321ea4a1c2f0819a8183178406040df85f61e047c140d184e639c4b6b4095a722400a02ac36506360a24b2d826b2a1500e63b98f65098e3bea016c08d005a3c4401c8947005a02ec05c808d1eee0154004843b2e865be477e4055811a01543698efc80ab02347bb889901363dca01cc08d005a3dd42ee8f6f1eee00e46a98efc807302340168f6f00aa002400380d10072050c6a08f7080ab31147bb403982160252016c055024600e40168009011a038420180df1f5e058c2f185be81bf08ec04680550806048c01c8947016a037c5838b190842322c0b283ef2655037e11d8123011a015420185f50072251c006802d01be02d41f485f9026252e4b1580bb017258e4698932f17de06b421088f725d24d4c15786ed1a42125414d41adac7217d4046962b1a624cbc5f785f9084a183c09894b907de31ec51284af271e4ee40b096bd0535037e04694b9001a251c05a80bb017214cc39f80d3262a0dd426b8284805b251c05d80b9277e5be42559753005900e6091823b128e01540048039016a06b406f935d0ee60f6440987b526e243e47d7883b0c4a4c020d6c1ad0246003402a81bfa04e08820d6c12304760234a5c962b00aa00240709343262a085438d80cf01a64d740d68b191bd23ebc1d88cb6835b34c447b4123835a251c02a8009007203849ae812300fa37343c290f921f6204c41d934b2df206fa091c08d1a52048c0bc90ca824701549ae808d1a5258cc4a38ce3024605e4687423b80aa13a20d6cd4301bf01540048039011a0384202807d0f0a204c9ae877307b1) (ReplayFast.packedGroup 6 0x1e0c25d90f884db0fbc294829f0ba209b480b842b203109b6136902d085640ba136c61d193209b214fcf032036420c81892cd19d107de34186ff254a4f948ad403b819a02ac1c984ef06f216fc1d3823c8017002c04d803a80af441487190a721de53d43c0403b88b2002c16e803b00ae0fe42fa8283012e4fc41e081f7072614ac9d8829f050a157c1e683f70c6a002483f8faf2e864a6214fc635076907de1c685a12761025e1c283ba8017015c02e82dd2d165454a9b803702e607dc04b87b300161e5c9828297ad7254fa072cf2322163fac6b8405780ae039402e82dd05060a5c14f82d51dea1c0480f903f006e462216ac117001a0e8c0b981911ae21954888429fa93e4fc41fb800c852f03940ccc05d0811045e79988991e5d039604d80571c160b7424e82310f66204401d805d01ca5bec14b8f231c16127411887b310225bec14b8027232903968209037086232dc81c80e52375015e02e82dd071e3c1c8078199217e0a7c85780572136045c24290a880af42bc7838057217e3a8c3c0429f87de07ce0f9800c8333017478382dd201e00d485d90bf02e6186c6af8199213642a49aa90b081cb189435e40d7801a110470f403b8ab20b7401d88d500ba40f485c8f2d07c60b5c8b3403b80ba0b741a4855900760fbc07289670956035a072c2d50cae0a7c2239101095a424206bc04f07f2035c1fb80e480770b742708679159208740fe831b06f20e14ba98b4916a600ec5b844478ab24a8a0f5d197088e46fa022c04503d5008601084e68b97008497a45c9804217ea11ac0210469124e02284928b8f008469745bf80421b2a165c021059516be0108eb48b4f008434845a580421f0a124c0210491130601084c084bb008412e4477804211da0e9c02103a506be01081ae878701141e14539804214e22cec0210ba9156e010855a8b3701149e04599804217c21abc02106ad162e010858a861b011418642cf80420b3a211c0450845165e010888a8b1b0114693457f8042424a2bec0210fcd0f2601083c8838f01140e3457580421c4a1d3c021074d15a60228ea68a9701146464533808a27d2298c0210a95033601080cc8a570084319429980420a62094c0210251028601080a08677011419d452580424dd228ac0212d4d116e022845a828f01140a340a9808a02a20f6c04503d9144e0108a0880cb0084032450f8042477a286c02124c113be0108ff089d3008492744e580424aba26fc0211bb1135e0108a1e897f01143bd44af808a35b2252c0211c31128e01089b6892b0084610448f80422bc2239c02111ad09f6010827c88db00844e044678042314a230c021191d092e010824a88bf0084477444f8042283a21dc04512d90a8602282a0816700840594437804239e221ac0451a0510ce0228e3e884301146f54361808a0d8220ec04517bd0dee022837a882f008446e4403808a239a1fec021288d0fde01089c687e700847f043ef80424fb21f2c0450dd506160228184878b01144b943bf808a1a8a1dec0212e9d0eee0109770876300844ea43ad804226ca1d2c0210c5d0e5601089ec871f00846c24233804208ca1bac0212c790db601087a686ab0084aef43498042327219bc0212a110ca60228394817f008405f421b8042086a193c02113410c5e01089d6805f01140174313804226fa184c02113590bf601089c485f700844fb42f3804227c2176c02113f10bae01089c285a300844cd42c7808a1732159c02113c10abe01089ae854700844f3429b80422762149c02113c509fe01089f284cf008450942558042282a127c021142108ae010899e845300844fd4227804226aa10ec0211391085e0108a1a842b008450c41ff8042273a0fdc0211329075e01089de836300844cb41ad804227920d2c021134d066e01089a2830700844cc4167804226a20a8c02113a504fe01089ee825700845164127804227a2092c0211369046e0108992821300844d84105804226f2070c0211339034e01089fe819f008450240bb8042288a05cc021140d024e0108a26811f00844e6408d80422692043c021011d0116010821c805b159c11c4021811a041405d8045011a34a40a18087012600b4010847907262e0a010c02d08f200b40498d8f01a6023498a8947017204ac04380ab14aa2e0cb55834900420a1c69b86e3131e1c549c9822928d615940bd8e7d0a0a049a043c6f301262c7c0678093005a023404340cf819e1bcc4a38093008a0c6c016808d17de0a0ca5c84790c6a2d64567836b187a461c36b8dc52e5e5bd2067c093005a02340678087810e4c52067c9470156024c022831b17de046c5ac8acf06d62244402879f1c8a068c5a5817f1b6e2dea049d4b10b42118402280932c72251c067808d1a520cf416b821727f6194c39685f5011a58ac2e48318819f0114b1c808d012634a419e82d7042e102407095c903ea133c97b80ce81c302340708408819f033c08440e1928e0114b1c808d012634a419e82d7042e102c9558b110b5e322c6f38cea819f07bc06980cf276e2a3a05ac655089d024e0928535008a0c6c04680e12c72024c05a95ad06d60414402823b01561e7c0d281310c6a107486c85e11aee350cb89911e824b024c016846f016a023408280ab017206c42e581fb047a2fcc0468105042e58aca5c8de717ce45141ae40b5816a)) (q (ReplayFast.packedGroup 6 0xde402a413f8a8e088209dc5630471007600e8470803f007c1f340fd803203f2097c2bf1f1104863018268823316cc22d410f873a122a085c4790cf5042623782bc820b133423240e587360fba06fc4cd0f7502661d082f505ee04ea04bd31f03a20be204acdb1021d00eea9b803b207d017e32a800c80ab236437682c680870eec00c8097270a10dc26f850709c900ae0bd85071489006600c88db0775006602180190282015400c88db0056010c19791e51b2206fa02ac0192dae1084bab401980560254bab94cb00321d742c48ccf04ee166a00cc8db0a56025401588db0032017c29a805500860cbc92096c90512179c1d3840704ee12bc3c594df01ca14e46c78a79022d025602a88db0132037c25596c905120fcc135809481bf00ac46d801900be0a1426e809900861b2402a801900563fcc312851f0b5a19349f88425142a09cc378409980aa59f202fc4e1043d015600c805500be236c02183f3248201fe2d581730475017e005804280ab010cb64832f0032236c015836315861d743579053192a56a44c786df05ce381c02f83ed01324f4a00cc0430032015202fc78b0bea207471582a11a61015616e80458b8e0a3a015c043065e011406f80430056326c46d81292d92026cb3e96610a720a2429580e500aa09ac3fa8b58808b037c2f28045033a1cdc02186c70d924bb42d0906b255a07741f9972f013659f44a882890cfe09ac26780950509011602180df0bca1b1c21281090bee0e64194842104d601142d0811920d614ac29a853927860392022c0df0bca010c36381090bee0ca4015951307ae01142278104808b037c2f280430d8e04242fb8329073210941f280451aaa5e340158e0700fe136c298857900be0a3a084c04301be00ac70384252a26179436386c907ae1ad440e82ad03d207849768609078a107415083e50a16113c082830f025e042c4bf83dd0ae5041600888db0a55037e0cc802b91b60fe43c58043005604c400c86af2d920b74a658287051e25fc1358067021100ae1fc802b2d1654dc0b983f2812b156c09b80e480871b4406f804305b6048400c828f020a017643085c68087025403588db01be4fc402e83f305d20de43078a350552168c0218404822f4e040ff409591fa236c1d382e9072614ac1b1869f01be0394a1688db0a721b6c15c834b0fda1ff404a811705fa07fc448867508d9045e46d820f0a71037e172811701be0b8414183910692006451a8d96822f0e4c17041098292156a06fc28904d6598434f80190262236c06f855b0292041651a897e81bf0a2413a96610d3e006446d886701bd039618482b71589037ebc6828904ee348406f821b0ec607b206fd78d032a0e1c20e86a12c1502662ed828481270e84063858280f301e41f884451ec5020e71c843d0856448203cc3f1087e4c8a031c0630b421722031c5c9044e04ac09f8063017213fc05d8505042e0a34049894d04ce1d5434c839f0c7a148c36e837905d9018e0958363100e0e1405c8521044d010e9e4955d089d00ee031800c8063145c2dd8042802b0934125400b8722005400582dd0062097c12d803b1b36015c80790af217e3c1c84d8c170f01015eb7d8cb701c900ee04d8031802a002c16e828305ae00c4b7d91fd1e6a4e5a018c6f506920fbc2d2803b012200c4276819100ae01e485d8f072152357c85f4079845e045c02087b30f0605cc03c8411233d01e602087af0ede1ecc3c187ad0eda12b466691a280af0fbc041903880770fbc18d813903e500c614880310076015c8078ef5205640fc03c8ce880af015c85980838856003202bc3a3008208c43d687bf269a450421591428077451c82090bd23560e8c02095be802b0e4c00a403184b2476200ac3850132020c0238031002a00ec00582dd05060e3c16b840b0672143c9f8829104b63a342c980df076a0d4c0828cb700ae217a082d0e320ee0f8c8e740df9b36037c0828d730f5a08bc86d90a30f82427a082d0dd1eb641b4169802681bf10c406f8f0f007232da06fc2d3196e217c87884852181026604180470076002c16e828306c602ac18d83a706f20ce419680df0446099411b8099080e0f840d18b2904da042457f82b702090426243810915da2c045738af90db61a64a9d863d0fc6148a084c6f9056e0422136ca39146e336c08d41a384da068c14f823d152a0a6466d8aa0853f29f41688cdb14fd09b6252823d17f6300c66d82fa8347068c136829f047a2f4a14fc4f50a0a05f45eb828d17a909b65f1829919b6165a0d1d53b0df21f843cf882b0a0a09b40be81a30a6a15742708c2684db0bcc22e8bf281330264132422384b60e9c14f82a705520784ab540df8672102c12d851527e223849d8808681070de40414099a7e232fa041c0bf013e00ec00583390132037c196850f1042096412d808281bf0ee41988d0d0b1d026605f8223063604e401d82dd0b76366c11887b310220e1401d800b01320b7405582d7074e037c14f88c704da1cf439b867f099212442bd429f819a13bc11e85be84db2084122825b0bcd037e04f8c1b09c2346c0b6817301bd088e05f809f007607de3d58fae80770e1404d85a501220fbc00582dd050600ec148882104b209b40fb8657053e175ca3087ad0f7e0b541118f6d095a4a1216acf1b095a457214fcf13214e43bc0b982230f8e) (q (ReplayFast.packedGroup 6 0x1c40cc83d703d2130c25e922312ca487c03881992df2112c7ea40f781ee05142c640f78692054a07ac3d703ee105c41d40db8b522c62064c6c3232d02ee023918a817309841478339065a018a00ec01d0b8a598203ac10700d6135c006406ba0d60324083806b0cce04aa035c07500d6041c06484ff0cce02ea03ac0c9020e199c113406b80d641acb1780c9020e253403a8a95044e2af4550857d0eb2250c07c83e1063e4b5c53d4075929a0324083805100d641ac03a875901b604ac0ca8c57128603e41f0831d25ae2fc203ad62f0192041c05c8c1f00ea080c02393790f0e20945f292c51866158c63640db929a0324083805100d6081419180db04ce11bc46f80c9008e041c28286bf042e15b40f540db820e41ac3ac80c9040a0c8c1db88050f1a11f407c80f50156011c224856d03b101ae064804700d501d646480b880d741ac08380752a32032402880712c5e041c0a3819100d6234418d80da80d70644064962f020e2aa454a8227154203dc0b4831b117201ac1604191ac5e041c0ce8a95044e2a840c88168833b0324028962f020e067406dc50501b50676b17810703230c6c07288b8828f0324038906b2c5e041c0958c39157a315c0b4817b06362344072c86104c101ae130966110c201aa06bc1c100161c8a068c04708910326b1780c9020e13bc29580e5028e035c068414781ca0e4410984b9028a1e4c397859f0b960a3a072c391042615b432281c9291e02f40ce40d1820e034206bc33911f9034625282b7044e141410b40c9820e13bc29580c927e2537c0d582750486309c0728147038e0a0c0e040c9820e02e4277852b183e032429a856d0ac6309c61980d717ca2f8c413824110860344a2481908193041c277852b27f21cac3b184a52dae06440648c2701ae2f8c19694d081930e743a481070172307c064863d152a080c10981b718662f9420786dd0302209c41485810e52210c34b8be30a3a28a461741b78e564b040c49423036e4acc974858d156106ae0838a950356555c28284a481cb039427741ab820e13bc2b180e580b24b9206bc107152a056c1cf80b908fa080c2778c1f0c7a032406b85631866103c733818101fe064206bc107183e18f4277819727f21d24395876325825b5c25281910d3214fc6198d9928461ba414340b586f236c204fc019010718d402840619c72020c71a40599a6e0e5a023c051008e02bc05a800c808f011c0128d41001a111404d8ee11f1a10b40b980a71f6e12cc7ce85dd10ea3efa023c1ab004a035c006844508823ee479690b907f2027c2ee80e5233a011c26b8059068201848bc41ab815e06ac7dc8441001906ae222800c81b7310c3998169042d02be0078051001a02bc005844f06ae41aca8c81070afa036c0fa91850dfa470a06dc051032a11f42828574815f08541078215001e014405786f3059e0032057c00b06ae06ac0de804f01ca4e148359519129a1c8ca1280db25ca02bc39797a910de118c017833b07f6321c0f94215801a003c0058357020e135c8358075aa32253403a420f801e01860058468801f018400683fb001e4c843688051041e0cdc21580e523522da48cc400f80c200341fd8051088a10b42208fbf1f72029c00740618da24c84030420f801a42ec0fac65500a1079679986fb1e59003e7db8fbb001e3ec20f1cf251dea3c5479984751e55011e08385a4802f0e4c1e581e3009a0ba40f1804d009e005c609861f0956011c2d885b3265213742f384a903ca07d419e94c7089e002465b81f683eb56a473484f32eb1011e0f1804f008e187c0fa41e3820e171a0dbc567092e14b20c8cbfd056e0bb2075c21329b901460288f3101d646540c883fb234106460288f3101d646541ff91c10bd6471435f8ca92179047e92086d081d74714261938680a30144038819101d606f4134811e81d73ef407591bd08860032075c20f0322471402891c10d7e135421680eb014e46e4258821d0e8e0852028c20f032201442f28a5127c60fe400684d3237a110c2148fbd07de06dc3144191a082087c01ad1c5217a06447989041006a12b48e04035a0820644798817303c646f48208221238a382c2f286050636064479880351ae2444c263825b193e1ad469a91b9014e133c129858a83c741048e281911e62132c0f14221a2fa41040c88f31006a088488986890efe1ebc11690bc84430644798820f044246840c890411e6245f40b883f923821b1400690bd04d224cc3c5817b08fe304452a4221a0820644798917d00b242f470583c6832341040c883ff043f42f43fc9194841f083c8e2421b882e1132107d195217a51a440987b5091107ce72a833c83db154c1c141e98d2606620f0d0bd215a1bf485f41bf884623f20dec067009a0b742e341a3813e02fa088c1110d062c6c0014199800a00940cc419d8e5e1e4a0ccc15722de47fc32b920082af00140cc800502ae0ffc32a865922f506661ff921121960fec3114157800a0ffc2f69220800b3d0c0ab8f3f1e92110421586631e8e3d0405383ef082e3d2c7a28197037a001411d86fd15763c220abcf49087a3d0a029c79307ba014a084c4032ee902b60648108807f15549bb884d10fe4d1c42587ed10ae11fc3a7839d28ae4f740be87d70db61fd405687050ce2055c0498585018a00fa0cacfed02550506736831280ab) (ReplayFast.packedGroup 6 0x86449a8b4704e6347c5ab86d9034e02b41b18b5125ca08041618d8c81ab292c28380a481531b6c08540a585fa292c101814301aa2d6445d884b108202a45ae863501fa31c423e82250ba618140528b470db6042c1b189830c7618e410c8ac502f6241c4858d9d0d0a19bc5a995f5029e1b445ab82e72eae0cbc2b381891b2214ba06ac0a916ba0bf40528b4704322b14835817a807f05f43a6847f0aaa00fa054c0a5168e05ec17e81910c3e2d641b181070eae492456240a582f602940f88b5c814b03f404140a182e6094204cc50714bd02361bb861e80b30b74688401f8132089c09981a50eae0294046801f00b24b94115863d039a5b44168401f8152038404c8227003e046c09980a101ba069445d8857100e11e411981291c2a23a406a831b0b320df416841298266069423c801f0236028406e81b1046623d206ac099044e007c08d8133014203740d288bb109a4d1c4258841014a023430f81f106c60b446968e60815302640948226813304cc0d28479003e046c05080dd014a0234379863501aa33ec2bc87c506c63afc1689467013202a2099c191044e168406ac63501ba0294046801f023603841b5813f286a08cc06a822a81bb0294046801f023614f42a481a50322089a054c0a5011a1b6400f8757023634ac28c884b090212840548a8102cd02a634c869703064bdc0cd40a5815216840528479034902a606e8227003e046c054823301c24e8c3ff887f0ffa4d3c402879f10021f741b583a70e9a06c431f813305a236dc1bc8a9b039e09ac0c182b9053a07440ea86350aba068438381310e3e0ba418d82fe82670374113801f023602a411980e127461ffc43f836b0d55029606e8227015206c400f811b014a069409a80e106d604ca09ac385067e07ea099c635287d029605480dd044e04cc00f811b092a00a416883730dde064c1af835d0fa64c5c2aa874d036218fc54d818303f631ac19a81670d32029409a86f7295218147d64135815203741138133003e046c24a802905a20dcc0fd8e4f01560cd417481312cc500a63e9884d268e212c3f6855527ba00a415c8131070a0b9a099c01f02360384119845481bb0374094c761227607ea06ec191034a11e40b183270152007c08d80e1046603740ce891681bb14040b340a98152089c1c98d1f05a203740708761131d037600f811b032202840d28553117621349a3886a815302a40d2874d003e046c06e828d129a0c9c115863d1a3e0b441b4889f025222340b387ed0d9a1a649ee869503060ae40b58319048207ea06ec0a9034a03742af81331a3e0b42099c24b0253007c08d8369064e227c44a879f0e9a18d42ae936104d658d40708d611c89037631a801f02361574948801f023615f431a855d01ab193406e874d003e046c9f8943b04d64d8416840a988f2007c24a811b1a3e32bc16840998c7e06c200fc01f020e089a00fc01f034a02649e581670152140419340a9829e026421781fa8133007c0d285510c6a11e41c880e10132213443f894905a204d4193814f01523a8405e823281530c6c47e401f8722064411386352c5e04a43b19559064e05bc2ab80d5026a1a9416893d70db6227c0468895111a007c0c087fb0fda12041a7942f1a621844135840d06f6052c05441298c6a059c3a6839103820c9c0a78133034a0264094847910a21c8436c86db10e6199404682d1205208ca099c1c12a320c9a094c39102ce03840d281290132042c42b8367100e0b448f282c30592060c1ca83d3262606c406c8132838318d43a680d5026a572c168888d1126140443981a502de2534115857d0c7a2ddc35b86cc82df066c83584f702cd04d607f80d501c206c411981350c6a155c0b7808d0b7a007c1158483129a066a0b7c37f0ac6460a09ac1b10c7e08cc0d28129130504cea25823281ab03841b382d101aa020a06cc0d90b1a331205ec18729fe1cdc95382c904e6512c6cb80bd19890356b648232803f1d34070813302361b6443d81cb0302362c61e82d104660fcc18d82732896007c06a856911f904ce1b5817f10f502660d28129146500be13c802e81271594a468990807f00fc09988b0807f4ddc4269347041600fc09a802880db5e6c425934f262e215c31f93f71bea1d5c75586e5270622840368343068a024c052809902de1ae419292d319dd06de15d8018835703e4002419d86c6187a0ccd00d1f525d047f141958032011a0c8c3930ee2065411a8190832b0e4c3af870f0dc2126c69b828a83230e4c3af870f0dbe39bc2b5849b0ee23fcc1a484a703ee172c0c881f71b360b9c17493d3060a3b6403081db09310646004907f2e7e191a0b1c5652ea5026631f80c7056a0e8404c816282a722d41ca8393028e0e44a36881e828f30d45f096ae82575e04a8c85a1095603e49c583fb24b2143caf08395103e5b2415b841b043230d206fcc1d01be12ac045938b0a2a0b2c1fd83db1bfa57b473d88b681bf12ac0238051001a19548fe404181f201048b180510dea003cb7d80df196e465c8c98899206d037e24e900f1a8e42ec85f90af02ea5bb49a593db01be19b440786fb087a20f41c481c50a210106a8a80f90082548432c92d0808303e406086d12a6e01040ba85b5056e059a07cc071033203e465b812a828b00643258042825701c46e4819881eb0f5c07a856e81f3)))) (q (q (ReplayFast.packedGroup 6 0xaa069c0232c6a06445ce80d315aa0ce4aac810114ba0c5c5c882090b7e18d423e827106c6038c5c3831d02b61f6cb9188010e4a1f743ea82fe81c70ccc01140d3972236d418b402b8b7e2e4418b819100562e62068c09717a1024e30f808d811a024a04cc5030201023604680cf0131024e04680232bf62ea2046c3ab01260db40838ae3011a0c6c45a837d17360d94494408d8756024c1c9836d011a1b3c7504093820e141c51883ab011a141c119875b03220e4c69284fb012603446958e150f3a0c6c52d837d14b9023623d808c81a32f242838a66818b025c06240cf812e02b4062c50714d902b6afd8022812f025c046c08d0359025e011809711c602b45d4836d08fe082c2c884fb130635e44ba94c71169030e161967105c60c442b440ad8186486c23f80ad0416154431a86691af21b0411240c3812e02e64718022815b025c2c8802311c6145204bc09715c6141c518409b8a9609a204bc5550416008c23d80b10c9e254c426882300f60adc31a845307ae025c1b68b9b06e60a1c13c8a6b066a393c1e483fd0a0634e40ac40978a0e297c011833514ba393c1c282ef071e0f24246407b88f61d3c069950301ce031406180b12a0a155404b820b0c9e213441186350cd22114112845308a21c8431c8781099a202c40985df102a20bc3c28681082a01ec27f8cd70a310236283801e810f2b744a68ad880e711fc014406b8416081c00f406594da36d4518402b88fe01aa011c0231666064459b80430105008e0328101004600aa032ca45062611fc3ab8065157e153c02181370282025a032c04300a2041c0434023811a008c1c58a45005a0192011c08d075e2cdc25586b50626082c3ab847f00862afc2aa87d3109a208c522814101a6260c31a845300e61c8463885df004502360218051014a0c4c23f808c80cb0c4c23f804300ca0294028808d80d6021e31a8b3680d7187c275810880cb0c4c1018065165601ac1d78b3680d70c4c23f802927962afa032cb310eae0c4c23f82030086023459b95410a7621349a393cb157e05fc0a0819f02e6034a02dc05b051e0de400880639d363fca02dc4b900b60a0c2e3405b80a6053c1c896610372380c03a8cc300d6345202cc0a51d2a06ec6568b4e80a7009402984b900ca28d4aae80590b8212dc02d8287051e36bc0df85c680b71854310801900220e4416d811901a211cc1fe8de1010d016630a80190c12183c02d80530c2a183c25c806300ca0164141809d0b8e21844b7405989720a1c31482db00b20d2445b823e80a71854310801900a2014c22b4063883a12e41c38a3500c5019625c86150032182430787350e7a1a8435383bf00b6018e13e839126ca18c202dc289277210b2029c6150032234201eca9314822af43c48a84802305dc1c280108043107c1e1401180220ffc01081770c2a0fe42f2809b0c0600f4144826106f20634a50839107ae059408980070b4e0f0c274403d851209841bc818d294201941c98391007a016c0298245029255ca02dc15300b613042d3405b85b613541a6403d831a09ac1eb804700b6001c20285a7003e00f4178405b874e074c23b8241046613bc06685bf026e150a010c5e5004206544aa8043008d00860ca85e507fe00440bb817b0506180c9e4802102c207bc0a2804680430e14523401187f20ffc07683f90022002c0b1401180b60d8c008800d024603c418d83f900420db40058113051209acb30967d06f20cb406684ef0b7e0e9c11983b1195e519436d850502b60dd43f683a5021e1ff492c80e32b5a02b2010c0110bca048c64f80f100b60fe41ff83d70042002c148800707be0034144826b04e65984b3e832d090e02e4067822905e6049403181270ea618f4a3286db0d32142205cc113103603a41168f192b763d9a010c0110bca048c64f881d0a9603c402d83f90042077c0f78e07054e1cbc14182d725da0a44b30967d0172138caf684c90a6e15dc0a640b9a5da0b2c00640218bca0fe40918c9f0022207405c832d024603c402d831b0c0a026cb30967d004102e625f84f080431d641b183a70766200c439800d056e008400f825509fe093a010c759056e18f403186350cbd00462f28123193e03c402d831b07f20f5c30280210c2e0294a8985f3002204a405c81ef2de5004600880fb16ce37ec0a8412982d60b9a091c0f100b61ad430a80fd001903c61c2817681db194c14740b9993e192a02dc5e502de327c1fc83ff0296026c76d828f05120de405c804701e203b47738ef11dbe3b7477785d90bde016c21587271dd20a4466f40b987fe0fe42f2816f193e052c04d8289051e0de40c6967d01720144094812303c6059c05381e482474434222930b1f3902e604d8e4f2cc259f41478379051209ac1ff83f90bca05bc64f818d06c6197432c8183024602e4295412386361b6c0c093a50246033467e83a70a6a30f20c1c3f9031a11bc13f41818aba4d820b7c615032905ae04d895082cf3b8421c8f2682c70a241bc818c8297026c724412988fa04a209ac1bd051d04ce1be8a48825311bc133411bacc218acb8940e1a9be0d841404075814a117c15b80510c6a01d206ec52500a10356967829a81a7082c0f640ad819e034c27f801e814b03545ac80ad14960294282951916a502b606a8b5903222d74052875305fa2b140fe848f0c6a) (ReplayFast.packedGroup 6 0x212c9a7803f064603f4a038363003a2b0c233828700b309ac1399383004500760598029014a081401581970286005c01f832301fa501c032806d00460d8c0bd831d063601ac00e805880d756f40c385ff04e65b5c9538b4503161cac33486050555019601480a5002e0814015803f064603f406e403f828622ec42b88070166029449796e11012010c23380ff08c100ae00b937f022e014200bc3930322187cb3e80171a2900a600f803f14aa01ac23f8065005601cc5179467149200a452c8761071a516c00b8f5e80e701cc0bd80650056007c01f8a5508fe01aca338e030716041c5248a590db6115c0a188bb00a231244258687108205b4195802d0402294ca248a4c80e7236c032c07500e60d8c30f83f300c901d603983f3014a007c01f8a5508fe050c750831b00ea226c517836b06ca04cc52c407387e6029400f803f14aa11fc0a19406807f00fc9c283f30322019622b8050807f06441b1803f014a0fcc00f820914b2115c0a1847d041900fe0c88a59003e0e2c1b98a2f04322922015c02b004600fc52a8065003e190c0838a2e80cb00fc021802b14aa01ac011863f1306296201fc385050e238c7278335013a0ff4174402b8ece44ec00f87672c6a0644011804308ae29640bd863f08fa394ca36874d10e228bc43f838b02760724529815d02bd008e011803f005601cc1b8833e8057019403d8ba900560404282806514bd00ae0328a5f00ca01ec5d4829b007e021c0448ad70056157c5d2835b173e2534961402b80ca0a6c01f81911756022456b82190056157406a9697010e401c84880b50afd0226032803f03225a5c0438bab0ada053c20c8ba50a8a4242043c065010e2ea40118a5f06720222043c06514be02e4032803f03222eac0438ba9011a024c5d1828d129a2e940798b9e8127019452f8087259102360328a5f010e2ea49618065007e06445d5828d129a2e946838b9e811305d40b981aa810f04c401f8023067219d4368870b05ca00442ed8cf4807f0234043803f011102360438065011a0a6c3ab808906c6041c1c08ad7249200aa046c07306e20226043808900f6025a044c08700ca02240498baa8113008c15d8087019e02b2043c02300ca2e9c0398373057602b4143827b14d20cd41778ca5171a077419080f911b2026a032c065010e01ec0468a6880cb021c1d581910132022400f823314da08240328a31042615b40a784190196299c0158a830c6a15141b3946280cb021c00f8191032e019204cc08700f629aa044c10109ee021c00f809914ca02244a6816914c102261d58087003e0224343807b00460c6c45a81c314ce1504181836701850266043801f03220192044c19114da021e043808903220a8c03d8bd10d5a2ed44a684ff17890226043807b011a02a4044810715c1022603d808d052611f405683d5100a1e343cf83ab010e02a41c9832306ea02c468b886503a21c5429a80a0810f01ec0468087052602b41ea880310e61ffc43f83ab06460dd4102847d1b6a1ab431a8ae1176213fc43c8e5307222f0439083eb0a0a04040a7808918322f1c35f85450e05021e04c8db501a201ec043951915c5021e06980d101320f543ff887f010e15b40a7839101d60312043c6ad09fe021a069c0d101c6034c073828d083213fc56e40e7aa322b7a071cdb50131034604c8db50202034428280d380f62b8c67f8bc881a3026415b807b0756141457180d1116a24bc401887309f22f0c4a689871765034603d82b700460cb40688bc301a6030e061802a81a716e438e40d180460cb415b95e525fe00ac15c8367262215c204cc07b035a026405cc5050201026603d81ad064602e43ed87ff10fe0264068813f055d0346109856d0832053c15980cb018b151431a8949005502e603d81ad06460eac102863501720334109856d0832053c15980cb0a8a1b647bd802a817318d403d81ad0646157433986d9013313fc04c40ad811a2f32054c0ad179d023604680ac8133075c14682b2807f0de401f40938726024a03dc0230672358c011403f815a01cc0158023007e13bc5d5807b15ca02a41b18339130a026453640a9807e00ac03984ef175601ec57282a3015a008ca048805262e185453680a90a0604047328c83179501ee151847f06ca245a01fc07b00e659ec01580c50172248c4938ad706d200fc52f40b98db602e2062c0732cf600ac36d83ad021501ee01586db00e601ec14d806b01730d9c085407b805601cc03d81010a9a02e42818a5e81730d9ca01407b841600ac36d80ad0046042c1b18339130901ce015807b00e502b606280d080e702b453680730172034c53440738046007cb1a884f279629a40fc8073146102b60c88a69075e02e203dc07b01c602b40698bce81c702e463580228173033c04680d0815313f45e2407b817200ac06986db0046097403d8ae1012e0aec1b1810a80f700ac069807b04320a4a03dc369015100ae0158b9b00f603145cc80e315aa58bc0158b9b00f603145cc8a5d062e2e443568b93129a2e5a071c31700f62e740718db51721038e0158b9b00f603145cc80d3ab72008a03dc02b032202345cc402b80f600ac5ce407b81a62e6418b847f04161ad4490891d0046154431a833901c6260c334807b044a18e431d8ad50ba60e444c281010d0a3672071c5bf070a06da015c0230b86)) (q (ReplayFast.packedGroup 6 0x4c17240278006003c134401b8006003c00882688007000c0de8e49000700ac0008003037a3924001c011001e000c00d8f85189e1ec443680268037000c008800f002600b4780801b00ee1ec4436800f0022004c79c8f870c1637947bf8f79014e06a2016c0770f6221b400186570026003c77a8f1d0ed63cca001c0030057004c00dc00b05cd000e01b822d0f661e5c00880130006006c8f390952b4a4a9200dc5d7000600d400d865b2111006e256817300664032001c0110056000c009903f22d2006c8e140038022000c08a80e909b100ae32b8046804f004c007812f1f0a3c0c3b58f3a8037131c1f14013802e006c0098011001e56d200dc0170026004400782690056030411787b30f2e0b640138265060a36c4143801b005a0044057804f005e0b24209402f9b220a9438c83a50f260a5ca9b968b021a4c12016c0130022003c1328269060a009c015801b050e02bc02782d90672136c0968d9106ae39ec075851480370a1c6d8804f046a14c40d9801b1b523682015c28f004f004c008800f19a9006e164802e8027005c01c8d9b002600ac12d94df066a0cb419c82d90036003cb6490471b221374813854b004e015c65b8677007606442f48611005900ee16c902709ba144c004403980360ba400d8013001e098412180948057005c007826525c209a2009c0170026366c16c801b001e0cb419a802b04b6015c6d882870c1a184c01c922d0bb6409c1d2402b801e3572013ceaf001e00c411d85ab004e234a009c017002600ac00780e48057006c1744013802e003c13482610bee00ac12b80130036011201cc0a300aa0dba015c01b05d2003c13082470129006e16d801b001609bc007801b0056005c6b1801705720a0c1bc838507260e4401c94c3046649cc064803c8073364426e902702da0ea45b7402ba6d200140ba8efa801b014421e800c80370b5c1378d9b031e1ecc3c18797001e005c134860300364da403e83510011006e7728efb0072006a00fc0792645006e0ba8c5d003d003e00d8017005600940d782630076009408f83fb07ae01c41318157001e21841e48379000e13040c683cf08e60a22015c01b004a005c0d78263005600ee43083f48057006c012801704c621841e485e70da20e4c1bc82db00e206ac0428049080200ec01484b5069a00ac368804902921344095830d043602ea01dc02504c6218436880710356021402480df005703dcb24859c803700940159241002e006c025808500760c6c09c800b016e02bc1fd8335050e3b648f28b1708760b2ca8c802c8077006c1fd802b002e0964012828f05120de474d80470222196ca9f86bf036900b618582b70495006e00b808500560094761833504b2490418d801b005a04e4005819701ae54642c682871a6e0434443803b1ab65d8c2d794df098a14142868008805b00ac12c828f05120de4031401b802e02140158025093e1ebc3b787b31022096418d802d0272002c0cb858d016e043400d94df0b26113c2b0806120fe00246ac813d0c0d006e00b833524820a1c042808b030a1454443844d07d2006a016d6612cfa18b471e8ff2805700940204029874e13a40a3881f047a106a00ec28919be10b200bc0170032020c0214017802e19ac0144017807e00ac00e8acf2796007401f802b159e32ac0158029002e0074021803f159e149c5b6817b042207fc3a68355029e02cc9bf802d28ce546c01180ab0f1d00b69bf80b3029e2d0434c839f071607fc3a68dc505ce0ae498c87df0fba21cc2db94ef0c7a008c5b1802d0401010e00b8042807f005c01f804380562e0c00e811d005100fe3a68635003a00ac0148355016600fc46780230432020ca3380190cd62d2a01fc63503fe1f1417594670046010c664402b803a4e141c2801d8056007483580588057019402c801900520294102801700565044402806b014a00a41028059003200ac032814308fa040a015c03f00ca016400c8029014a081400b8363158609cc015806d06d62b0423e8635063a056cb9196e112b61c944008ac70fba0c02036c36300b2005c561803f04e600ac68f8065014a2d3c0b4820116cd00fe0328059003202943ac80170046031c0368ac3013e2b4c058847d07a20ac45a78787269e00fa036c0650046016400c8029014a081400b9411100a200c4398aa300d72b4c0a1847d1555019602c80170032037202cc06500b2005c0a88029014a05ec191820500d601b423388910ffe21fc23381510a4a050c4c583bd1a3e023a036c06b00b2019400b8151005202940bd8323040a03fc29284610a72050c7b0406b80ca016400b8151005202940bd8323040a5b843ff887f00d614940a1894901fe0baa035c0a506460814b7087ff10fe05442338309028604fc658808f1a3e0baa032c059002e010c06e4059805202940bd801d07aa200c439806500d615b402c806d1546008a036c065003a01ac2b680590a6a05ec01480a507aa1ffc43f82b7040a11f431a8949041a0d8c05e8505169101ae00e8ecf00cb00a400b80a5003a05ec03583d5100a0adc036814308fa1ab4555806516cd01b60148017014a00740bd8db500d70adc1028ad3028611f43568635158e0834032c94d09fe165202cc17b0052005c2828b70807f0de402c802b858624e40f38358803b00ac0598029014a081400b81431176) (q (ReplayFast.packedGroup 5 0xe001839306f20e44005800100a600a4003800b002e184c00282db0002014c011802080070004002800b0022009c001802e800f001400580010022366c009801b0056003c36194690986203c436958305b60072002c379000a002c0008011000e09841728041008e05b401c84dd001a3642003c04107e50016005801100620004009801b0056003c00f8171020a1f243c04001800e002c0128001026a0b74000c00b0022011c00080091b620a1c41a8d9b06364794002825b0c2a1834309832d245a1374019803b008a00fc2998014800b002c00091e500120a1c00880db005a182430780192c020012016c00b00120a1c06d800123ca0044023828f1b6220d418d811b067a1ce4219851b058a0c1c070803700961634016806f002900b6005801109c2485c5398493005a2ac2004c3910001001600f802b001e012416680088003002c0088017008e00041438d9b0c26183412d832d05ce48b426e8033007605b401e803f00fe17a425181911b460012019c0471302007c015846b0011000600580110001008e97f8042801700d4028805f006500060058000804300840114003800603d2025c0d90045012600181e0808f000c0404045a08e008a021c2910a1d01060018730807f537c011403dad92008a01dc291074900e61488232806f0a446d7403580065452019c003217500be00190c8805b09d4011402b800642ba013c003219d007e001900e803b000c854401b80063c1a009c0032155003e00190be801b09040114009800642da003c335002d00160018e331e21000e00b8003001e0984004801300360e441c283790726000c007826900a600441308007000a004c01492ff0482143c0068f22803700b416f4009801e009c008801f000f006c004802b006e000c00982e11b3608c43d98811111200740268067034601440038cb7084e5be4b774007800e05e42fe401d8012006c01b80031b36066411887b30f062044444805102f234fa004c0030056002400e800f04c200b6026805c803b0a3c004c01b006e5ba43d988110f5a1efc0158391003a0134141802d052202fc0d18091269a0024218946922a5002689f8659001100b6001800f003a098413485f7050600ac02680ab07260de41c8838506c6006c01b96e90f6221b43d988110bba04c400980230742068c1c7861304ae10d407b83a700d20c54255815507b200b427780cd0b7e09240be8587052a4a72016d19722c20324ac1401d87260de41c883850006003c1348261003a0904029802902410076144826b07260de41c88385003600dcb7487b30f0600ac0988cdf003a217407784ef019a4a742df402b8006) (ReplayFast.packedGroup 1 0x40018385000a12e470185c71c9d00160018001068d000e00580250016000c000828705d20014130805a800b000c00082e11b620ba4147857f1059)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34815 : (runProg 6 (evenMask 217) (s34815,get4 s34815 0) p34815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h56 h76 h82 h86 h88 h90 h100 h102 h104 h108 h118 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34815 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,Z7024,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z4854,(R Z7650 u118 118),(R u15 Z762 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5683,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u113 Z2636 113),(R Z6448 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z173,Z3848,Z7148,Z173⟩,⟨Z1075,(R Z4995 u76 76),(R Z7813 u118 118),Z1075⟩,⟨Z2083,Z5891,Z2083,Z2083⟩,⟨Z2966,Z6616,Z2966,Z2966⟩⟩,⟨⟨(R Z400 u88 88),Z4184,(R (R Z7288 u82 82) u118 118),(R Z400 u88 88)⟩,⟨Z1366,Z5147,Z1366,Z1366⟩,⟨(R u44 Z2254 44),(R Z6102 u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3197,Z6745,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),Z4678,(R (R Z7515 u88 88) u104 104),(R u15 Z634 15)⟩,⟨(R u86 Z1535 86),(R Z5308 u20 20),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6242,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3355,(R Z6879 u118 118),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,Z7057,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4892,(R Z7685 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),Z5732,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2738 113),(R Z6488 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3884,(R (R Z7181 u82 82) u104 104),(R u65 Z232 65)⟩,⟨Z1155,(R Z5035 u76 76),(R Z7849 u118 118),Z1155⟩,⟨Z2130,Z5990,Z2130,Z2130⟩,⟨(R u127 Z3045 127),(R Z6644 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4323,Z7354,(R u65 Z440 65)⟩,⟨Z1404,Z5185,Z1404,Z1404⟩,⟨Z2327,Z6140,Z2327,Z2327⟩,⟨(R u63 Z3238 63),(R Z6795 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z694,(R Z4744 u76 76),(R (R Z7537 u88 88) u118 118),Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5457,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6282,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3458,(R Z6907 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R (R Z7093 u88 88) u118 118),(R u1 Z43 1)⟩,⟨Z948,(R Z4919 u76 76),Z7733,Z948⟩,⟨(R u38 Z1938 38),Z5821,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z2824 63),Z6554,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z300,Z4034,(R Z7219 u82 82),Z300⟩,⟨(R Z1260 u26 26),(R Z5060 u20 20),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2149 44),(R Z6026 u122 122),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3086,(R Z6694 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R Z484 u26 26),Z4448,(R Z7403 u88 88),(R Z484 u26 26)⟩,⟨Z1452,(R Z5243 u20 20),Z1452,Z1452⟩,⟨Z2354,(R Z6170 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3259 127),Z6821,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z719,(R Z4771 u20 20),(R (R Z7564 u88 88) u118 118),Z719⟩,⟨Z1655,Z5495,Z1655,Z1655⟩,⟨(R u113 Z2534 113),(R Z6362 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3519,Z6961,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,Z7120,(R u65 Z117 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4958 u76 76),(R Z7765 u122 122),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2016,Z5843,Z2016,Z2016⟩,⟨(R u56 Z2881 56),Z6580,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z353,(R Z4100 u76 76),(R Z7254 u82 82),Z353⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),Z5098,(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6068,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3152 127),(R Z6717 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4540,(R Z7491 u88 88),(R u15 Z531 15)⟩,⟨Z1499,(R Z5287 u20 20),Z1499,Z1499⟩,⟨Z2377,(R Z6204 u82 82),Z2377,Z2377⟩,⟨(R u127 Z3294 127),Z6844,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4808,(R Z7615 u104 104),(R u79 Z744 79)⟩,⟨Z1765,Z5604,Z1765,Z1765⟩,⟨(R u49 Z2550 49),(R (R Z6395 u88 88) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3578,Z6998,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R Z7034 u118 118),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),Z4876,(R Z7660 u104 104),(R u15 Z766 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5692,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u100 Z2681 100),Z6460,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u100 Z180 100),Z3866,(R (R Z7156 u104 104) u118 118),(R u100 Z180 100)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5004 u76 76),(R Z7820 u104 104),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2105,Z5958,Z2105,Z2105⟩,⟨Z2986,(R Z6624 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4210 u20 20),(R Z7308 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1375,Z5168,Z1375,Z1375⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6114 u88 88),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3202,(R Z6752 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z648 79),Z4692,(R (R Z7521 u88 88) u122 122),(R u79 Z648 79)⟩,⟨(R u90 Z1539 90),Z5432,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6250,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3393,(R (R Z6883 u118 118) u122 122),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R Z7067 u122 122),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4899,(R Z7695 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1926 38),Z5738,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2745 113),Z6518,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z244,Z3978,(R (R Z7202 u82 82) u88 88),Z244⟩,⟨(R Z1177 u88 88),(R Z5041 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,Z5998,Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R (R Z6652 u104 104) u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4328,(R Z7361 u122 122),(R u65 Z449 65)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5192,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2339,Z6146,Z2339,Z2339⟩,⟨(R u63 Z3247 63),(R (R Z6799 u88 88) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z702,(R Z4749 u76 76),(R Z7543 u88 88),Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5462,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6290 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,(R (R Z6915 u82 82) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7107,(R u65 Z63 65)⟩,⟨Z952,(R (R Z4925 u20 20) u76 76),Z7744,Z952⟩,⟨(R u38 Z1942 38),Z5826,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2849 127),(R Z6562 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4056 u20 20) u76 76),(R Z7228 u82 82),(R u15 Z309 15)⟩,⟨(R u90 Z1267 90),(R Z5066 u20 20),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2153,Z6031,Z2153,Z2153⟩,⟨Z3115,(R Z6699 u122 122),Z3115,Z3115⟩⟩,⟨⟨(R u90 Z495 90),Z4472,(R Z7437 u104 104),(R u90 Z495 90)⟩,⟨Z1465,(R Z5251 u20 20),Z1465,Z1465⟩,⟨Z2358,(R (R Z6178 u82 82) u88 88),Z2358,Z2358⟩,⟨Z3264,(R Z6827 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z723,(R Z4777 u20 20),(R Z7581 u104 104),Z723⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5501,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6367 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3525,Z6973,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R Z7126 u118 118),(R u65 Z128 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4962 u76 76),(R Z7774 u118 118),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2028 u104 104),Z5852,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u56 Z2885 56),Z6591,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z365,(R Z4114 u76 76),(R (R Z7258 u82 82) u104 104),Z365⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),Z5125,(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨Z2229,(R Z6074 u104 104),Z2229,Z2229⟩,⟨(R u127 Z3163 127),Z6723,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4552,(R Z7498 u88 88),(R u79 Z556 79)⟩,⟨Z1510,(R Z5292 u20 20),Z1510,Z1510⟩,⟨Z2384,(R Z6210 u82 82),Z2384,Z2384⟩,⟨(R Z3316 u120 120),(R Z6856 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u79 Z748 79),Z4827,(R Z7631 u122 122),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),Z5631,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2594,Z6410,Z2594,Z2594⟩,⟨Z3585,Z7006,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R Z7041 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z787 79),Z4881,(R Z7670 u104 104),(R u79 Z787 79)⟩,⟨(R u38 Z1874 38),Z5704,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2688,(R Z6468 u104 104),Z2688,Z2688⟩⟩,⟨⟨Z194,Z3875,(R Z7168 u118 118),Z194⟩,⟨Z1129,(R Z5008 u76 76),(R (R Z7828 u104 104) u118 118),Z1129⟩,⟨Z2112,Z5966,Z2112,Z2112⟩,⟨(R Z2990 u26 26),(R Z6630 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4232 u20 20),(R Z7317 u88 88),(R u1 Z411 1)⟩,⟨Z1388,Z5173,Z1388,Z1388⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6124,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R Z3226 u122 122),(R (R Z6757 u82 82) u104 104),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z659 79),Z4720,(R Z7527 u88 88),(R u79 Z659 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5443,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2454,Z6262,Z2454,Z2454⟩,⟨Z3412,Z6890,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3699,(R Z7080 u118 118),Z35⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4906 u76 76),Z7706,(R (R Z887 u20 20) u22 22)⟩,⟨(R u38 Z1930 38),Z5745,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2761 38),Z6539,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u38 Z262 38),Z3998,(R (R Z7206 u82 82) u88 88),(R u38 Z262 38)⟩,⟨Z1190,(R Z5046 u76 76),Z1190,Z1190⟩,⟨(R u44 Z2139 44),Z6007,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3063 127),(R Z6666 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,Z4350,(R Z7379 u104 104),Z459⟩,⟨Z1425,(R Z5217 u20 20),Z1425,Z1425⟩,⟨Z2345,Z6155,Z2345,Z2345⟩,⟨(R u127 Z3251 127),(R (R Z6804 u88 88) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z711,Z4755,(R (R Z7548 u88 88) u104 104),Z711⟩,⟨Z1628,Z5484,Z1628,Z1628⟩,⟨(R u113 Z2526 113),Z6310,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3493,(R Z6950 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R Z7111 u104 104),(R u65 Z70 65)⟩,⟨Z965,(R (R Z4931 u20 20) u76 76),(R Z7750 u104 104),Z965⟩,⟨(R u38 Z1948 38),Z5831,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u56 Z2860 56),(R Z6567 u122 122),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4076 u76 76),(R Z7238 u82 82),(R u79 Z334 79)⟩,⟨Z1277,(R Z5071 u20 20),Z1277,Z1277⟩,⟨Z2169,Z6042,Z2169,Z2169⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6706 u122 122),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z505 90),Z4500,(R Z7466 u118 118),(R u90 Z505 90)⟩,⟨Z1473,(R Z5260 u20 20),Z1473,Z1473⟩,⟨(R u38 Z2362 38),(R Z6188 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3268 63),(R Z6832 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4782 u20 20),(R Z7596 u122 122),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5508,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),(R (R Z6374 u88 88) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3543,Z6978,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,Z3827,Z7131,Z141⟩,⟨Z1049,(R Z4983 u76 76),(R (R Z7781 u104 104) u122 122),Z1049⟩,⟨(R u38 Z2034 38),Z5858,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2921 49),(R Z6600 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z372,(R Z4124 u20 20),(R (R Z7271 u82 82) u122 122),Z372⟩,⟨Z1345,Z5131,Z1345,Z1345⟩,⟨(R Z2240 u108 108),Z6086,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3175,(R Z6730 u122 122),Z3175,Z3175⟩⟩,⟨⟨Z579,Z4636,(R Z7503 u88 88),Z579⟩,⟨(R u90 Z1527 90),(R Z5297 u20 20),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2393,(R Z6222 u82 82),Z2393,Z2393⟩,⟨Z3323,(R Z6865 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z752 79),Z4838,Z7639,(R u79 Z752 79)⟩,⟨(R u100 Z1799 100),Z5652,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2621 113),Z6418,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3593,Z7013,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R (R Z7046 u82 82) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z794 79),Z4887,(R Z7676 u118 118),(R u79 Z794 79)⟩,⟨Z1912,Z5727,Z1912,Z1912⟩,⟨Z2700,Z6482,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R (R Z7172 u118 118) u122 122),(R u65 Z221 65)⟩,⟨Z1136,(R Z5030 u76 76),(R (R (R Z7832 u104 104) u118 118) u122 122),Z1136⟩,⟨Z2119,Z5978,Z2119,Z2119⟩,⟨(R u63 Z3025 63),(R Z6639 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4250 u20 20),(R Z7336 u104 104),(R u1 Z424 1)⟩,⟨Z1393,Z5178,Z1393,Z1393⟩,⟨Z2318,Z6134,Z2318,Z2318⟩,⟨(R u63 Z3232 63),(R Z6772 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z682,(R Z4738 u76 76),(R Z7531 u88 88),Z682⟩,⟨Z1553,Z5450,Z1553,Z1553⟩,⟨(R (R Z2501 u104 104) u108 108),Z6270,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3420,Z6898,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R Z7087 u88 88),(R u1 Z39 1)⟩,⟨Z937,(R Z4913 u76 76),(R (R Z7716 u104 104) u118 118),Z937⟩,⟨(R u38 Z1934 38),Z5752,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 (R u56 Z2808 56) 63),(R Z6544 u104 104),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩⟩,⟨⟨(R u86 Z285 86),Z4018,(R (R Z7211 u82 82) u88 88),(R u86 Z285 86)⟩,⟨Z1235,(R Z5052 u76 76),Z1235,Z1235⟩,⟨Z2145,Z6019,Z2145,Z2145⟩,⟨Z3080,(R Z6671 u122 122),Z3080,Z3080⟩⟩,⟨⟨(R Z480 u26 26),Z4366,(R Z7387 u122 122),(R Z480 u26 26)⟩,⟨(R u90 Z1435 90),(R Z5235 u20 20),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u38 Z2350 38),(R Z6164 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3255 127),Z6815,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z715,Z4762,(R (R Z7555 u88 88) u118 118),Z715⟩,⟨Z1644,Z5489,Z1644,Z1644⟩,⟨(R u113 Z2530 113),(R Z6346 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3500,(R Z6955 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R Z7116 u118 118),(R u1 Z92 1)⟩,⟨Z1004,(R (R Z4936 u20 20) u76 76),Z7755,Z1004⟩,⟨Z1998,Z5838,Z1998,Z1998⟩,⟨(R u56 Z2875 56),(R Z6574 u104 104),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4093 u76 76),(R (R Z7246 u82 82) u118 118),(R u79 Z343 79)⟩,⟨(R u90 Z1317 90),Z5094,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2184 u108 108),Z6062,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3127 63),(R (R Z6712 u118 118) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4532,(R (R Z7472 u104 104) u118 118),(R u15 Z517 15)⟩,⟨Z1494,(R Z5264 u20 20),Z1494,Z1494⟩,⟨(R u38 Z2366 38),(R Z6196 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 (R u56 Z3273 56) 63),(R Z6838 u122 122),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4802,(R Z7605 u104 104),(R u15 Z739 15)⟩,⟨(R Z1736 u36 36),Z5596,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2546 49),(R Z6387 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3560,Z6993,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3832,(R Z7136 u122 122),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 Z1057 86),(R Z4989 u76 76),(R Z7797 u104 104),(R u86 Z1057 86)⟩,⟨(R u56 (R u38 Z2044 38) 56),Z5865,(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨(R u113 Z2955 113),Z6607,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z378,Z4148,(R (R (R Z7276 u82 82) u104 104) u118 118),Z378⟩,⟨Z1355,Z5140,Z1355,Z1355⟩,⟨(R u44 Z2246 44),(R Z6094 u118 118),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3188,Z6737,Z3188,Z3188⟩⟩,⟨⟨(R u44 Z585 44),Z4658,(R Z7508 u88 88),(R u44 Z585 44)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5302 u20 20),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R Z2398 u102 102),(R (R Z6230 u82 82) u122 122),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3335,Z6871,Z3335,Z3335⟩⟩,⟨⟨Z758,Z4848,(R Z7645 u104 104),Z758⟩,⟨(R u100 Z1847 100),Z5659,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2632 113),Z6434,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3604,(R Z7018 u104 104),Z3604,Z3604⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R Z7026 u122 122),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4855,(R Z7651 u122 122),(R u15 Z763 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5685,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2645,Z6454,Z2645,Z2645⟩⟩,⟨⟨(R u100 Z174 100),Z3849,(R Z7150 u118 118),(R u100 Z174 100)⟩,⟨(R u86 Z1110 86),(R Z4997 u76 76),(R Z7815 u118 118),(R u86 Z1110 86)⟩,⟨Z2084,Z5915,Z2084,Z2084⟩,⟨Z2968,Z6620,Z2968,Z2968⟩⟩,⟨⟨(R Z401 u104 104),(R Z4194 u20 20),(R (R Z7290 u82 82) u118 118),(R Z401 u104 104)⟩,⟨Z1367,Z5165,Z1367,Z1367⟩,⟨(R u44 Z2255 44),(R Z6104 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3198,(R Z6746 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z645 79),Z4680,(R Z7518 u88 88),(R u79 Z645 79)⟩,⟨Z1536,(R Z5309 u20 20),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6244,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,(R Z6880 u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,Z7058,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4893,(R (R Z7687 u118 118) u122 122),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),Z5734,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2739 113),(R Z6490 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R Z7192 u82 82),(R u65 Z237 65)⟩,⟨Z1167,(R Z5036 u76 76),(R (R Z7851 u118 118) u122 122),Z1167⟩,⟨Z2131,Z5992,Z2131,Z2131⟩,⟨(R u127 Z3049 127),(R (R Z6647 u104 104) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4325,(R Z7355 u104 104),(R u65 Z441 65)⟩,⟨Z1413,Z5186,Z1413,Z1413⟩,⟨Z2328,(R Z6142 u104 104),Z2328,Z2328⟩,⟨(R u63 Z3239 63),(R Z6796 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z695,(R Z4745 u76 76),(R (R Z7538 u88 88) u122 122),Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5458,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2509 49),Z6283,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3460,(R Z6909 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R (R Z7094 u88 88) u122 122),(R u1 Z44 1)⟩,⟨Z949,(R Z4920 u76 76),(R Z7734 u104 104),Z949⟩,⟨(R u38 Z1939 38),Z5822,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2826 63),Z6555,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4046,(R (R Z7220 u82 82) u104 104),(R u15 Z302 15)⟩,⟨(R u90 Z1262 90),(R Z5061 u20 20),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2150 44),(R Z6027 u122 122),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3087 44),(R Z6695 u118 118),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z485 u26 26),Z4454,(R (R Z7404 u88 88) u104 104),(R Z485 u26 26)⟩,⟨Z1455,(R Z5245 u20 20),Z1455,Z1455⟩,⟨Z2355,(R Z6172 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3260 127),(R Z6822 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z720,(R Z4772 u20 20),(R (R Z7565 u88 88) u122 122),Z720⟩,⟨(R Z1656 u88 88),Z5497,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2535 113),(R Z6363 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3521,(R Z6964 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R Z7121 u104 104),(R u65 Z118 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4959 u76 76),(R Z7766 u118 118),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2024 u104 104),Z5846,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u56 Z2882 56),Z6586,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z356,(R Z4104 u76 76),(R (R Z7255 u82 82) u118 118),Z356⟩,⟨(R (R u90 Z1337 90) u122 122),Z5100,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2189,Z6069,Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z6719,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4546,(R Z7493 u88 88),(R u79 Z550 79)⟩,⟨Z1500,(R Z5288 u20 20),Z1500,Z1500⟩,⟨Z2378,(R (R Z6206 u82 82) u104 104),Z2378,Z2378⟩,⟨(R u127 Z3296 127),(R Z6846 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4809,(R (R Z7617 u104 104) u122 122),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),Z5607,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2551 49),(R (R Z6398 u88 88) u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3579,(R Z6999 u118 118),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R Z7035 u122 122),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z4877,(R Z7665 u118 118),(R u15 Z767 15)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5694,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z2682,Z6462,Z2682,Z2682⟩⟩,⟨⟨(R u100 Z183 100),Z3868,(R (R Z7157 u104 104) u122 122),(R u100 Z183 100)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5005 u76 76),(R (R Z7821 u104 104) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2107,Z5960,Z2107,Z2107⟩,⟨(R Z2987 u26 26),(R Z6626 u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4211 u20 20),(R Z7310 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨Z1376,Z5170,Z1376,Z1376⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6118,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3203,(R Z6753 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z656 79),Z4696,(R Z7523 u88 88),(R u79 Z656 79)⟩,⟨(R u86 Z1540 86),Z5436,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6254,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3395,(R Z6884 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R Z7068 u88 88),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4900,(R Z7696 u122 122),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1927 38),Z5739,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2750 u118 118),Z6534,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z247,(R Z3982 u20 20),(R (R Z7203 u82 82) u88 88),Z247⟩,⟨(R Z1179 u88 88),(R Z5042 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,(R Z6002 u104 104),Z2136,Z2136⟩,⟨(R u127 Z3057 127),Z6658,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4342,(R Z7363 u104 104),(R u65 Z450 65)⟩,⟨(R u90 Z1421 90),(R Z5210 u20 20),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2342,Z6147,Z2342,Z2342⟩,⟨(R u127 Z3248 127),(R Z6800 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z706,(R Z4750 u76 76),(R (R Z7544 u88 88) u118 118),Z706⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨(R u49 Z2522 49),(R Z6292 u122 122),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3467,Z6943,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,Z7108,(R u65 Z65 65)⟩,⟨Z960,(R (R Z4926 u20 20) u76 76),Z7745,Z960⟩,⟨(R u38 Z1943 38),Z5827,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2850 127),(R Z6563 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4062 u76 76),(R (R Z7231 u82 82) u104 104),(R u15 Z320 15)⟩,⟨(R u90 Z1268 90),(R Z5067 u20 20),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2155,(R Z6034 u82 82),Z2155,Z2155⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6702 u118 118),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z502 90),Z4482,Z7444,(R u90 Z502 90)⟩,⟨Z1469,(R Z5254 u20 20),Z1469,Z1469⟩,⟨(R u38 Z2359 38),(R Z6182 u82 82),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3265 63),(R Z6828 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4778 u20 20),Z7588,(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5502,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2539 113),(R Z6368 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3536,Z6974,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,(R Z7127 u122 122),(R u65 Z129 65)⟩,⟨Z1023,(R Z4964 u76 76),(R Z7778 u104 104),Z1023⟩,⟨Z2029,Z5853,Z2029,Z2029⟩,⟨Z2912,(R Z6594 u118 118),Z2912,Z2912⟩⟩,⟨⟨Z366,(R Z4115 u76 76),(R (R Z7265 u82 82) u104 104),Z366⟩,⟨Z1341,Z5126,Z1341,Z1341⟩,⟨(R Z2236 u108 108),(R Z6075 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),(R Z6724 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4628,(R (R Z7499 u88 88) u118 118),(R u79 Z557 79)⟩,⟨Z1516,(R Z5293 u20 20),Z1516,Z1516⟩,⟨Z2386,(R Z6211 u82 82),Z2386,Z2386⟩,⟨Z3317,Z6860,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z749 79),Z4831,(R (R Z7632 u118 118) u122 122),(R u79 Z749 79)⟩,⟨(R u100 Z1796 100),Z5634,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2597 49),Z6412,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3586,(R Z7007 u118 118),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R Z7042 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z788 79),Z4882,(R (R Z7671 u104 104) u118 118),(R u79 Z788 79)⟩,⟨(R u38 Z1875 38),Z5707,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u100 Z2689 100),Z6470,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3877,(R Z7169 u122 122),(R u1 Z200 1)⟩,⟨Z1130,(R Z5010 u76 76),(R (R Z7829 u104 104) u122 122),Z1130⟩,⟨Z2113,Z5968,Z2113,Z2113⟩,⟨(R Z2991 u26 26),(R Z6631 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4238 u20 20),(R (R Z7318 u88 88) u118 118),(R u1 Z414 1)⟩,⟨Z1389,Z5174,Z1389,Z1389⟩,⟨Z2295,Z6130,Z2295,Z2295⟩,⟨(R Z3227 u118 118),(R (R Z6762 u82 82) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4733 u76 76),(R Z7528 u88 88),(R u79 Z660 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5446,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u44 Z2465 44),Z6264,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3413,Z6891,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3703,(R Z7083 u88 88),(R u1 Z36 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4908 u76 76),Z7708,(R (R Z888 u20 20) u26 26)⟩,⟨(R u38 Z1931 38),Z5746,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u56 (R u38 Z2765 38) 56),Z6540,(R u56 (R u38 Z2765 38) 56),(R u56 (R u38 Z2765 38) 56)⟩⟩,⟨⟨Z275,Z4002,(R (R Z7207 u82 82) u88 88),Z275⟩,⟨(R u56 Z1191 56),(R Z5047 u76 76),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u44 Z2140 44),Z6008,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3068,(R Z6667 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z460,Z4354,(R Z7380 u104 104),Z460⟩,⟨Z1429,(R Z5218 u20 20),Z1429,Z1429⟩,⟨Z2347,Z6158,Z2347,Z2347⟩,⟨(R u127 Z3252 127),(R (R Z6805 u88 88) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z712,Z4756,(R (R Z7549 u88 88) u104 104),Z712⟩,⟨Z1629,Z5486,Z1629,Z1629⟩,⟨(R u113 Z2527 113),Z6314,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3495,(R Z6951 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3762,Z7112,(R Z87 u82 82)⟩,⟨Z966,(R (R Z4932 u20 20) u76 76),(R Z7751 u104 104),Z966⟩,⟨(R u38 Z1950 38),Z5833,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u56 Z2870 56),(R Z6568 u122 122),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4078 u76 76),(R Z7240 u82 82),(R u79 Z335 79)⟩,⟨Z1280,(R Z5072 u20 20),Z1280,Z1280⟩,⟨Z2171,(R Z6046 u88 88),Z2171,Z2171⟩,⟨(R Z3122 u108 108),(R Z6707 u122 122),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z507 u76 76),Z4522,(R Z7467 u122 122),(R Z507 u76 76)⟩,⟨Z1478,(R Z5261 u20 20),Z1478,Z1478⟩,⟨(R u38 Z2363 38),(R Z6190 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 (R u56 Z3269 56) 63),Z6833,(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4783 u20 20),(R Z7598 u104 104),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5587,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),(R (R Z6376 u88 88) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3553,(R Z6980 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z152,Z3829,Z7133,Z152⟩,⟨(R u86 Z1051 86),(R Z4984 u76 76),(R Z7792 u118 118),(R u86 Z1051 86)⟩,⟨(R u56 Z2038 56),Z5859,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u49 Z2932 49),(R Z6602 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z375,Z4130,(R (R Z7272 u82 82) u104 104),Z375⟩,⟨Z1349,Z5132,Z1349,Z1349⟩,⟨Z2241,Z6088,Z2241,Z2241⟩,⟨Z3177,(R Z6731 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u44 Z580 44),Z4644,(R Z7504 u88 88),(R u44 Z580 44)⟩,⟨(R u86 Z1528 86),(R Z5298 u20 20),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2395 u102 102),(R (R Z6226 u82 82) u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3324,(R Z6866 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),Z4841,(R Z7641 u118 118),(R u79 Z754 79)⟩,⟨(R u100 Z1800 100),Z5655,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2622 113),(R Z6422 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3595,(R Z7014 u118 118),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R (R Z7051 u82 82) u118 118),(R u65 Z23 65)⟩,⟨(R Z810 u76 76),Z4888,(R Z7677 u122 122),(R Z810 u76 76)⟩,⟨Z1917,Z5728,Z1917,Z1917⟩,⟨(R u49 Z2706 49),Z6483,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3881,(R (R Z7174 u82 82) u88 88),(R u65 Z225 65)⟩,⟨Z1141,(R Z5031 u76 76),(R Z7839 u122 122),Z1141⟩,⟨Z2121,Z5980,Z2121,Z2121⟩,⟨(R u63 Z3031 63),(R Z6640 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4318,(R Z7341 u118 118),(R u1 Z426 1)⟩,⟨Z1394,Z5179,Z1394,Z1394⟩,⟨Z2319,Z6136,Z2319,Z2319⟩,⟨(R u63 Z3234 63),(R Z6791 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z688,(R Z4739 u76 76),(R (R Z7532 u88 88) u104 104),Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5452,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6272,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3451,(R Z6899 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,(R (R Z7088 u88 88) u104 104),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R Z4914 u76 76),(R (R Z7717 u104 104) u122 122),(R Z938 u20 20)⟩,⟨(R u38 Z1935 38),Z5817,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 (R u56 Z2811 56) 63),Z6546,(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩⟩,⟨⟨(R u86 Z287 86),Z4022,(R (R Z7212 u82 82) u88 88),(R u86 Z287 86)⟩,⟨Z1247,(R Z5053 u76 76),Z1247,Z1247⟩,⟨Z2146,(R Z6022 u118 118),Z2146,Z2146⟩,⟨(R u44 Z3083 44),(R Z6672 u122 122),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z481,Z4426,(R Z7393 u118 118),Z481⟩,⟨Z1438,(R Z5236 u20 20),Z1438,Z1438⟩,⟨Z2351,(R Z6166 u122 122),Z2351,Z2351⟩,⟨(R u127 Z3256 127),(R Z6816 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z716,Z4764,(R (R Z7556 u88 88) u122 122),Z716⟩,⟨Z1645,Z5490,Z1645,Z1645⟩,⟨(R u113 Z2531 113),(R Z6350 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3501,(R Z6956 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R Z7117 u122 122),(R u1 Z104 1)⟩,⟨Z1005,(R Z4953 u76 76),(R Z7757 u118 118),Z1005⟩,⟨Z2001,Z5839,Z2001,Z2001⟩,⟨(R u56 Z2878 56),(R Z6575 u104 104),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4095 u76 76),(R Z7248 u82 82),(R u79 Z344 79)⟩,⟨(R u90 Z1320 90),Z5095,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6063,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u63 Z3128 63),Z6713,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4534,(R Z7486 u118 118),(R u15 Z518 15)⟩,⟨Z1495,(R Z5266 u20 20),Z1495,Z1495⟩,⟨Z2367,(R Z6198 u82 82),Z2367,Z2367⟩,⟨(R u63 Z3274 63),Z6840,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4805,(R Z7611 u122 122),(R u15 Z741 15)⟩,⟨(R u100 Z1752 100),Z5600,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2547 49),(R Z6390 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3572,(R Z6994 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3842,(R Z7138 u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 Z1058 86),(R Z4990 u76 76),(R Z7799 u104 104),(R u86 Z1058 86)⟩,⟨(R u38 Z2045 38),Z5868,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2956 113),Z6608,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z379,Z4158,(R (R (R Z7277 u82 82) u104 104) u122 122),Z379⟩,⟨Z1356,Z5141,Z1356,Z1356⟩,⟨(R u44 Z2248 44),(R Z6095 u118 118),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3194,Z6738,Z3194,Z3194⟩⟩,⟨⟨Z618,Z4660,(R Z7509 u88 88),Z618⟩,⟨(R u90 Z1532 90),(R Z5303 u20 20),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2399 u102 102),(R (R Z6232 u82 82) u122 122),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3341,(R Z6872 u118 118),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z759 15),Z4851,Z7646,(R u15 Z759 15)⟩,⟨(R u100 Z1848 100),Z5661,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2633 113),Z6438,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,(R Z7019 u104 104),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,Z7031,(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z4857,(R Z7653 u104 104),(R u15 Z764 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5686,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2647,Z6456,Z2647,Z2647⟩⟩,⟨⟨(R u100 Z177 100),Z3854,(R Z7154 u104 104),(R u100 Z177 100)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5000 u76 76),(R (R Z7817 u118 118) u122 122),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2086,Z5954,Z2086,Z2086⟩,⟨Z2971,(R Z6622 u118 118),Z2971,Z2971⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4204 u20 20),(R (R (R Z7292 u82 82) u118 118) u122 122),(R (R Z402 u88 88) u104 104)⟩,⟨Z1369,Z5166,Z1369,Z1369⟩,⟨(R u44 Z2258 44),Z6106,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3200,(R Z6747 u122 122),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),Z4686,(R Z7519 u88 88),(R u79 Z646 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5312 u20 20),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6246,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,(R Z6881 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3680,(R Z7061 u104 104),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4894,(R Z7690 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,Z5736,Z1923,Z1923⟩,⟨(R u113 Z2743 113),(R Z6492 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3886,(R (R Z7195 u82 82) u104 104),(R u65 Z238 65)⟩,⟨Z1168,(R Z5038 u76 76),(R (R Z7852 u118 118) u122 122),Z1168⟩,⟨Z2133,Z5994,Z2133,Z2133⟩,⟨(R u127 Z3050 127),(R (R Z6648 u104 104) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4326,Z7356,(R u65 Z446 65)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5188,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2329,(R Z6143 u104 104),Z2329,Z2329⟩,⟨(R u63 Z3241 63),(R Z6797 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z696,(R Z4746 u76 76),(R (R Z7539 u88 88) u104 104),Z696⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5459,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6286 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3462,(R (R Z6910 u82 82) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,Z7095,(R u1 Z45 1)⟩,⟨Z950,(R (R Z4922 u20 20) u76 76),(R Z7741 u104 104),Z950⟩,⟨(R u38 Z1940 38),Z5823,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2846 127),Z6558,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4052 u76 76),(R Z7223 u82 82),(R u15 Z305 15)⟩,⟨(R u90 Z1264 90),(R Z5062 u20 20),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2151 44),(R Z6028 u122 122),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u44 Z3091 44),(R Z6696 u118 118),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u90 Z491 90),Z4464,(R Z7407 u88 88),(R u90 Z491 90)⟩,⟨Z1456,(R Z5246 u20 20),Z1456,Z1456⟩,⟨(R u38 Z2356 38),(R Z6174 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3261 127),Z6823,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z721,(R Z4773 u20 20),(R (R (R Z7566 u88 88) u118 118) u122 122),Z721⟩,⟨(R Z1657 u88 88),Z5498,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2536 113),(R Z6364 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3522,Z6968,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,Z7124,(R u65 Z126 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4960 u76 76),(R (R Z7768 u118 118) u122 122),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2025 u104 104),Z5848,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u56 Z2883 56),Z6588,(R u56 Z2883 56),(R u56 Z2883 56)⟩⟩,⟨⟨Z359,(R Z4106 u76 76),(R (R Z7256 u82 82) u122 122),Z359⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),Z5101,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R u44 Z2191 44),Z6070,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3154 127),Z6721,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4548,(R (R Z7494 u88 88) u104 104),(R u79 Z551 79)⟩,⟨Z1503,(R Z5290 u20 20),Z1503,Z1503⟩,⟨Z2380,(R (R Z6207 u82 82) u104 104),Z2380,Z2380⟩,⟨(R u127 Z3297 127),(R Z6847 u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4811,(R Z7629 u122 122),(R u79 Z746 79)⟩,⟨(R Z1787 u36 36),Z5627,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2570 113),(R (R Z6399 u88 88) u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3581,(R Z7000 u122 122),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R (R Z7036 u118 118) u122 122),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z4878,(R Z7667 u104 104),(R u15 Z768 15)⟩,⟨Z1871,Z5696,Z1871,Z1871⟩,⟨(R u100 Z2683 100),Z6464,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u100 Z186 100),Z3873,Z7159,(R u100 Z186 100)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5006 u76 76),(R (R Z7822 u104 104) u122 122),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2108,(R Z5962 u82 82),Z2108,Z2108⟩,⟨(R Z2988 u26 26),(R Z6627 u122 122),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z406,(R Z4226 u20 20),(R Z7311 u88 88),Z406⟩,⟨Z1381,Z5171,Z1381,Z1381⟩,⟨(R u44 Z2265 44),Z6120,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z6754 u82 82),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4714,(R (R Z7524 u88 88) u104 104),(R u79 Z657 79)⟩,⟨(R u86 Z1541 86),Z5439,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6256,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3397,(R Z6887 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,Z7074,(R u65 Z32 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4903,Z7697,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1928 38),Z5741,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u56 Z2755 56),Z6536,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z249,Z3990,(R (R Z7204 u82 82) u88 88),Z249⟩,⟨(R Z1180 u88 88),(R Z5043 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2137 44),(R Z6003 u104 104),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3061 127),Z6662,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4346,(R Z7370 u104 104),(R u65 Z452 65)⟩,⟨(R u90 Z1422 90),(R Z5211 u20 20),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2343,Z6148,Z2343,Z2343⟩,⟨(R u127 Z3249 127),(R Z6802 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z707,(R Z4751 u20 20),(R (R Z7545 u88 88) u122 122),Z707⟩,⟨Z1617,Z5481,Z1617,Z1617⟩,⟨(R u49 Z2524 49),(R Z6294 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,(R Z6947 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,Z7109,(R u65 Z66 65)⟩,⟨Z961,(R (R Z4929 u20 20) u76 76),(R Z7746 u118 118),Z961⟩,⟨(R u38 Z1944 38),Z5828,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2852 127),(R Z6564 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4064 u76 76),(R Z7235 u82 82),(R u79 Z328 79)⟩,⟨(R u90 Z1271 90),(R Z5068 u20 20),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2156,Z6038,Z2156,Z2156⟩,⟨(R Z3119 u122 122),(R Z6703 u118 118),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z503,Z4492,(R Z7446 u104 104),Z503⟩,⟨Z1470,(R Z5256 u20 20),Z1470,Z1470⟩,⟨Z2360,(R Z6184 u82 82),Z2360,Z2360⟩,⟨(R u63 (R u56 Z3266 56) 63),Z6829,(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4779 u20 20),(R Z7590 u104 104),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5504,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6370 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3540,(R Z6975 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,Z7129,(R u65 Z130 65)⟩,⟨(R Z1046 u22 22),(R Z4965 u76 76),(R Z7779 u104 104),(R Z1046 u22 22)⟩,⟨(R u38 Z2032 38),Z5855,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2914 49),(R Z6598 u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z369,(R Z4116 u76 76),(R Z7266 u82 82),Z369⟩,⟨Z1343,Z5127,Z1343,Z1343⟩,⟨(R Z2237 u108 108),(R Z6076 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),Z6728,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4630,(R (R Z7500 u88 88) u122 122),(R Z562 u76 76)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5294 u20 20),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2387,(R Z6212 u82 82),Z2387,Z2387⟩,⟨Z3318,(R Z6861 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z750 79),Z4836,Z7633,(R u79 Z750 79)⟩,⟨(R u100 Z1797 100),Z5636,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2598 49),Z6414,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3589,(R Z7009 u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R Z7043 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z792 79),Z4883,(R (R Z7672 u104 104) u122 122),(R u79 Z792 79)⟩,⟨Z1897,Z5725,Z1897,Z1897⟩,⟨(R u100 Z2693 100),Z6472,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3878,(R Z7170 u118 118),(R u1 Z201 1)⟩,⟨Z1132,(R Z5011 u76 76),(R (R Z7830 u104 104) u118 118),Z1132⟩,⟨Z2115,Z5970,Z2115,Z2115⟩,⟨Z3018,(R Z6632 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),(R Z4246 u20 20),(R Z7325 u104 104),(R u1 Z415 1)⟩,⟨Z1390,Z5176,Z1390,Z1390⟩,⟨Z2300,Z6131,Z2300,Z2300⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z6765 u88 88),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z669,(R (R Z4734 u20 20) u76 76),(R (R Z7529 u88 88) u118 118),Z669⟩,⟨(R u90 Z1545 90),Z5447,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2478,(R Z6266 u104 104),Z2478,Z2478⟩,⟨Z3417,Z6893,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3704,(R Z7084 u88 88),(R u1 Z37 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4909 u76 76),(R Z7714 u104 104),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z1932 38),Z5748,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u56 (R u38 Z2767 38) 56),(R Z6542 u104 104),(R u56 (R u38 Z2767 38) 56),(R u56 (R u38 Z2767 38) 56)⟩⟩,⟨⟨(R u86 Z276 86),Z4006,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u86 Z276 86)⟩,⟨(R u56 Z1192 56),(R Z5049 u76 76),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2141,Z6014,Z2141,Z2141⟩,⟨Z3071,(R Z6668 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z470,Z4356,(R (R Z7381 u104 104) u118 118),Z470⟩,⟨(R u90 Z1431 90),(R Z5220 u20 20),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2348,Z6159,Z2348,Z2348⟩,⟨(R u127 Z3253 127),Z6808,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z713,Z4757,(R (R (R Z7550 u88 88) u104 104) u118 118),Z713⟩,⟨Z1630,Z5487,Z1630,Z1630⟩,⟨(R u113 Z2528 113),Z6318,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3496,(R (R Z6952 u88 88) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z7114,Z88⟩,⟨Z967,(R (R Z4933 u20 20) u76 76),(R (R Z7752 u104 104) u118 118),Z967⟩,⟨Z1977,Z5834,Z1977,Z1977⟩,⟨(R u56 Z2871 56),Z6570,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4080 u76 76),(R (R Z7241 u82 82) u104 104),(R u79 Z340 79)⟩,⟨Z1287,Z5090,Z1287,Z1287⟩,⟨Z2180,Z6050,Z2180,Z2180⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z6710 u118 118) u122 122),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z512,Z4524,(R Z7470 u104 104),Z512⟩,⟨Z1490,(R Z5262 u20 20),Z1490,Z1490⟩,⟨Z2364,(R Z6192 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3271 63),Z6835,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4800,Z7599,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5591,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6378 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3557,(R Z6981 u122 122),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3830,Z7134,(R Z162 u20 20)⟩,⟨(R u86 Z1052 86),(R Z4986 u76 76),(R Z7794 u118 118),(R u86 Z1052 86)⟩,⟨Z2039,Z5862,Z2039,Z2039⟩,⟨(R u113 Z2952 113),(R Z6603 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z376,Z4140,(R (R Z7274 u82 82) u104 104),Z376⟩,⟨Z1350,Z5134,Z1350,Z1350⟩,⟨(R u44 Z2243 44),Z6090,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3182,(R Z6734 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u44 Z581 44),Z4646,(R (R Z7505 u88 88) u104 104),(R u44 Z581 44)⟩,⟨Z1529,(R Z5299 u20 20),Z1529,Z1529⟩,⟨(R Z2396 u102 102),(R (R Z6227 u82 82) u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3325,(R (R Z6867 u104 104) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z755 79),Z4842,(R Z7642 u122 122),(R u79 Z755 79)⟩,⟨Z1808,Z5656,Z1808,Z1808⟩,⟨(R u113 Z2623 113),Z6426,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3596,(R Z7015 u122 122),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R (R Z7052 u82 82) u122 122),(R u65 Z24 65)⟩,⟨Z811,Z4889,(R Z7683 u118 118),Z811⟩,⟨(R Z1918 u102 102),Z5730,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2707 49),(R Z6486 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3882,(R Z7176 u82 82),(R u65 Z226 65)⟩,⟨Z1153,(R Z5032 u76 76),(R Z7840 u118 118),Z1153⟩,⟨Z2122,Z5982,Z2122,Z2122⟩,⟨(R u63 Z3036 63),(R Z6642 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4321,(R Z7346 u104 104),(R u65 Z434 65)⟩,⟨Z1400,Z5181,Z1400,Z1400⟩,⟨Z2321,Z6138,Z2321,Z2321⟩,⟨(R u63 Z3235 63),(R Z6793 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z692,(R Z4740 u76 76),(R Z7535 u88 88),Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5453,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2503 u108 108),Z6278,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3452,(R (R Z6903 u82 82) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R Z7091 u88 88),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R Z4916 u76 76),(R Z7728 u118 118),(R Z940 u20 20)⟩,⟨(R u38 Z1936 38),Z5818,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 (R u56 Z2814 56) 63),Z6547,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨(R u86 Z290 86),Z4024,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u86 Z290 86)⟩,⟨Z1248,(R Z5056 u76 76),Z1248,Z1248⟩,⟨(R u44 Z2147 44),(R Z6023 u118 118),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3084,Z6690,Z3084,Z3084⟩⟩,⟨⟨(R Z482 u26 26),Z4428,(R Z7395 u118 118),(R Z482 u26 26)⟩,⟨(R Z1445 u76 76),(R Z5239 u20 20),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2352,(R Z6167 u122 122),Z2352,Z2352⟩,⟨(R u127 Z3257 127),(R Z6817 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z717,Z4766,(R (R Z7562 u88 88) u118 118),Z717⟩,⟨(R Z1653 u88 88),Z5492,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2532 113),(R Z6354 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3505,(R (R Z6957 u88 88) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,Z7118,(R u65 Z115 65)⟩,⟨Z1006,(R Z4954 u76 76),(R Z7758 u122 122),Z1006⟩,⟨Z2002,Z5841,Z2002,Z2002⟩,⟨(R u56 Z2879 56),(R Z6576 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4096 u76 76),(R Z7249 u82 82),(R u79 Z346 79)⟩,⟨(R u90 Z1326 90),Z5096,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6064,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u63 Z3140 63),(R Z6714 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4536,(R (R Z7488 u118 118) u122 122),(R u15 Z519 15)⟩,⟨Z1496,(R Z5267 u20 20),Z1496,Z1496⟩,⟨(R u38 Z2368 38),(R Z6200 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3291 127),(R Z6841 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4806,(R Z7612 u104 104),(R u79 Z742 79)⟩,⟨(R u100 Z1753 100),Z5601,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2548 49),(R Z6391 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3575,Z6995,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3843,(R Z7144 u122 122),(R (R Z166 u20 20) u36 36)⟩,⟨(R u86 Z1059 86),(R Z4991 u76 76),(R Z7800 u104 104),(R u86 Z1059 86)⟩,⟨(R u56 (R u38 Z2046 38) 56),Z5871,(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,⟨(R u113 Z2958 113),Z6614,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z380,Z4168,(R (R Z7281 u82 82) u118 118),Z380⟩,⟨Z1362,Z5144,Z1362,Z1362⟩,⟨(R u44 Z2249 44),(R Z6096 u118 118),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3195,(R Z6741 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),Z4668,(R (R Z7510 u88 88) u118 118),(R u15 Z621 15)⟩,⟨(R u90 Z1533 90),(R Z5305 u20 20),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2400 u102 102),Z6234,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3351,(R Z6873 u122 122),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z760 15),Z4852,Z7648,(R u15 Z760 15)⟩,⟨(R u100 Z1854 100),Z5662,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2634 113),(R Z6442 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,(R (R Z7020 u104 104) u118 118),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R Z7032 u118 118),(R u1 Z6 1)⟩,⟨(R u15 Z765 15),Z4858,(R Z7658 u118 118),(R u15 Z765 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5689,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6458,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨Z179,Z3861,(R Z7155 u104 104),Z179⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5001 u76 76),(R Z7819 u104 104),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2104,Z5956,Z2104,Z2104⟩,⟨Z2977,(R Z6623 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4209 u20 20),Z7297,(R (R Z403 u88 88) u104 104)⟩,⟨Z1371,Z5167,Z1371,Z1371⟩,⟨(R u44 Z2261 44),Z6110,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3201,(R (R Z6750 u82 82) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),Z4688,(R (R Z7520 u88 88) u118 118),(R u79 Z647 79)⟩,⟨(R u90 Z1538 90),Z5431,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6248,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3392,(R Z6882 u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3682,Z7062,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4897,Z7693,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1925 38),Z5737,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2744 113),Z6494,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3915,(R (R Z7200 u82 82) u118 118),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),(R Z5040 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2134,Z5996,Z2134,Z2134⟩,⟨(R u127 Z3051 127),(R (R Z6651 u104 104) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4327,(R Z7360 u118 118),(R u65 Z447 65)⟩,⟨(R Z1419 u20 20),Z5189,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2330,(R Z6144 u104 104),Z2330,Z2330⟩,⟨(R u63 Z3244 63),(R Z6798 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z697,(R Z4747 u76 76),(R Z7542 u88 88),Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5460,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),(R Z6288 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3464,(R Z6914 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R Z7100 u104 104),(R u65 Z62 65)⟩,⟨Z951,(R (R Z4924 u20 20) u76 76),Z7742,Z951⟩,⟨(R u38 Z1941 38),Z5824,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2847 127),Z6559,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4054 u20 20) u76 76),(R (R Z7226 u82 82) u122 122),(R u15 Z308 15)⟩,⟨(R u90 Z1265 90),(R Z5065 u20 20),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2152 44),Z6030,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3106,(R Z6698 u122 122),Z3106,Z3106⟩⟩,⟨⟨Z492,Z4470,(R (R Z7409 u88 88) u118 118),Z492⟩,⟨Z1464,(R Z5247 u20 20),Z1464,Z1464⟩,⟨(R u38 Z2357 38),(R (R Z6177 u82 82) u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3263 127),Z6825,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z722,(R Z4776 u20 20),(R Z7571 u104 104),Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5499,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6366 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3524,Z6972,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3797,Z7125,(R u65 Z127 65)⟩,⟨(R Z1020 u82 82),(R Z4961 u76 76),(R Z7769 u104 104),(R Z1020 u82 82)⟩,⟨(R Z2027 u104 104),Z5849,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u56 Z2884 56),Z6590,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z360,(R Z4108 u76 76),(R Z7257 u82 82),Z360⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),Z5116,(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨(R u44 Z2193 44),Z6071,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3162 127),Z6722,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4551,(R Z7497 u88 88),(R u79 Z555 79)⟩,⟨Z1504,(R Z5291 u20 20),Z1504,Z1504⟩,⟨Z2381,(R (R Z6208 u82 82) u104 104),Z2381,Z2381⟩,⟨(R u127 Z3300 127),(R Z6849 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4812,(R Z7630 u118 118),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),Z5630,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2593 u82 82) u118 118) u122 122),Z6404,(R (R (R Z2593 u82 82) u118 118) u122 122),(R (R (R Z2593 u82 82) u118 118) u122 122)⟩,⟨Z3582,(R Z7002 u104 104),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R (R Z7039 u82 82) u88 88),(R u1 Z15 1)⟩,⟨(R u79 Z786 79),Z4879,(R Z7669 u104 104),(R u79 Z786 79)⟩,⟨(R u38 Z1873 38),Z5703,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u100 Z2687 100),(R Z6466 u104 104),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R Z188 u76 76),Z3874,(R Z7162 u122 122),(R Z188 u76 76)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5007 u76 76),(R Z7827 u104 104),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2110,(R Z5964 u82 82),Z2110,Z2110⟩,⟨(R Z2989 u26 26),(R Z6628 u122 122),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4230 u20 20),(R (R Z7313 u88 88) u104 104),(R u1 Z408 1)⟩,⟨Z1382,Z5172,Z1382,Z1382⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6122,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z6756 u82 82),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4716,(R Z7525 u88 88),(R u79 Z658 79)⟩,⟨Z1542,Z5441,Z1542,Z1542⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6260,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3399,Z6889,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3697,(R Z7075 u104 104),(R u65 Z34 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4904 u20 20) u76 76),(R Z7698 u104 104),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1929 38),Z5742,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u56 (R u38 Z2756 38) 56),Z6538,(R u56 (R u38 Z2756 38) 56),(R u56 (R u38 Z2756 38) 56)⟩⟩,⟨⟨(R u38 Z256 38),Z3992,(R (R Z7205 u82 82) u88 88),(R u38 Z256 38)⟩,⟨Z1181,(R Z5045 u76 76),Z1181,Z1181⟩,⟨(R u44 Z2138 44),Z6006,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3062 127),Z6663,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,Z4348,(R Z7375 u118 118),Z455⟩,⟨(R u90 Z1424 90),(R Z5215 u20 20),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2344,Z6154,Z2344,Z2344⟩,⟨(R u127 Z3250 127),(R Z6803 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z708,Z4753,(R (R Z7546 u88 88) u104 104),Z708⟩,⟨Z1627,Z5483,Z1627,Z1627⟩,⟨(R u113 Z2525 113),Z6298,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3489,(R Z6949 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,Z7110,(R u65 Z68 65)⟩,⟨Z964,(R (R Z4930 u20 20) u76 76),(R Z7747 u122 122),Z964⟩,⟨(R u38 Z1946 38),Z5830,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R Z2855 u120 120),(R Z6566 u122 122),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4072 u76 76),(R (R Z7236 u82 82) u118 118),(R u79 Z331 79)⟩,⟨Z1273,(R Z5069 u20 20),Z1273,Z1273⟩,⟨Z2167,Z6040,Z2167,Z2167⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6704 u118 118),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z504 90),Z4498,(R Z7461 u104 104),(R u90 Z504 90)⟩,⟨Z1471,(R Z5257 u20 20),Z1471,Z1471⟩,⟨Z2361,(R Z6186 u82 82),Z2361,Z2361⟩,⟨(R u63 Z3267 63),Z6831,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4780 u20 20),(R Z7595 u118 118),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5505,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,(R (R Z6373 u88 88) u104 104),Z2541,Z2541⟩,⟨Z3542,Z6976,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,Z3826,(R Z7130 u104 104),Z139⟩,⟨(R Z1048 u22 22),(R Z4979 u76 76),(R (R Z7780 u104 104) u118 118),(R Z1048 u22 22)⟩,⟨(R u56 (R u38 Z2033 38) 56),Z5856,(R u56 (R u38 Z2033 38) 56),(R u56 (R u38 Z2033 38) 56)⟩,⟨(R u49 Z2920 49),(R Z6599 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z370,(R Z4122 u20 20),(R (R Z7270 u82 82) u118 118),Z370⟩,⟨Z1344,Z5130,Z1344,Z1344⟩,⟨(R Z2238 u108 108),Z6078,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),(R Z6729 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z573,Z4634,(R Z7502 u88 88),Z573⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5296 u20 20),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2390,(R Z6218 u82 82),Z2390,Z2390⟩,⟨Z3320,(R Z6863 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z751 79),Z4837,(R Z7636 u104 104),(R u79 Z751 79)⟩,⟨(R u100 Z1798 100),Z5648,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2610 49),Z6416,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3591,Z7012,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R Z7045 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z793 79),Z4885,Z7674,(R u79 Z793 79)⟩,⟨Z1911,Z5726,Z1911,Z1911⟩,⟨(R Z2695 u120 120),Z6478,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u1 Z213 1),Z3879,(R Z7171 u122 122),(R u1 Z213 1)⟩,⟨Z1135,(R Z5029 u76 76),(R (R Z7831 u104 104) u122 122),Z1135⟩,⟨Z2116,(R Z5974 u88 88),Z2116,Z2116⟩,⟨(R u63 Z3024 63),(R Z6638 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4248 u20 20),Z7333,(R u1 Z421 1)⟩,⟨Z1392,Z5177,Z1392,Z1392⟩,⟨Z2317,Z6132,Z2317,Z2317⟩,⟨(R (R Z3229 u118 118) u122 122),Z6768,(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨Z671,(R Z4736 u76 76),(R (R Z7530 u88 88) u122 122),Z671⟩,⟨(R u86 Z1546 86),Z5448,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2496,(R Z6268 u104 104),Z2496,Z2496⟩,⟨Z3418,(R Z6894 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3706,(R Z7085 u88 88),(R u1 Z38 1)⟩,⟨Z917,(R Z4910 u76 76),(R Z7715 u104 104),Z917⟩,⟨(R u38 Z1933 38),Z5749,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2806,(R Z6543 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u86 Z281 86),Z4008,(R (R Z7209 u82 82) u88 88),(R u86 Z281 86)⟩,⟨(R u56 Z1202 56),(R Z5050 u76 76),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2144,Z6018,Z2144,Z2144⟩,⟨(R u44 Z3079 44),(R Z6670 u122 122),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z472,Z4362,(R (R Z7382 u104 104) u122 122),Z472⟩,⟨(R u90 Z1433 90),(R Z5221 u20 20),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2349,(R Z6162 u118 118),Z2349,Z2349⟩,⟨(R u127 Z3254 127),(R Z6811 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z714,Z4761,(R (R (R Z7551 u88 88) u104 104) u122 122),Z714⟩,⟨Z1631,Z5488,Z1631,Z1631⟩,⟨(R u113 Z2529 113),Z6334,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3498,(R Z6953 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,Z7115,(R u1 Z91 1)⟩,⟨Z969,(R (R Z4935 u20 20) u76 76),(R (R Z7753 u104 104) u122 122),Z969⟩,⟨Z1978,Z5837,Z1978,Z1978⟩,⟨(R u56 Z2872 56),Z6572,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4092 u76 76),(R Z7244 u82 82),(R u79 Z341 79)⟩,⟨(R u90 Z1315 90),Z5091,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6054,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3124,(R (R Z6711 u118 118) u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z513 15),Z4528,(R Z7471 u104 104),(R u15 Z513 15)⟩,⟨Z1491,(R Z5263 u20 20),Z1491,Z1491⟩,⟨(R u38 Z2365 38),(R Z6194 u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 (R u56 Z3272 56) 63),(R Z6837 u118 118),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4801,(R Z7604 u122 122),(R u15 Z737 15)⟩,⟨Z1712,Z5593,Z1712,Z1712⟩,⟨(R u49 Z2545 49),(R Z6386 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3559,Z6989,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3831,(R Z7135 u118 118),(R Z163 u36 36)⟩,⟨(R u86 Z1053 86),(R Z4987 u76 76),(R (R Z7796 u118 118) u122 122),(R u86 Z1053 86)⟩,⟨(R u56 Z2040 56),Z5864,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u113 Z2953 113),(R Z6604 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z377,Z4146,(R (R Z7275 u82 82) u104 104),Z377⟩,⟨Z1351,Z5136,Z1351,Z1351⟩,⟨(R u44 Z2245 44),Z6092,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3186,Z6736,Z3186,Z3186⟩⟩,⟨⟨(R u44 Z583 44),Z4652,(R Z7506 u88 88),(R u44 Z583 44)⟩,⟨Z1530,(R Z5301 u20 20),Z1530,Z1530⟩,⟨Z2397,(R (R Z6228 u82 82) u118 118),Z2397,Z2397⟩,⟨Z3327,(R (R Z6868 u104 104) u122 122),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z757 79),Z4847,Z7644,(R u79 Z757 79)⟩,⟨Z1817,Z5657,Z1817,Z1817⟩,⟨(R u113 Z2624 113),Z6428,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3602,(R Z7016 u104 104),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R Z7054 u88 88),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4890,(R Z7684 u122 122),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),Z5731,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2719 49),(R Z6487 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3883,(R Z7178 u82 82),(R u65 Z227 65)⟩,⟨Z1154,(R Z5034 u76 76),(R (R Z7842 u118 118) u122 122),Z1154⟩,⟨Z2125,Z5984,Z2125,Z2125⟩,⟨(R u63 Z3037 63),(R Z6643 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4322,(R Z7351 u118 118),(R u65 Z437 65)⟩,⟨Z1401,Z5183,Z1401,Z1401⟩,⟨Z2326,Z6139,Z2326,Z2326⟩,⟨(R u63 Z3237 63),(R Z6794 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z693,(R Z4743 u76 76),(R Z7536 u88 88),Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5456,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2504 u104 104),Z6280,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3456,(R Z6905 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3730,(R Z7092 u88 88),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),(R Z4917 u76 76),(R Z7730 u118 118),(R Z941 u20 20)⟩,⟨(R u38 Z1937 38),Z5819,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 (R u56 Z2815 56) 63),Z6548,(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4028,(R (R (R Z7214 u82 82) u88 88) u122 122),(R Z295 u102 102)⟩,⟨(R Z1259 u26 26),(R Z5058 u20 20),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2148 44),(R Z6024 u118 118),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3085 44),(R Z6693 u118 118),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z483 u26 26),Z4438,(R Z7401 u88 88),(R Z483 u26 26)⟩,⟨Z1447,(R Z5240 u20 20),Z1447,Z1447⟩,⟨(R u38 Z2353 38),(R Z6168 u122 122),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3258 127),Z6819,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z718,(R Z4769 u20 20),(R (R Z7563 u88 88) u122 122),Z718⟩,⟨(R Z1654 u88 88),Z5493,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2533 113),(R Z6358 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3517,(R (R Z6958 u88 88) u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,Z7119,(R u65 Z116 65)⟩,⟨Z1016,(R Z4955 u76 76),(R Z7764 u118 118),Z1016⟩,⟨Z2015,Z5842,Z2015,Z2015⟩,⟨(R u56 Z2880 56),Z6578,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z349,(R Z4098 u76 76),(R (R Z7250 u82 82) u104 104),Z349⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5097,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R Z2187 u122 122),Z6066,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3151 127),Z6715,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4538,(R Z7489 u88 88),(R u15 Z524 15)⟩,⟨Z1497,(R Z5285 u20 20),Z1497,Z1497⟩,⟨Z2375,(R Z6202 u82 82),Z2375,Z2375⟩,⟨(R u127 Z3293 127),Z6842,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4807,(R Z7614 u104 104),(R u79 Z743 79)⟩,⟨(R Z1763 u102 102),Z5603,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2549 49),(R (R Z6394 u88 88) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3577,Z6997,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3847,(R Z7145 u104 104),(R (R Z167 u20 20) u36 36)⟩,⟨Z1064,(R Z4994 u76 76),(R (R Z7801 u104 104) u118 118),Z1064⟩,⟨(R u56 Z2050 56),(R Z5886 u82 82),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z2961 u122 122),Z6615,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z390,Z4176,(R (R Z7282 u82 82) u122 122),Z390⟩,⟨Z1364,Z5146,Z1364,Z1364⟩,⟨(R u44 Z2252 44),(R Z6099 u122 122),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3196,Z6742,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),Z4676,(R (R Z7511 u88 88) u122 122),(R u15 Z622 15)⟩,⟨(R u86 Z1534 86),(R Z5306 u20 20),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2401,(R Z6238 u88 88),Z2401,Z2401⟩,⟨Z3352,Z6878,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z761 15),Z4853,Z7649,(R u15 Z761 15)⟩,⟨(R u100 Z1860 100),Z5681,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2635 113),(R Z6446 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,(R (R Z7021 u104 104) u122 122),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34815 ok34815)
