import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s23654 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131954482479128) (lf 57349) (lf 57349)) (node (lf 100616656707719) (lf 7822257242551085383708) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929188018558074372242) (lf 12819300444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389615723) (lf 134151559610406) (lf 8389615723) (lf 8389615723))) (node (node (lf 79791760605869319544422404) (lf 136350381572148) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 95119165653132) (lf 1080958476085690412) (lf 95119165653132) (lf 95119165653132)) (node (lf 778319) (lf 666607517815701512) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 846774592655032370) (lf 3326217) (lf 3326217))) (node (node (lf 10403094675) (lf 119852807421968) (lf 10403094675) (lf 10403094675)) (node (lf 12416630952) (lf 9150666041026793046100) (lf 12416630952) (lf 12416630952)) (node (lf 136905372803301) (lf 93467883945996) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178821) (lf 945866979670638666) (lf 3178821) (lf 3178821))) (node (node (lf 51131384569877) (lf 1116978477548142616) (lf 51131384569877) (lf 51131384569877)) (node (lf 47834058006599) (lf 1098983322371915796) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577880275) (lf 81371108769812) (lf 16577880275) (lf 16577880275)) (lf 3342709))) (node (node (node (lf 1597575) (lf 774711505823563816) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 783718698971414568) (lf 128104447402149) (lf 128104447402149)) (node (lf 12544308434414017740820) (lf 12818546756) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 68727732019261) (lf 103366038880306) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 11476770955) (lf 963872585778118714) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 1135002771931070510) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1925283) (lf 127552476479496) (lf 1925283) (lf 1925283)) (node (lf 3522841) (lf 1044938479991849020) (lf 3522841) (lf 3522841))) (node (node (lf 83418980840614172431630340) (lf 954855485616750608) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010609527555859234970) (lf 105012487815176) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16846250187) (lf 76971988516876) (lf 16846250187) (lf 16846250187)) (lf 3408207)) (node (node (lf 270363) (lf 95661001654296) (lf 270363) (lf 270363)) (node (lf 1477237857281671176) (lf 105014501081126) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 112434676543674628493180980) (lf 6936723459416915230756) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3506557))) (node (node (node (lf 4630814725) (lf 927836092177694764) (lf 4630814725) (lf 4630814725)) (node (lf 32438747488267) (lf 1116985074618269736) (lf 32438747488267) (lf 32438747488267)) (node (lf 1108003719927611542) (lf 111063493083210) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980590780) (lf 108864268189756) (lf 16980590780) (lf 16980590780))) (node (node (lf 774704907278172292) (lf 138551552344136) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538661834789) (lf 1117005965339246644) (lf 33538661834789) (lf 33538661834789)) (node (lf 15638241445) (lf 846751503984590856) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 1044938474622844988) (lf 3309861) (lf 3309861))) (node (node (lf 12282159251) (lf 116553870114832) (lf 12282159251) (lf 12282159251)) (node (lf 4094009373) (lf 846753702135431180) (lf 4094009373) (lf 4094009373)) (node (lf 110620845065368920025317422) (lf 91269397528596) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3359067)) (node (node (lf 2214797329) (lf 138546787188760) (lf 2214797329) (lf 2214797329)) (node (lf 7315480589) (lf 1098983323848310826) (lf 7315480589) (lf 7315480589)) (node (lf 8121147447) (lf 801730898189238308) (lf 8121147447) (lf 8121147447)) (lf 13086654480))) (node (node (node (lf 11208351879) (lf 981880387217866798) (lf 11208351879) (lf 11208351879)) (node (lf 24741897609229) (lf 9298275998224501112872) (lf 24741897609229) (lf 24741897609229)) (node (lf 137453652033690) (lf 134153237332076) (lf 137453652033690) (lf 137453652033690)) (node (lf 8658067577) (lf 13288439878) (lf 8658067577) (lf 8658067577))) (node (node (lf 11745222791) (lf 1080983770423492698) (lf 11745222791) (lf 11745222791)) (node (lf 1396146124410372118) (lf 954876376337989704) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 16577781959) (lf 9002956938666584981512) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 127550328897604) (lf 3359031) (lf 3359031))) (node (node (lf 6107144219) (lf 1080980466318344208) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 12819005460) (lf 1564847) (lf 1564847)) (node (lf 1657395039200723052) (lf 7305712375291212873748) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3211625)) (node (node (lf 95119098552453) (lf 774704901304713244) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893165199) (lf 860290894866645042) (lf 13893165199) (lf 13893165199)) (node (lf 1693423836756623476) (lf 909817290856939556) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 136352529055760)))) (node (node (node (node (lf 548869) (lf 783715955829489692) (lf 548869) (lf 548869)) (node (lf 8486322024707362447522) (lf 1080949679992668188) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132995625029) (lf 134153237889140) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599027) (lf 12349423658) (lf 16980599027) (lf 16980599027))) (node (node (lf 92368171745412) (lf 138551552344116) (lf 92368171745412) (lf 92368171745412)) (node (lf 1433647) (lf 8855392013067104190508) (lf 1433647) (lf 1433647)) (node (lf 106994141370981130044981282) (lf 90169080578056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 97863783186482) (lf 3457297) (lf 3457297))) (node (node (lf 14161207443) (lf 756690501989793808) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1564767) (lf 1531963) (lf 1531963)) (node (lf 1117024664621465828) (lf 103363488743436) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293509) (lf 115455969427538) (lf 3293509) (lf 3293509))) (node (node (lf 85837127663781805736280076) (lf 927833887449874456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821732469624815622) (lf 105014366863396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16309182643) (lf 8560181044298291658772) (lf 16309182643) (lf 16309182643)) (lf 3424633))) (node (node (node (lf 1335443) (lf 92363808899107) (lf 1335443) (lf 1335443)) (node (lf 101716168319113) (lf 954855485616848936) (lf 101716168319113) (lf 101716168319113)) (node (lf 16443416725) (lf 12818677828) (lf 16443416725) (lf 16443416725)) (node (lf 68727329235005) (lf 127555295051826) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11476885643) (lf 1135014320964337722) (lf 11476885643) (lf 11476885643)) (node (lf 32439284441139) (lf 954863182198259764) (lf 32439284441139) (lf 32439284441139)) (node (lf 1876069) (lf 801715506637062152) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 115461069619268) (lf 3490077) (lf 3490077))) (node (node (lf 117108525670533) (lf 1116985074618007568) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227823600260169882) (lf 945860934235734024) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68727060930667) (lf 891789698207891468) (lf 68727060930667) (lf 68727060930667)) (lf 3539279)) (node (node (lf 221199) (lf 4832264216) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 1044926379995160614) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104933028069) (lf 97867541135396) (lf 139104933028069) (lf 139104933028069)) (lf 3408255))) (node (node (node (lf 10000375941) (lf 981891932693938220) (lf 10000375941) (lf 10000375941)) (node (lf 102816082665643) (lf 9298086847040151207976) (lf 102816082665643) (lf 102816082665643)) (node (lf 2040021) (lf 115461539594322) (lf 2040021) (lf 2040021)) (node (lf 1056879) (lf 12617351228) (lf 1056879) (lf 1056879))) (node (node (lf 774704907278172292) (lf 1080977173353726030) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987412517) (lf 1117012562409111604) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449944167) (lf 74774039003144) (lf 7449944167) (lf 7449944167)) (node (lf 3309863) (lf 1044938474623041596) (lf 3309863) (lf 3309863))) (node (node (lf 14429905047) (lf 1135007169977434128) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810909) (lf 909832137485139980) (lf 68723570810909) (lf 68723570810909)) (node (lf 16175194287) (lf 12349243412) (lf 16175194287) (lf 16175194287)) (lf 3490139)) (node (node (lf 319523) (lf 1117009263874179096) (lf 319523) (lf 319523)) (node (lf 7315628045) (lf 12819333180) (lf 7315628045) (lf 7315628045)) (node (lf 16712130803) (lf 101166076493860) (lf 16712130803) (lf 16712130803)) (lf 10939334672))) (node (node (node (lf 13356032135) (lf 1135002774548742190) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 9297942734051098345516) (lf 59926403964941) (lf 59926403964941)) (node (lf 68725718605909) (lf 76974940848136) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056889) (lf 134153975529546) (lf 1056889) (lf 1056889))) (node (node (lf 10035172900632860393480) (lf 1135039060579942512) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957911) (lf 981901273039798344) (lf 101717107957911) (lf 101717107957911)) (node (lf 1908841) (lf 1044909887589253128) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 1099005860212703300) (lf 3391803) (lf 3391803))) (node (node (lf 10537361555) (lf 1135039055815114768) (lf 10537361555) (lf 10537361555)) (node (lf 175930450870304) (lf 105015709696020) (lf 175930450870304) (lf 175930450870304)) (node (lf 16175186152) (lf 945857086750343188) (lf 16175186152) (lf 16175186152)) (lf 3211631)) (node (node (lf 8412490009117514285188) (lf 8855211860285916020764) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1966286) (lf 945860937054306354) (lf 1966286) (lf 1966286)) (node (lf 136905775554793) (lf 1098968476817391652) (lf 136905775554793) (lf 136905775554793)) (lf 107213658325016)))) (node (node (node (node (lf 1106053) (lf 837759151358033948) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 8855392004271011168284) (lf 1384489) (lf 1384489)) (node (lf 46734814781461) (lf 1044940129527726140) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315739) (lf 11409260586) (lf 16846315739) (lf 16846315739))) (node (node (lf 2885787659) (lf 981884785264377910) (lf 2885787659) (lf 2885787659)) (node (lf 1360112928808026126) (lf 9298276000423524368428) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1876163) (lf 828753600028393480) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 9002902918560800620594) (lf 3277077) (lf 3277077))) (node (node (lf 7748434236364146507923) (lf 85766739034128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924883483) (lf 860268901815189512) (lf 67623924883483) (lf 67623924883483)) (node (lf 1117024664621465768) (lf 9396125708) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3260743)) (node (node (lf 103914386186389) (lf 1080956277062172696) (lf 103914386186389) (lf 103914386186389)) (node (lf 1035945575865442498) (lf 945846088077295652) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528306159701) (lf 945837291782946836) (lf 66528306159701) (lf 66528306159701)) (lf 3539321))) (node (node (node (lf 872488965) (lf 963877533915988008) (lf 872488965) (lf 872488965)) (node (lf 828755251310133384) (lf 837761894499958824) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12617996332616565440534) (lf 945864786217418822) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 114852675792889672658288700) (lf 1507396) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944059559947) (lf 117660831105096) (lf 15944059559947) (lf 15944059559947)) (node (lf 92487031319405306755432466) (lf 954865381221548084) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7047258149) (lf 101164197117960) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 945864785747656774) (lf 3440927) (lf 3440927))) (node (node (lf 116558232961156) (lf 927836086473162768) (lf 116558232961156) (lf 116558232961156)) (node (lf 4094124061) (lf 74774039224328) (lf 4094124061) (lf 4094124061)) (node (lf 7584194605) (lf 945832894810177548) (lf 7584194605) (lf 7584194605)) (lf 3277139)) (node (node (lf 1269903) (lf 138546787024920) (lf 1269903) (lf 1269903)) (node (lf 1053955576127045770) (lf 105015709876266) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135043461982863588) (lf 108862657576996) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 13086425104))) (node (node (node (lf 1006706695) (lf 107214061076526) (lf 1006706695) (lf 1006706695)) (node (lf 129204227498123) (lf 9150539916047970631720) (lf 129204227498123) (lf 129204227498123)) (node (lf 104576584825608357357961242) (lf 127550328922204) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093889000144529899614) (lf 14093533252) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1140973575) (lf 981901280086278228) (lf 1140973575) (lf 1140973575)) (node (lf 64325524299797) (lf 963870381587365942) (lf 64325524299797) (lf 64325524299797)) (node (lf 7986798631) (lf 891787499184635912) (lf 7986798631) (lf 7986798631)) (node (lf 3195179) (lf 909835981346619460) (lf 3195179) (lf 3195179))) (node (node (lf 10330320810210796666888) (lf 113254932742160) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 139100905906333) (lf 1044940126306500620) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040911023) (lf 111060607123476) (lf 16040911023) (lf 16040911023)) (lf 3342685)) (node (node (lf 1368227) (lf 1135043453861691416) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 13288333382) (lf 1695823) (lf 1695823)) (node (lf 16577880279) (lf 846766897147379748) (lf 16577880279) (lf 16577880279)) (lf 116559171977232))) (node (node (node (lf 13745036271621) (lf 4832387124) (lf 13745036271621) (lf 13745036271621)) (node (lf 59927477723149) (lf 954857684640104492) (lf 59927477723149) (lf 59927477723149)) (node (lf 68725718605853) (lf 8559919828922833928200) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195139) (lf 15570108508) (lf 3195139) (lf 3195139))) (node (node (lf 1224996691971784712) (lf 94560952975376) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 100617327796375) (lf 1080981565829988424) (lf 100617327796375) (lf 100617327796375)) (node (lf 66528037642281) (lf 666609716838957068) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 945864779573641286) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 783712100156669976) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 891817739512496148) (lf 614467) (lf 614467)) (node (lf 7852679219) (lf 846758098370002964) (lf 7852679219) (lf 7852679219)) (lf 3441009)) (node (node (lf 30239724216359) (lf 7822203199355556839452) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438020456222141603906) (lf 1098983324385181746) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130745) (lf 12349390886) (lf 16712130745) (lf 16712130745)) (lf 13086654488)))) (node (node (node (node (lf 1597573) (lf 981891931620196380) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 774711498374479912) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045589) (lf 108858027065412) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 93465736675370) (lf 16846119099) (lf 16846119099))) (node (node (lf 2885902347) (lf 1135014320695902262) (lf 2885902347) (lf 2885902347)) (node (lf 131403384971431) (lf 7822257252446690033710) (lf 131403384971431) (lf 131403384971431)) (node (lf 1892547) (lf 9127362568) (lf 1892547) (lf 1892547)) (node (lf 3408153) (lf 1098976173398655026) (lf 3408153) (lf 3408153))) (node (node (lf 46731190542357) (lf 783718697226534928) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399648923) (lf 860280996443275272) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315742763) (lf 846753701934104588) (lf 7315742763) (lf 7315742763)) (lf 3244363)) (node (node (lf 86321998758028) (lf 94562832187416) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729259987013) (lf 1044925280483532836) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727329169461) (lf 1098959680724238356) (lf 68727329169461) (lf 68727329169461)) (lf 3391869))) (node (node (node (lf 1409392645) (lf 783720904101576748) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962468488) (lf 954855485617012776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16577650899) (lf 108858899685446) (lf 16577650899) (lf 16577650899)) (node (lf 139105067245757) (lf 15570763880) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3020038157) (lf 131954482479176) (lf 3020038157) (lf 3020038157)) (node (lf 1089973376620322978) (lf 116553870278708) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7852564549) (lf 1044936277747367944) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 134152767570012) (lf 3178789) (lf 3178789))) (node (node (lf 1677910035) (lf 1135001672419213328) (lf 1677910035) (lf 1677910035)) (node (lf 68723570860061) (lf 12818939916) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584211023) (lf 90169885884436) (lf 7584211023) (lf 7584211023)) (lf 3359063)) (node (node (lf 104463940632718) (lf 116553870278680) (lf 104463940632718) (lf 104463940632718)) (node (lf 7315480645) (lf 93464864260138) (lf 7315480645) (lf 7315480645)) (node (lf 1135043461982748884) (lf 127554355527716) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 107213658325008))) (node (node (node (lf 9597689991) (lf 927837191689322542) (lf 9597689991) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 9150548923247225389096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 138003407855771) (lf 134148203995228) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023663) (lf 16375513156) (lf 2023663) (lf 2023663))) (node (node (lf 5301723143) (lf 981902379597906006) (lf 5301723143) (lf 5301723143)) (node (lf 1499191) (lf 1080966172667084858) (lf 1499191) (lf 1499191)) (node (lf 15638257863) (lf 909801898767892488) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 111056849027140) (lf 3359023) (lf 3359023))) (node (node (lf 1261025489527668744) (lf 131948912115728) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1135011022429847708) (lf 860277698713649172) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 62129856946281) (lf 9932996628) (lf 62129856946281) (lf 62129856946281)) (lf 3195235)) (node (node (lf 88253503491431971867082756) (lf 7822176177757792567324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893198023) (lf 1564764) (lf 13893198023) (lf 13893198023)) (node (lf 16577650871) (lf 1044925280483311652) (lf 16577650871) (lf 16577650871)) (lf 119859854393360))) (node (node (node (lf 40133852274697) (lf 117660831105076) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915460059277) (lf 819749695013699628) (lf 103915460059277) (lf 103915460059277)) (node (lf 8389369885) (lf 6567707497755597504520) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 134155988795496) (lf 3293443) (lf 3293443))) (node (node (lf 5570207763) (lf 4832034832) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 1135039055815114824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 108807751456828358694338600) (lf 6936714439023520940044) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473729) (lf 1098987168514932806) (lf 3473729) (lf 3473729))) (node (node (lf 1286173) (lf 954848888546885656) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 81370236551188) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 891794094777991188) (lf 16577896691) (lf 16577896691)) (lf 3539313)) (node (node (lf 88859811120682653817520134) (lf 1080949679992504348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438020456222074355730) (lf 108863999959110) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712016057) (lf 115459861659686) (lf 16712016057) (lf 16712016057)) (lf 117658683621400))))) (node (node (node (node (node (lf 90117) (lf 136352529055768) (lf 90117) (lf 90117)) (node (lf 127005875314855) (lf 9297996768450533867548) (lf 127005875314855) (lf 127005875314855)) (node (lf 8929206032956583854226) (lf 127555697705055) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615707) (lf 6936777503711955402790) (lf 8389615707) (lf 8389615707))) (node (node (lf 92368171745412) (lf 136347495456820) (lf 92368171745412) (lf 92368171745412)) (node (lf 103365704237196) (lf 1116987273641525292) (lf 103365704237196) (lf 103365704237196)) (node (lf 942181) (lf 8559955857719852957704) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 846774593728774194) (lf 3375377) (lf 3375377))) (node (node (lf 12013707411) (lf 131948911722512) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475176) (lf 9298239993616737894484) (lf 136351858475176) (lf 136351858475176)) (node (lf 132506789388457) (lf 6936741460621285212172) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195205) (lf 1098989367538188362) (lf 3195205) (lf 3195205))) (node (node (lf 51131384569869) (lf 774711497837576216) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821735768226848834) (lf 860280998322323492) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577880243) (lf 1098959680724041748) (lf 16577880243) (lf 16577880243)) (lf 3252619))) (node (node (node (lf 1204363) (lf 819747502097350696) (lf 1204363) (lf 1204363)) (node (lf 101716168335497) (lf 9150368779262130241576) (lf 101716168335497) (lf 101716168335497)) (node (lf 12544308438262509764628) (lf 6376095812) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 70926889558125) (lf 11945934898) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13624254603) (lf 981891933633462330) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 7896161322331974303790) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1990851) (lf 9127690248) (lf 1990851) (lf 1990851)) (node (lf 3244315) (lf 103366441926716) (lf 3244315) (lf 3244315))) (node (node (lf 83418980840616371454885892) (lf 963862685005709328) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9224227824150620029098) (lf 74773166587912) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16846250155) (lf 1044912086343778316) (lf 16846250155) (lf 16846250155)) (lf 3440975)) (node (node (lf 270359) (lf 95662343831576) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 91265841004582) (lf 1663051) (lf 1663051)) (node (lf 112434676557187076642734132) (lf 93469494558756) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3539325))) (node (node (node (lf 9463472261) (lf 954870334929666092) (lf 9463472261) (lf 9463472261)) (node (lf 58827831894059) (lf 1134999473396187176) (lf 58827831894059) (lf 58827831894059)) (node (lf 1761493) (lf 111057922941002) (lf 1761493) (lf 1761493)) (node (lf 16980541628) (lf 111063291478076) (lf 16980541628) (lf 16980541628))) (node (node (lf 85771370446980) (lf 954876383787122766) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538661834773) (lf 981901273039798324) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443547813) (lf 909801896486141960) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 103361341325372) (lf 3326245) (lf 3326245))) (node (node (lf 14429642899) (lf 131948911951888) (lf 14429642899) (lf 14429642899)) (node (lf 8389107757) (lf 105012756250636) (lf 8389107757) (lf 8389107757)) (node (lf 16175194347) (lf 93468420816916) (lf 16175194347) (lf 16175194347)) (lf 3391835)) (node (node (lf 270361) (lf 1135020364117164056) (lf 270361) (lf 270361)) (node (lf 7315628101) (lf 12819251250) (lf 7315628101) (lf 7315628101)) (node (lf 7986896983) (lf 7305712384087305895972) (lf 7986896983) (lf 7986896983)) (lf 100066497314832))) (node (node (node (lf 13355835527) (lf 1080959579020197934) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 783720896652492844) (lf 59926403964965) (lf 59926403964965)) (node (lf 137453651968154) (lf 134148204101727) (lf 137453651968154) (lf 137453651968154)) (node (lf 8658067569) (lf 134153707094086) (lf 8658067569) (lf 8658067569))) (node (node (lf 13892706439) (lf 1117012567442522202) (lf 13892706439) (lf 13892706439)) (node (lf 1396180759362289686) (lf 1117005965339246664) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 16577781927) (lf 1044909887320719368) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 7248511044) (lf 3424567) (lf 3424567))) (node (node (lf 3959644179) (lf 1135023662652096528) (lf 3959644179) (lf 3959644179)) (node (lf 21475328032) (lf 9932890132) (lf 21475328032) (lf 21475328032)) (node (lf 1657395039200723048) (lf 9002812830075578630164) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3309929)) (node (node (lf 125905692598437) (lf 774704902646890524) (lf 125905692598437) (lf 125905692598437)) (node (lf 16040714383) (lf 105015306387506) (lf 16040714383) (lf 16040714383)) (node (lf 1693419988264583272) (lf 909817291930681380) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 138551552344080)))) (node (node (node (node (lf 90119) (lf 89620667072540) (lf 90119) (lf 90119)) (node (lf 8486285992611741450374) (lf 1116978477548503068) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327672045651) (lf 105015977476156) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599019) (lf 103365502009386) (lf 16980599019) (lf 16980599019))) (node (node (lf 11275411590) (lf 107214598111286) (lf 11275411590) (lf 11275411590)) (node (lf 25841409253391) (lf 8855401020266358947884) (lf 25841409253391) (lf 25841409253391)) (node (lf 1892581) (lf 6567779555349635563528) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 1098976173398458418) (lf 3490065) (lf 3490065))) (node (node (lf 12013756563) (lf 774704900767711248) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 12818571332) (lf 33539064487979) (lf 33539064487979)) (node (lf 9150666052579048063144) (lf 9395798028) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342661) (lf 9003056058540317540434) (lf 3342661) (lf 3342661))) (node (node (lf 85837127663780156267462668) (lf 954855485616750616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217821735768159698950) (lf 90166329376804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224480056519836713138) (lf 891794097328144404) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3449251))) (node (node (node (lf 1597587) (lf 92363809120296) (lf 1597587) (lf 1597587)) (node (lf 128105521160357) (lf 1080956277062271016) (lf 128105521160357) (lf 128105521160357)) (node (lf 134154714497172) (lf 7248535620) (lf 134154714497172) (lf 134154714497172)) (node (lf 68726792364093) (lf 11946262578) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13624369291) (lf 113262784528456) (lf 13624369291) (lf 13624369291)) (node (lf 32439284424723) (lf 1116992771199516724) (lf 32439284424723) (lf 32439284424723)) (node (lf 7315726437) (lf 801715507710803976) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 12348784708) (lf 3522845) (lf 3522845))) (node (node (lf 85771907383428) (lf 1134999473395925008) (lf 85771907383428) (lf 85771907383428)) (node (lf 1548349) (lf 74773166784520) (lf 1548349) (lf 1548349)) (node (lf 7584194667) (lf 8560181039900245147660) (lf 7584194667) (lf 7584194667)) (lf 3162451)) (node (node (lf 188431) (lf 116553870114840) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 105014501408806) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104933028053) (lf 12349374500) (lf 139104933028053) (lf 139104933028053)) (lf 3506559))) (node (node (node (lf 11074117765) (lf 1080958479508570156) (lf 11074117765) (lf 11074117765)) (node (lf 96218878664843) (lf 7896161319033439420456) (lf 96218878664843) (lf 96218878664843)) (node (lf 16644751572) (lf 115455969452114) (lf 16644751572) (lf 16644751572)) (node (lf 1007735) (lf 134153036005436) (lf 1007735) (lf 1007735))) (node (node (lf 94568470126724) (lf 1117005970372755534) (lf 94568470126724) (lf 94568470126724)) (node (lf 64324987412501) (lf 1117024657037197364) (lf 64324987412501) (lf 64324987412501)) (node (lf 7047274567) (lf 1098953083654275080) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 103361341521980) (lf 3326247) (lf 3326247))) (node (node (lf 963870385950048390) (lf 102259413696528) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399599773) (lf 945860934504169484) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040943823) (lf 103364025614356) (lf 16040943823) (lf 16040943823)) (lf 3539291)) (node (node (lf 352291) (lf 1135023662652096536) (lf 352291) (lf 352291)) (node (lf 1495254456089526340) (lf 12617244732) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 16712130791) (lf 1098979475154960420) (lf 16712130791) (lf 16712130791)) (lf 13086818320))) (node (node (node (lf 7305658333200028598407) (lf 1135014320159031342) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538124849165) (lf 837764092583641132) (lf 33538124849165) (lf 33538124849165)) (node (lf 51133398294557) (lf 630578719186059272) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056881) (lf 14093615186) (lf 1056881) (lf 1056881))) (node (node (lf 10035172900632860393480) (lf 1135043458626453624) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 1080980466318344264) (lf 135802102669491) (lf 135802102669491)) (node (lf 66528037642343) (lf 1098953083654602760) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440955) (lf 134148204101700) (lf 3440955) (lf 3440955))) (node (node (lf 10537361547) (lf 1135043453861691408) (lf 10537361547) (lf 10537361547)) (node (lf 21475885088) (lf 860290892853379092) (lf 21475885088) (lf 21475885088)) (node (lf 1990771) (lf 101165002620948) (lf 1990771) (lf 1990771)) (lf 3285391)) (node (node (lf 1026913085091496068) (lf 9150359765465805717532) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1728595) (lf 105015306584114) (lf 1728595) (lf 1728595)) (node (lf 16712130805) (lf 93469628776486) (lf 16712130805) (lf 16712130805)) (lf 94568939094040)))) (node (node (node (node (lf 1138821) (lf 107212853280796) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 9150539909450900865052) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135158293) (lf 103361341546556) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315707) (lf 11409391658) (lf 16846315707) (lf 16846315707))) (node (node (lf 5033271307) (lf 981891933365026870) (lf 5033271307) (lf 5033271307)) (node (lf 1360147563759878158) (lf 95662343880750) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1876131) (lf 97865662087176) (lf 1876131) (lf 1876131)) (node (lf 3293461) (lf 909824988512075826) (lf 3293461) (lf 3293461))) (node (node (lf 1220629) (lf 954848888546885648) (lf 1220629) (lf 1220629)) (node (lf 11585104750433446281242) (lf 666607518017028104) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1117024664621449384) (lf 134149814779916) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3342663)) (node (node (lf 103914386186381) (lf 1116985074618007576) (lf 103914386186381) (lf 103914386186381)) (node (lf 963883583311200390) (lf 105014367060004) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727597867093) (lf 9002956945263654748180) (lf 68727597867093) (lf 68727597867093)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 1080956280485314600) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468516) (lf 8043618178033072422952) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12618104422856248672278) (lf 108864469696582) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672121417788) (lf 13289062470) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946263563) (lf 119859854393416) (lf 1946263563) (lf 1946263563)) (node (lf 133603213631667) (lf 1116994970222805044) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852630117) (lf 891813890416492552) (lf 7852630117) (lf 7852630117)) (node (lf 3473695) (lf 1044943977549987910) (lf 3473695) (lf 3473695))) (node (node (lf 954848892909928580) (lf 954857684640038928) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389107771) (lf 1098983321566609416) (lf 8389107771) (lf 8389107771)) (node (lf 8389500973) (lf 76973062455308) (lf 8389500973) (lf 8389500973)) (lf 3424597)) (node (node (lf 1564827) (lf 1135007169977434136) (lf 1564827) (lf 1564827)) (node (lf 1053962173196812426) (lf 860290894329774122) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135043461982863572) (lf 111061680865316) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 89620666875920))) (node (node (node (lf 2617319431) (lf 837765199141748782) (lf 2617319431) (lf 2617319431)) (node (lf 6862972516324592599178) (lf 9298113868637915480104) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 104576584825608357357895706) (lf 12818677852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 753732) (lf 2056439) (lf 2056439))) (node (node (lf 3154255887) (lf 1080980471888609364) (lf 3154255887) (lf 3154255887)) (node (lf 64324987297813) (lf 1135007169977581622) (lf 64324987297813) (lf 64324987297813)) (node (lf 6912794663) (lf 891787500258377736) (lf 6912794663) (lf 6912794663)) (node (lf 3375405) (lf 945864778902454340) (lf 3375405) (lf 3375405))) (node (node (lf 1261025489527685140) (lf 116553870278672) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 103916332482716) (lf 105012756578316) (lf 103916332482716) (lf 103916332482716)) (node (lf 16040714415) (lf 115458653700116) (lf 16040714415) (lf 16040714415)) (lf 3318163)) (node (node (lf 1400995) (lf 756690502795198492) (lf 1400995) (lf 1400995)) (node (lf 12322848423038629232654) (lf 13557555274) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577880247) (lf 9002857874867945439268) (lf 16577880247) (lf 16577880247)) (lf 116561319460880))) (node (node (node (lf 22541129293829) (lf 13086818356) (lf 22541129293829) (lf 22541129293829)) (node (lf 11068532865973856059404) (lf 1080958476085526572) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8389369941) (lf 630578721870413832) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 884828) (lf 3219847) (lf 3219847))) (node (node (lf 1224996691971768328) (lf 95660598820880) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135801968418983) (lf 1135024762163740744) (lf 135801968418983) (lf 135801968418983)) (node (lf 62129453998121) (lf 666609717912698892) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375425) (lf 945864780647383110) (lf 3375425) (lf 3375425))) (node (node (lf 12550627467) (lf 85765396856856) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 909832138022010900) (lf 680003) (lf 680003)) (node (lf 7986896947) (lf 846758099980615700) (lf 7986896947) (lf 7986896947)) (lf 3457393)) (node (node (lf 30239724199943) (lf 837755296490618908) (lf 30239724199943) (lf 30239724199943)) (node (lf 102157552558725185994768402) (lf 105015978426428) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114409) (lf 103365233573926) (lf 16712114409) (lf 16712114409)) (lf 13086818328)))) (node (node (node (node (lf 1138823) (lf 1116999920441557020) (lf 1138823) (lf 1138823)) (node (lf 1333122667058069512) (lf 774711499716657192) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 64327135043605) (lf 111057050353732) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298289549712696230074) (lf 909820590465564714) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5033517067) (lf 107214866546746) (lf 5033517067) (lf 5033517067)) (node (lf 131403384938639) (lf 927837185985019950) (lf 131403384938639) (lf 131403384938639)) (node (lf 1892515) (lf 108860778528776) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 1098976173398786098) (lf 3424537) (lf 3424537))) (node (node (lf 46732801155093) (lf 92362466721808) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001394393267) (lf 9127583752) (lf 138001394393267) (lf 138001394393267)) (node (lf 7181262891) (lf 846753703007846412) (lf 7181262891) (lf 7181262891)) (lf 3391821)) (node (node (lf 103364630364308) (lf 1080958476085461016) (lf 103364630364308) (lf 103364630364308)) (node (lf 40136939708425) (lf 105014367191076) (lf 40136939708425) (lf 40136939708425)) (node (lf 112434676557187077582389332) (lf 9003056024455457079316) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3416479))) (node (node (node (lf 2483134469) (lf 94568939159596) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962452104) (lf 963862685005971496) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14430134423) (lf 1098987173548294214) (lf 14430134423) (lf 14430134423)) (node (lf 16980590836) (lf 1507436) (lf 16980590836) (lf 16980590836))) (node (node (lf 3020136461) (lf 136352529055816) (lf 3020136461) (lf 3020136461)) (node (lf 1089971177395601554) (lf 131948912115764) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7852564517) (lf 101164197445640) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 134152767570028) (lf 3195173) (lf 3195173))) (node (node (lf 3691192343) (lf 95662343831568) (lf 3691192343) (lf 3691192343)) (node (lf 4094074925) (lf 860285394758287372) (lf 4094074925) (lf 4094074925)) (node (lf 7584210991) (lf 828752501322055700) (lf 7584210991) (lf 7584210991)) (lf 3424599)) (node (node (lf 2214830105) (lf 119852807815192) (lf 2214830105) (lf 2214830105)) (node (lf 5033730061) (lf 945860936517435434) (lf 5033730061) (lf 5033730061)) (node (lf 2023543) (lf 11006738468) (lf 2023543) (lf 2023543)) (lf 94568939094032))) (node (node (node (lf 10134560903) (lf 954858789453594670) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 9298122875837170237480) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138003407790235) (lf 127556167499880) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023615) (lf 115462009143366) (lf 2023615) (lf 2023615))) (node (node (lf 5301985295) (lf 1080981571400237142) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 1135009369000837178) (lf 30239992635415) (lf 30239992635415)) (node (lf 15638257831) (lf 945830694713180168) (lf 15638257831) (lf 15638257831)) (node (lf 3408175) (lf 1044946171204288580) (lf 3408175) (lf 3408175))) (node (node (lf 1269787) (lf 136347495497744) (lf 1269787) (lf 1269787)) (node (lf 138551150084252) (lf 738671709124853780) (lf 138551150084252) (lf 138551150084252)) (node (lf 13577380161132323242088) (lf 134150351650836) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309923)) (node (node (lf 88255274378863047984037892) (lf 8855193845887406506012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714443) (lf 1564780) (lf 16040714443) (lf 16040714443)) (node (lf 9150697582724241866934) (lf 90167201792036) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 131952334995472))) (node (node (node (lf 40134926016521) (lf 131952334995508) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460010125) (lf 7822257251347178405932) (lf 103915460010125) (lf 103915460010125)) (node (lf 12839492372788973043740) (lf 666607516205088776) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3350935) (lf 16375513196) (lf 3350935) (lf 3350935))) (node (node (lf 5570256915) (lf 113254932348944) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651826838) (lf 1135043453861691464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136905372803303) (lf 738667309266403340) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506497) (lf 1044943972449714246) (lf 3506497) (lf 3506497))) (node (node (lf 51129237069837) (lf 963856087935844376) (lf 51129237069837) (lf 51129237069837)) (node (lf 5704851525) (lf 1044916484390510612) (lf 5704851525) (lf 5704851525)) (node (lf 16846332147) (lf 945837291111743508) (lf 16846332147) (lf 16846332147)) (lf 3178869)) (node (node (lf 100617059377319) (lf 1116978477548339228) (lf 100617059377319) (lf 100617059377319)) (node (lf 133605361361107) (lf 111063493705802) (lf 133605361361107) (lf 133605361361107)) (node (lf 1121531563521933496) (lf 11140825126) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 117660831105048))))) (node (node (node (node (node (lf 155653) (lf 138551552344088) (lf 155653) (lf 155653)) (node (lf 100617059360903) (lf 927827290380369948) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056095482002) (lf 12819300460) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 1044936279760633894) (lf 8389615675) (lf 8389615675))) (node (node (lf 9195012228) (lf 136352529055796) (lf 9195012228) (lf 9195012228)) (node (lf 846771849111306380) (lf 1135001672419442732) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 942183) (lf 666607518889443336) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 9002857882564526833714) (lf 3408145) (lf 3408145))) (node (node (lf 14161191059) (lf 136347495104528) (lf 14161191059) (lf 14161191059)) (node (lf 16644513974) (lf 9298276037806919712880) (lf 16644513974) (lf 16644513974)) (node (lf 136904835899561) (lf 97865930522636) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227973) (lf 1098989367538319434) (lf 3227973) (lf 3227973))) (node (node (lf 85835946946058649289785356) (lf 92362466721816) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98530627489893313900199942) (lf 12819136548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846315731) (lf 7748524305053594992660) (lf 16846315731) (lf 16846315731)) (lf 3375481))) (node (node (node (lf 1335435) (lf 878301994170105896) (lf 1335435) (lf 1335435)) (node (lf 128105521160359) (lf 837761893560385576) (lf 128105521160359) (lf 128105521160359)) (node (lf 16443416787) (lf 127556167467076) (lf 16443416787) (lf 16443416787)) (node (lf 68727329366109) (lf 115460666966066) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11476787339) (lf 1080971125435793466) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 9150539919346505515054) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1990819) (lf 134149546344456) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 1098981675520393276) (lf 3391773) (lf 3391773))) (node (node (lf 83418980840616371656237060) (lf 981877083783626768) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9224227824150620029082) (lf 891817738707189768) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772246187) (lf 76973062258700) (lf 15772246187) (lf 15772246187)) (lf 3457359)) (node (node (lf 270351) (lf 954858784151683096) (lf 270351) (lf 270351)) (node (lf 6107553867) (lf 105014501277734) (lf 6107553867) (lf 6107553867)) (node (lf 139104933028083) (lf 6936741473815424745508) (lf 139104933028083) (lf 139104933028083)) (lf 3359103))) (node (node (node (lf 10000343173) (lf 963864889196724268) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 7822347321140702724136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16711868629) (lf 1098989372571549770) (lf 16711868629) (lf 16711868629)) (node (lf 1056891) (lf 12617220156) (lf 1056891) (lf 1056891))) (node (node (lf 94567463469188) (lf 963883583041880142) (lf 94567463469188) (lf 94567463469188)) (node (lf 64325524299827) (lf 1080980466318344244) (lf 64325524299827) (lf 64325524299827)) (node (lf 134155989721252) (lf 945830694041976840) (lf 134155989721252) (lf 134155989721252)) (node (lf 3162407) (lf 909830484996472892) (lf 3162407) (lf 3162407))) (node (node (lf 12282159239) (lf 136347495333904) (lf 12282159239) (lf 12282159239)) (node (lf 8389107741) (lf 76972189843468) (lf 8389107741) (lf 8389107741)) (node (lf 16175194343) (lf 6936741465019331723284) (lf 16175194343) (lf 16175194343)) (lf 3440987)) (node (node (lf 270353) (lf 981901273039798296) (lf 270353) (lf 270353)) (node (lf 6241689613) (lf 1564856) (lf 6241689613) (lf 6241689613)) (node (lf 7986896951) (lf 846777896021753892) (lf 7986896951) (lf 7986896951)) (lf 102265520603152))) (node (node (node (lf 11208417415) (lf 1116988376039227438) (lf 11208417415) (lf 11208417415)) (node (lf 33538124898317) (lf 783720897994670124) (lf 33538124898317) (lf 33538124898317)) (node (lf 1126020317460381850) (lf 5460866824533992112136) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1056893) (lf 13556744266) (lf 1056893) (lf 1056893))) (node (node (lf 13892968591) (lf 1135026965952036954) (lf 13892968591) (lf 13892968591)) (node (lf 1396180759362191382) (lf 1135020364117164104) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 15503777959) (lf 74774039199752) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 134148203970628) (lf 3522871) (lf 3522871))) (node (node (lf 6107389979) (lf 1135024762163740688) (lf 6107389979) (lf 6107389979)) (node (lf 21475885116) (lf 860285395295158292) (lf 21475885116) (lf 21475885116)) (node (lf 1657395039200706664) (lf 846777894948012052) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3342697)) (node (node (lf 774711505958748292) (lf 7600833263271384809500) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1071970524325265550) (lf 97862910771250) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1693423836756623464) (lf 90167201988644) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 107212852920344)))) (node (node (node (node (lf 155659) (lf 819744752848519196) (lf 155659) (lf 155659)) (node (lf 8486322021408760414342) (lf 1134992876326420508) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132995624981) (lf 103360468910140) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599003) (lf 11409063978) (lf 16980599003) (lf 16980599003))) (node (node (lf 11275411588) (lf 927848737836482614) (lf 11275411588) (lf 11275411588)) (node (lf 61026049810471) (lf 9150666019036560490540) (lf 61026049810471) (lf 61026049810471)) (node (lf 1925349) (lf 9002749773083725561864) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 891810588928819250) (lf 3522833) (lf 3522833))) (node (node (lf 14161240211) (lf 85765396856848) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 134153237332063) (lf 32439015923739) (lf 32439015923739)) (node (lf 1080992019110461608) (lf 9395994636) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162439) (lf 1099005860212703324) (lf 3162439) (lf 3162439))) (node (node (lf 85837127663781805736230924) (lf 963862685005709336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393151111) (lf 891817740586237988) (lf 118211393151111) (lf 118211393151111)) (node (lf 2007157) (lf 9002902902068126203924) (lf 2007157) (lf 2007157)) (lf 3473785))) (node (node (node (lf 7158066364012550996100) (lf 107213658587176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 1116985074618105896) (lf 128104447385737) (lf 128104447385737)) (node (lf 1761367) (lf 134153237332036) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 134152364916786) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13624500363) (lf 116559171977288) (lf 13624500363) (lf 13624500363)) (node (lf 63225878470707) (lf 1135007169977434164) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852597349) (lf 9002812823478508863496) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 127555697705028) (lf 3359007) (lf 3359007))) (node (node (lf 954848892909928580) (lf 94561490010128) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094124085) (lf 1044909887320743944) (lf 4094124085) (lf 4094124085)) (node (lf 8389501035) (lf 909804096717406220) (lf 8389501035) (lf 8389501035)) (lf 3195219)) (node (node (lf 10551960966120767406094) (lf 131948911951896) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1053962173398212802) (lf 91266713640998) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104664461525) (lf 103365099356196) (lf 139104664461525) (lf 139104664461525)) (lf 3539327))) (node (node (node (lf 11074183301) (lf 1135001675037114412) (lf 11074183301) (lf 11074183301)) (node (lf 129204361732267) (lf 8043735271623384268840) (lf 129204361732267) (lf 129204361732267)) (node (lf 51133398278219) (lf 1098993770618060882) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007727) (lf 13288128580) (lf 1007727) (lf 1007727))) (node (node (lf 1171471) (lf 1135020368882270286) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 1135039055815114804) (lf 33538661720085) (lf 33538661720085)) (node (lf 7047274535) (lf 7453376393276635529224) (lf 7047274535) (lf 7047274535)) (node (lf 3424553) (lf 1098981670956793916) (lf 3424553) (lf 3424553))) (node (node (lf 13745439023113) (lf 954865381221548048) (lf 13745439023113) (lf 13745439023113)) (node (lf 139100906021037) (lf 105012756447244) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040943791) (lf 9932668948) (lf 16040943791) (lf 16040943791)) (lf 3178845)) (node (node (lf 417827) (lf 1135024762163740696) (lf 417827) (lf 417827)) (node (lf 1495245658788495372) (lf 1564740) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16712130775) (lf 846766894463025188) (lf 16712130775) (lf 16712130775)) (lf 113260637044752))) (node (node (node (lf 1122313) (lf 102265520603188) (lf 1122313) (lf 1122313)) (node (lf 59927477723173) (lf 94562832252972) (lf 59927477723173) (lf 59927477723173)) (node (lf 8389369947) (lf 7305541231908302716936) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 127557442535506) (lf 3162371) (lf 3162371))) (node (node (lf 1224988445433233416) (lf 85763786211344) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135802102669479) (lf 1117009263874179144) (lf 135802102669479) (lf 135802102669479)) (node (lf 66528037642341) (lf 6051198665889813790732) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506491) (lf 909835982554611782) (lf 3506491) (lf 3506491))) (node (node (lf 12550643867) (lf 756690501989793816) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 105013293121556) (lf 565315) (lf 565315)) (node (lf 8255348851) (lf 101165002752020) (lf 8255348851) (lf 8255348851)) (lf 3375473)) (node (node (lf 1026915284114751620) (lf 783712100559470620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50033618231379) (lf 97862910967858) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775554745) (lf 6936741474914936373286) (lf 136905775554745) (lf 136905775554745)) (lf 107213926793240)))) (node (node (node (node (lf 1204357) (lf 954870333855924252) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 9298113862040845713436) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327672045637) (lf 1098983325056270396) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250203) (lf 134151828045866) (lf 16846250203) (lf 16846250203))) (node (node (lf 2885804043) (lf 1080971125167358006) (lf 2885804043) (lf 2885804043)) (node (lf 1360147563759845390) (lf 954858784151732270) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1925351) (lf 12349145096) (lf 1925351) (lf 1925351)) (node (lf 3326229) (lf 945853785531105330) (lf 3326229) (lf 3326229))) (node (node (lf 15944596496403) (lf 1134992876326060048) (lf 15944596496403) (lf 15944596496403)) (node (lf 11585104750433446215706) (lf 860277697908342792) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925227) (lf 801717706734059532) (lf 1925227) (lf 1925227)) (lf 3424585)) (node (node (lf 103914386137229) (lf 1134999473395925016) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035941177349128326) (lf 90166329573412) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727597867061) (lf 1044916484390486036) (lf 68727597867061) (lf 68727597867061)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 1080971124227833896) (lf 2483101701) (lf 2483101701)) (node (lf 1044928033423917192) (lf 8855274917277769089064) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12618104422856248573974) (lf 108858027245638) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852565098911132447113276) (lf 13557497930) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 24740957921293) (lf 131948912115747) (lf 24740957921293) (lf 24740957921293)) (node (lf 133602945163411) (lf 1135009369000722484) (lf 133602945163411) (lf 133602945163411)) (node (lf 7315693637) (lf 945857085945036808) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 115461069701202) (lf 3490079) (lf 3490079))) (node (node (lf 116558702747780) (lf 1080958476085461008) (lf 116558702747780) (lf 116558702747780)) (node (lf 33539064504349) (lf 860268902083624972) (lf 33539064504349) (lf 33539064504349)) (node (lf 110016824881924623630630956) (lf 1098955282677727244) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3473749)) (node (node (lf 1237135) (lf 102259413696536) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 846770194809847850) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117027414004498644) (lf 115459727441956) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 107212852920336))) (node (node (node (lf 4764803079) (lf 95668450951214) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695816810658) (lf 8043744278822639026216) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 138003407855819) (lf 7248535644) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056431) (lf 15570108484) (lf 2056431) (lf 2056431))) (node (node (lf 5301739535) (lf 1117009268907638868) (lf 5301739535) (lf 5301739535)) (node (lf 11363716799950764785684) (lf 8855392018564662329398) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16040927463) (lf 909801897694150664) (lf 16040927463) (lf 16040927463)) (node (lf 3391789) (lf 108857825738820) (lf 3391789) (lf 3391789))) (node (node (lf 1261021641035644936) (lf 117653516124176) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 138551150198956) (lf 76973062479884) (lf 138551150198956) (lf 138551150198956)) (node (lf 8855513644349823500462) (lf 9932865556) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3514795)) (node (node (lf 1466531) (lf 6862945485923151052828) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 14094426194) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577781975) (lf 909817289648930852) (lf 16577781975) (lf 16577781975)) (lf 117658683621392))) (node (node (node (lf 40133315338245) (lf 113262784528436) (lf 40133315338245) (lf 40133315338245)) (node (lf 11068532865973856010252) (lf 1116987273641361452) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6241820701) (lf 6051198663690790535176) (lf 6241820701) (lf 6241820701)) (node (lf 3227907) (lf 16375513180) (lf 3227907) (lf 3227907))) (node (node (lf 1204243) (lf 3489857552) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 1080983764853276744) (lf 135801968320663) (lf 135801968320663)) (node (lf 66527500509225) (lf 6272631652368769122316) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408193) (lf 1044943972181180486) (lf 3408193) (lf 3408193))) (node (node (lf 14698111115) (lf 819740897712504856) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 945860935041040404) (lf 1630403) (lf 1630403)) (node (lf 8255332403) (lf 846758101054357524) (lf 8255332403) (lf 8255332403)) (lf 3482023)) (node (node (lf 56628540203047) (lf 85766739230748) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438002440724053245970) (lf 12819300420) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641238713) (lf 11140628518) (lf 136905641238713) (lf 136905641238713)) (lf 113262784528408)))) (node (node (node (node (lf 1204359) (lf 1134996726765027356) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 7600833269868454576168) (lf 101716168335525) (lf 101716168335525)) (node (lf 12544308438262509879364) (lf 115461539381316) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2072701) (lf 93465736871978) (lf 2072701) (lf 2072701))) (node (node (lf 9597722763) (lf 927848738104918074) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 954858784151896110) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1990891) (lf 111059801817096) (lf 1990891) (lf 1990891)) (node (lf 3473689) (lf 103366441599036) (lf 3473689) (lf 3473689))) (node (node (lf 46732801187861) (lf 92363808899088) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001260109979) (lf 101164197339144) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040943819) (lf 891789696731480076) (lf 16040943819) (lf 16040943819)) (lf 3457357)) (node (node (lf 103364630364300) (lf 1116987273641295896) (lf 103364630364300) (lf 103364630364300)) (node (lf 57729259986953) (lf 90167202013220) (lf 57729259986953) (lf 57729259986953)) (node (lf 112434676557187077582258228) (lf 1098959680724369428) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3441021))) (node (node (node (lf 2483200005) (lf 819749701120606252) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 981877083783888936) (lf 1400875) (lf 1400875)) (node (lf 16577650887) (lf 945866978798223434) (lf 16577650887) (lf 16577650887)) (node (lf 139105000128700) (lf 16376070260) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 95118293049483) (lf 138546787188771) (lf 95118293049483) (lf 95118293049483)) (node (lf 1089973376418857106) (lf 136347495497780) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6778560549) (lf 846751501300236296) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 909830483788464188) (lf 3227941) (lf 3227941))) (node (node (lf 5838675991) (lf 954858784151683088) (lf 5838675991) (lf 5838675991)) (node (lf 4094074909) (lf 105015709630476) (lf 4094074909) (lf 4094074909)) (node (lf 7449960527) (lf 738671707312914452) (lf 7449960527) (lf 7449960527)) (lf 3490135)) (node (node (lf 2214830097) (lf 131948912115736) (lf 2214830097) (lf 2214830097)) (node (lf 7315628107) (lf 105014769713194) (lf 7315628107) (lf 7315628107)) (node (lf 8121147507) (lf 134151425392676) (lf 8121147507) (lf 8121147507)) (lf 95668450738192))) (node (node (node (lf 11208302727) (lf 954870335063883822) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 9150666016837537234984) (lf 1417261) (lf 1417261)) (node (lf 137453652033738) (lf 127550597431391) (lf 137453652033738) (lf 137453652033738)) (node (lf 1958079) (lf 13288308806) (lf 1958079) (lf 1958079))) (node (node (lf 11745222795) (lf 1117010368419266646) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258023) (lf 8855392020763685584954) (lf 65424633258023) (lf 65424633258023)) (node (lf 16040911047) (lf 8560235080896750436360) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 115454895603780) (lf 3162419) (lf 3162419))) (node (node (lf 1946378251) (lf 138546787188752) (lf 1946378251) (lf 1946378251)) (node (lf 1564859) (lf 747678908379611156) (lf 1564859) (lf 1564859)) (node (lf 13577380161132323242088) (lf 828760197903564820) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342691)) (node (node (lf 88255274414891845003001860) (lf 9150341751067296202780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893197967) (lf 16376127604) (lf 13893197967) (lf 13893197967)) (node (lf 2039929) (lf 1098968476817063972) (lf 2039929) (lf 2039929)) (lf 131954482479120))) (node (node (node (lf 40134926082057) (lf 131954482479156) (lf 40134926082057) (lf 40134926082057)) (node (lf 846771849111306380) (lf 9297996777246626889772) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 778331) (lf 7305577260705321746440) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 846777896961278002) (lf 3211529) (lf 3211529))) (node (node (lf 5570453523) (lf 116553869885456) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 8043744299713359953998) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132506789404841) (lf 738667311950757900) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522881) (lf 1098987168515063878) (lf 3522881) (lf 3522881))) (node (node (lf 33537050976269) (lf 981870486713761816) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681115941660810297348) (lf 105013293449236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443662547) (lf 81370035027988) (lf 16443662547) (lf 16443662547)) (lf 3277173)) (node (node (lf 96218610196615) (lf 1134992876326256668) (lf 96218610196615) (lf 96218610196615)) (node (lf 8929206034056162730178) (lf 111063023214666) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2056315) (lf 127554489745446) (lf 2056315) (lf 2056315)) (lf 119859854393368))))) (node (node (node (node (node (lf 286725) (lf 774708756574732316) (lf 286725) (lf 286725)) (node (lf 6715398561535624495238) (lf 954848888547246108) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1744981) (lf 12348915807) (lf 1744981) (lf 1744981)) (node (lf 8255135803) (lf 97867943788586) (lf 8255135803) (lf 8255135803))) (node (node (lf 92368171745412) (lf 138549404860468) (lf 92368171745412) (lf 92368171745412)) (node (lf 103365704188044) (lf 9150512896649229615148) (lf 103365704188044) (lf 103365704188044)) (node (lf 942187) (lf 9002677715489687502856) (lf 942187) (lf 942187)) (node (lf 3440913) (lf 945853783786160178) (lf 3440913) (lf 3440913))) (node (node (lf 12013723795) (lf 138546786795536) (lf 12013723795) (lf 12013723795)) (node (lf 16644513960) (lf 105013293342740) (lf 16644513960) (lf 16644513960)) (node (lf 136905372803241) (lf 12349177868) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260741) (lf 1044950569250947154) (lf 3260741) (lf 3260741))) (node (node (lf 85837127663781805736280084) (lf 92363808899096) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217785703672605851654) (lf 101166076387364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846315699) (lf 891794096254402580) (lf 16846315699) (lf 16846315699)) (lf 3408249))) (node (node (node (lf 1597579) (lf 837761900606865448) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 92363808997416) (lf 128104447402121) (lf 128104447402121)) (node (lf 14295916693) (lf 127550328922180) (lf 14295916693) (lf 14295916693)) (node (lf 68727329366077) (lf 11946131506) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13624270987) (lf 1116999922454822970) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 9298113871936450363438) (lf 1466419) (lf 1466419)) (node (lf 8929278100447367282850) (lf 801715505026449416) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 108863999754308) (lf 3440925) (lf 3440925))) (node (node (lf 117108525670547) (lf 1080956277062172688) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150619963546) (lf 909832137216704520) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126030764498567338) (lf 1098955282677530636) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3490127)) (node (node (lf 221207) (lf 1135002771930857496) (lf 221207) (lf 221207)) (node (lf 7181393995) (lf 91265841201190) (lf 7181393995) (lf 7181393995)) (node (lf 139104664576213) (lf 765702102780821540) (lf 139104664576213) (lf 139104664576213)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 981879287706239020) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 9150512894450206359592) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 2040023) (lf 115455097012306) (lf 2040023) (lf 2040023)) (node (lf 1056887) (lf 127555966140476) (lf 1056887) (lf 1056887))) (node (node (lf 94568470126730) (lf 981897981551394894) (lf 94568470126730) (lf 94568470126730)) (node (lf 29140480991253) (lf 1135023662652096564) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892455) (lf 74772965261320) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 909830486070214716) (lf 3211559) (lf 3211559))) (node (node (lf 14429642887) (lf 138546787024912) (lf 14429642887) (lf 14429642887)) (node (lf 33538661785629) (lf 891817738975625228) (lf 33538661785629) (lf 33538661785629)) (node (lf 16175194319) (lf 97866467393556) (lf 16175194319) (lf 16175194319)) (lf 3473755)) (node (node (lf 303139) (lf 1080980466318344216) (lf 303139) (lf 303139)) (node (lf 7315431437) (lf 1507423) (lf 7315431437) (lf 7315431437)) (node (lf 7986667575) (lf 101166076362788) (lf 7986667575) (lf 7986667575)) (lf 4832124944))) (node (node (node (lf 13355901063) (lf 1116999921649516590) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723179) (lf 9150368781461153497132) (lf 59927477723179) (lf 59927477723179)) (node (lf 6241869909) (lf 6051162634893771505672) (lf 6241869909) (lf 6241869909)) (node (lf 8658034801) (lf 13556875338) (lf 8658034801) (lf 8658034801))) (node (node (lf 927837190347636870) (lf 1117024662070427760) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 101717107957927) (lf 963886874261880904) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076870068535266164902) (lf 1098953083654471688) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 127550597431364) (lf 3359035) (lf 3359035))) (node (node (lf 85232590957988797898440714) (lf 1117024657037197328) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 175930450870304) (lf 801722103908155412) (lf 175930450870304) (lf 175930450870304)) (node (lf 16175194345) (lf 101165002424340) (lf 16175194345) (lf 16175194345)) (lf 3244397)) (node (node (lf 1026915284316102818) (lf 7895981168451274506268) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1974479) (lf 891817741525762098) (lf 1974479) (lf 1974479)) (node (lf 1693423836756607080) (lf 1044925280752042020) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 92369915805720)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878301993364799516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 7822347314543632957468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135158341) (lf 103360469106748) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980598971) (lf 108863060230186) (lf 16980598971) (lf 16980598971))) (node (node (lf 1138699) (lf 954870335600754742) (lf 1138699) (lf 1138699)) (node (lf 61026049777679) (lf 9298239971626505338924) (lf 61026049777679) (lf 61026049777679)) (node (lf 1990885) (lf 91268592222216) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 891810590002561074) (lf 3178773) (lf 3178773))) (node (node (lf 14161436819) (lf 837755296490422288) (lf 14161436819) (lf 14161436819)) (node (lf 67623924949035) (lf 860264503768612872) (lf 67623924949035) (lf 67623924949035)) (node (lf 1117020816129425576) (lf 127552744914956) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3211591) (lf 134148204101724) (lf 3211591) (lf 3211591))) (node (node (lf 86322065875085) (lf 981877083783626776) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007486173319) (lf 945860936114782244) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727597867123) (lf 909808494763917332) (lf 68727597867123) (lf 68727597867123)) (lf 3506553))) (node (node (node (lf 1089541) (lf 927848736896958504) (lf 1089541) (lf 1089541)) (node (lf 128105521160329) (lf 1134999473396023336) (lf 128105521160329) (lf 128105521160329)) (node (lf 12618104422856248672326) (lf 134148203995204) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 114852675792889672658419772) (lf 12617973820) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1155085) (lf 116561319460936) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 102259413696564) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7047258181) (lf 846777894142705672) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 134152767569988) (lf 3408159) (lf 3408159))) (node (node (lf 116558702747794) (lf 94562832187408) (lf 116558702747794) (lf 116558702747794)) (node (lf 4094124077) (lf 105012488142856) (lf 4094124077) (lf 4094124077)) (node (lf 8389533805) (lf 909804097791148044) (lf 8389533805) (lf 8389533805)) (lf 3227987)) (node (node (lf 1269911) (lf 136347495333912) (lf 1269911) (lf 1269911)) (node (lf 981897982089117834) (lf 12819185706) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9298276040563618513108) (lf 11006410788) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 10938941456))) (node (node (node (lf 1105927) (lf 95668450787374) (lf 1105927) (lf 1105927)) (node (lf 102815948431499) (lf 8855392010868080934952) (lf 102815948431499) (lf 102815948431499)) (node (lf 67626072694811) (lf 127556167467100) (lf 67626072694811) (lf 67626072694811)) (node (lf 974959) (lf 13556596804) (lf 974959) (lf 974959))) (node (node (lf 1140973579) (lf 963886881576763476) (lf 1140973579) (lf 1140973579)) (node (lf 64325524299813) (lf 1135043453861691444) (lf 64325524299813) (lf 64325524299813)) (node (lf 7449927719) (lf 7748524298456525225992) (lf 7449927719) (lf 7449927719)) (node (lf 3162411) (lf 1044938474891575356) (lf 3162411) (lf 3162411))) (node (node (lf 18143619751945) (lf 1135009369000722448) (lf 18143619751945) (lf 18143619751945)) (node (lf 139100906021021) (lf 76972190040076) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911055) (lf 108861583835156) (lf 16040911055) (lf 16040911055)) (lf 3293533)) (node (node (lf 1351843) (lf 1135039055815114776) (lf 1351843) (lf 1351843)) (node (lf 1495254456089477132) (lf 778308) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16712130743) (lf 846766896073637924) (lf 16712130743) (lf 16712130743)) (lf 113262784528400))) (node (node (node (lf 13745036271623) (lf 4832264227) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926403915789) (lf 927836086473228332) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241869853) (lf 630578720796672008) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 134154512400466) (lf 3187075) (lf 3187075))) (node (node (lf 1224996691971784716) (lf 92361661284368) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135802102669463) (lf 1135023662652096584) (lf 135802102669463) (lf 135802102669463)) (node (lf 66528037642313) (lf 81373255860236) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522875) (lf 909835983628353606) (lf 3522875) (lf 3522875))) (node (node (lf 14698127515) (lf 774704900767711256) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 81370236354580) (lf 581699) (lf 581699)) (node (lf 7852679251) (lf 1098979474081218580) (lf 7852679251) (lf 7852679251)) (lf 3408241)) (node (node (lf 1368103) (lf 783712101901647900) (lf 1368103) (lf 1368103)) (node (lf 63228026216531) (lf 105015306715186) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130793) (lf 97867675353126) (lf 16712130793) (lf 16712130793)) (lf 95668450738200)))) (node (node (node (node (lf 1335429) (lf 963877533110681628) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 6420241649148895789096) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995510293) (lf 108864469516356) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250171) (lf 6936777505910978658346) (lf 16846250171) (lf 16846250171))) (node (node (lf 5033287691) (lf 1135007172595253302) (lf 5033287691) (lf 5033287691)) (node (lf 96218744414351) (lf 1116988373152989230) (lf 96218744414351) (lf 96218744414351)) (node (lf 1990887) (lf 103363220307976) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 97863783383090) (lf 3375385) (lf 3375385))) (node (node (lf 29139004497941) (lf 774711497837576208) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399648939) (lf 747672311309844488) (lf 103916399648939) (lf 103916399648939)) (node (lf 7449976939) (lf 846753700323491852) (lf 7449976939) (lf 7449976939)) (lf 3162443)) (node (node (lf 846763051944411276) (lf 94561490010136) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035945575395639430) (lf 1044940127917113380) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528305913909) (lf 81371108966420) (lf 66528305913909) (lf 66528305913909)) (lf 3375485))) (node (node (node (lf 4630585349) (lf 1134999476013858856) (lf 4630585349) (lf 4630585349)) (node (lf 8560118005452542083208) (lf 927833887450136616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14430134471) (lf 108864469827654) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792886373586534460) (lf 1507420) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1946296333) (lf 131948912115779) (lf 1946296333) (lf 1946296333)) (node (lf 837769598262853778) (lf 113254932742196) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7315693605) (lf 101164197314568) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 12348915804) (lf 3522847) (lf 3522847))) (node (node (lf 1237015) (lf 1116987273641295888) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 860280996711710732) (lf 68723570860085) (lf 68723570860085)) (node (lf 1957999) (lf 1098955282677858316) (lf 1957999) (lf 1957999)) (lf 3539285)) (node (node (lf 1564815) (lf 113254932742168) (lf 1564815) (lf 1564815)) (node (lf 6241738821) (lf 105014769516586) (lf 6241738821) (lf 6241738821)) (node (lf 1135041812513980628) (lf 11006607396) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 92369915805712))) (node (node (node (lf 4765048839) (lf 107214061240366) (lf 4765048839) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 8855401018067335692328) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410684874907) (lf 134153237332060) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056383) (lf 884804) (lf 2056383) (lf 2056383))) (node (node (lf 5301723147) (lf 1135023667417153620) (lf 5301723147) (lf 5301723147)) (node (lf 11363716796102272647188) (lf 954865381221662778) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16577798375) (lf 8560199052099731406856) (lf 16577798375) (lf 16577798375)) (node (lf 3457325) (lf 108858899480644) (lf 3457325) (lf 3457325))) (node (node (lf 1261025489527685128) (lf 119852807815184) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 138551150198940) (lf 1098983321835044876) (lf 138551150198940) (lf 138551150198940)) (node (lf 1974385) (lf 127553281785876) (lf 1974385) (lf 1974385)) (lf 3162467)) (node (node (lf 1351717) (lf 756690504137375772) (lf 1351717) (lf 1351717)) (node (lf 12322920488879339913230) (lf 14093639762) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577781943) (lf 90166128050212) (lf 16577781943) (lf 16577781943)) (lf 117660831105040))) (node (node (node (lf 22541666230281) (lf 116561319460916) (lf 22541666230281) (lf 22541666230281)) (node (lf 95119232770189) (lf 1135001672419278892) (lf 95119232770189) (lf 95119232770189)) (node (lf 68725718556701) (lf 81372987424776) (lf 68725718556701) (lf 68725718556701)) (node (lf 3285391) (lf 15570141288) (lf 3285391) (lf 3285391))) (node (node (lf 3422724115) (lf 102258473893904) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 1117024657037197384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 108807456308923179341512744) (lf 90169349013516) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440961) (lf 108858899660870) (lf 3440961) (lf 3440961))) (node (node (lf 14698373275) (lf 85766739034136) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 105013293318164) (lf 1663171) (lf 1663171)) (node (lf 7718199347) (lf 9002857866071852417044) (lf 7718199347) (lf 7718199347)) (lf 3506545)) (node (node (lf 88859811084653856798556166) (lf 954848888547082268) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438020455122562727954) (lf 12348809284) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712114361) (lf 111061815083046) (lf 16712114361) (lf 16712114361)) (lf 116561319460888)))) (node (node (node (node (lf 1335431) (lf 1135014318951071772) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 8855211866882985787432) (lf 92919941079177) (lf 92919941079177)) (node (lf 12544200348022960848916) (lf 115455096930372) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727732084845) (lf 12349489202) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10403029131) (lf 954870335869190202) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260774) (lf 1116988373153153070) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1925315) (lf 9127559176) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 103366441795644) (lf 3490073) (lf 3490073))) (node (node (lf 83418980840616371656237074) (lf 927833887449874448) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 138001260044443) (lf 860290892048072712) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040943787) (lf 909804095509397516) (lf 16040943787) (lf 16040943787)) (lf 3359055)) (node (node (lf 103364630315148) (lf 1135001672419213336) (lf 103364630315148) (lf 103364630315148)) (node (lf 57729259970569) (lf 1098983323445657636) (lf 57729259970569) (lf 57729259970569)) (node (lf 112434528969722038816768052) (lf 91270471270436) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3473789))) (node (node (node (lf 4630683653) (lf 837764099630121004) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 1080956277062434856) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430036119) (lf 111057050501194) (lf 14430036119) (lf 14430036119)) (node (lf 139105000128700) (lf 12617023548) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 95118293049477) (lf 138546787188803) (lf 95118293049477) (lf 95118293049477)) (node (lf 8929061901273685835922) (lf 138546787188788) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443580645) (lf 846751502910849032) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 103360267583548) (lf 3260709) (lf 3260709))) (node (node (lf 5838921751) (lf 4832264208) (lf 5838921751) (lf 5838921751)) (node (lf 8389107765) (lf 860290892316508172) (lf 8389107765) (lf 8389107765)) (node (lf 7449731119) (lf 7305649324896429572116) (lf 7449731119) (lf 7449731119)) (lf 3539287)) (node (node (lf 270365) (lf 136347495497752) (lf 270365) (lf 270365)) (node (lf 6241738765) (lf 105014769844266) (lf 6241738765) (lf 6241738765)) (node (lf 8121147479) (lf 828760198977306660) (lf 8121147479) (lf 8121147479)) (lf 10939170832))) (node (node (node (lf 13355786375) (lf 963865988708352046) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898341) (lf 9298239969427482083368) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410617757850) (lf 1099005865245966440) (lf 120410617757850) (lf 120410617757850)) (node (lf 137455464202430) (lf 127556637229126) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 13892706443) (lf 1135024766928781398) (lf 13892706443) (lf 13892706443)) (node (lf 65424633258007) (lf 9298113878533520130106) (lf 65424633258007) (lf 65424633258007)) (node (lf 16040911015) (lf 945830695786921992) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 1044950569250865220) (lf 3424565) (lf 3424565))) (node (node (lf 3959660571) (lf 954876376337989648) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 860280997248581652) (lf 1564855) (lf 1564855)) (node (lf 1657386792662171752) (lf 801722102096216084) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3178857)) (node (node (lf 88255274414894044026257412) (lf 9297915703657241051164) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16040714439) (lf 105015709941810) (lf 16040714439) (lf 16040714439)) (node (lf 13872528070710259515496) (lf 9002902910864219226148) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 136350381572112))) (node (node (node (lf 79791760605864921497911300) (lf 136347495333923) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103365704237220) (lf 954857684640268332) (lf 103365704237220) (lf 103365704237220)) (node (lf 778327) (lf 7748299118475156291592) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 1098979476094484530) (lf 3293449) (lf 3293449))) (node (node (lf 10134659219) (lf 117653515730960) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297257) (lf 8855401042256591503444) (lf 136901614297257) (lf 136901614297257)) (node (lf 136904835915945) (lf 91268860657676) (lf 136904835915945) (lf 136904835915945)) (node (lf 3547567) (lf 945866978596896842) (lf 3547567) (lf 3547567))) (node (node (lf 51129237020685) (lf 1080949679992307736) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 81371108990996) (lf 1630279) (lf 1630279)) (node (lf 16443662515) (lf 1044916484390289428) (lf 16443662515) (lf 16443662515)) (lf 3309941)) (node (node (lf 127005338443943) (lf 837755297430192156) (lf 127005338443943) (lf 127005338443943)) (node (lf 8043744303020015894674) (lf 115461540216914) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615731) (lf 11140956198) (lf 8389615731) (lf 8389615731)) (lf 131952334995480))))))
set_option maxRecDepth 524288 in
private def p23654 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc82106c1d1041908260e88208841f0744107425983a6096215bc1d5056d0aee0ea82ba880b0de420243ff86f20ffa103c1d1040d0e5e1ba839685f30d7c17c42bf83aa0afa15cc1d505710af60ea82bc84b7074c12d439586ea0e521c8c37507210e4e1ba839287630ddc1d843b386ee0eca201c37908053c661bb8f189f67074c7d94ffb89863e1a7b2c1d51ec93d061af8f408d371e2c34d46af8d5e06b27fcc03f06f93fde24b85b08d9b1e2c366473d8eaa1cf2371c78b0dc53fd62a485689fe709241904ff1840e0824008848b03d53fbe2cf8fed86fa1c243bf4feb81ee3f3a7f4c6930efd3f9e27184db0bf53f960ba81349fc7038406e802c86fb0db41be417d9aaa39140be8d0c9fc3183431f440186f210027efc1bf0662057c0c34edf8836104c76f4fdd830e1aae37f86aa9fb7059430383ed08a13f6630783229faf136c2874fd58a8a150c25347898f161e227e9c4db0a153f46329863a9f9f0db401f81210d2a0df2200c58908013f3672c8d5b082239ba200c10f08013f2e4df807712b50c961ae83249f93011c02e80829f8f138c26f865e855f07341574fc584e233da7e1c379020a10027e0c60f06493efe1bc84008cff1d4c33f4fbd86ea13641ca4fbb83a2136c1044fb981a60a52193c35d064d3ede1ae860f064d3ed60b6819c9f67149405682589f6319842ca863085470d8415141ed839e130c0f64faf895e13e2699c29f1a5f15442a684a69a4b072c04882469a3f347c6928d21077234ca692cd1f1a5e0edc6924fad873e12bc1be4fab839e087417c820e9a5f0ef468fcd2f1a5a0f0c68f4fa9809a04aa7d3cdf5042e39527d2c35d0af615fc1914fa3839e09ec7cc47098ea61c227d0c4c30b613e7e07c803d05a6104c7978f9d8d220482349c7530d253e6e02581e49f33012c0f64f978bee0c1a34ac70b0de21a52639c3c3078a31ca7cac495092e186a78fc4e51e3d3e4e08e81869f2314ec06982928edf1e643cd876e9f1f19941b34f8d817a000c030802c9ea712cc01a8f529f171b3c35c4f89849609341d946dd8f261b727c3c1cf009a07aa7c2cf85097612dc7754f859bb612cc6ee467d8cfa1c0a15ac02d1e4e0ad417c40cb8096032a7c1c0a3075d3e060b7816b075d3dfe0a1802d02d206e236cc7a70db11a963cd86a48aab182c30484a683d314742aa40cb839e07a2063c0c70026032a105c1d104153df605183b09e3f074478f4f7b8a420ec41d680250c22129a7bcc1a901dd3dde30686409eeb05842294f738a76158a7b8c0a307653dbe30883fb08c13db6303816506253dae1ae86171ed3150c32f4f6786ba186432f4f658b12043c15d4f638af2129c2e585b49ec30b2c20d80f702453d7e25881dc9ebb134c02b83889eb7084c7acc1db1eaf01fc7aac6bb0cfb1e5433e4f53838e0b3c13681de9ea3071c35c87010ebe07741be859709f13d3e307865e9e9b1ce43d386969e9708640ed4f49800e1c027a3c625083216827a2c18f03711d9e3c187669e87189c2d046778cee1df42d04f418bb2052417c4f3f8aae0fa279dc5870c320af2799c41301f2048a797c4bb05a6077a795c1230d231afc3b586908bd317a432f4da7827a16fc0ab85e518cf1a7c3aa878e949310a40464a218a920a8a387c13b0b820b942f286e10f4e1e1209ac60d08c104be26081e6811b04d400a812e81170234008808a8da31424363c5ef0cbd19ce1bb86728d8b01d409546738a4a02b41d842a18c2e0c8a03ac10101fe06e2000c001006e395a039c4f900633ccc362400181a601d403980d5019a00c40008a20853b0d84150402f8aa60f92004c2671b4d000e0c780bd037203fc0e880c3005a063c6334001853a00dc0198d4d039e00dc0178f2b04ba09dc5e68e0d00061b4433986c70e1e00040048df5149239340c780bd06ea01a40dc80ff00593cae01b802f018a028c38bce530d970ef4727467b8cf61b2a14ec717006e09dc79781ef05391c5e01b802f018a028c79484c11e561c361de8ee08cdf1e4c38b40078cde1c32000c007000213340fb4f338f261d7a38ec7750e391b3e3c986ce8007001c00185190489292601b802f000e000c6fa8f3304ba09ec13b8e571c1a146412286d10ce61c3c0048e4d14923cea79ec3bd1ca53cee0e781eb043a38c2524c4e500d238fc72b8bcd039e078c261820b1cb20a84313865507be18f452447318cee1cc2004c00900023ce626583868ec319cc3b04f2f806e3cbc0e7802f1caa37d411081ea9e6319cc3874031806e00c46854a21806e00d46d7429d979a0a747988a209e6f1e543634f3586c20a72799c02f01953cc672a822b1c613cbe2608e549e5b1e4c3624f2b89823b6a794c1cf03d91a263ba86888287050c0a3802c9e4f05140a0802c9e4b1834791c16f08c13c8606980f09e3f01a410647978dce1e9c3cb45b982060aea2d9c5b9091e16ca78ecd0104de384a78dccf71b7609a46d14f1982d605bc1d94d1b8362067268ccd191a360f147654d19878e0f0c68c4f1785ce0c120edc1c703b53c560e884970566083a73fcdad0592388273ece7d1cfe0b141678dbe9cff372c1608e7e9e2736ac1678e3c9cfb371473e82c91d4933b60308c6780ca06e2632c049026500e601c8c65006200d46764c65807231d401d8c64807300cc01c803d18cd3c46133826d1b45) (q (ReplayFast.packedGroup 6 0xef47244fb7837a000406a80b701de1a2437c9043159e1a0c38f901f0c9214dc29f9027152e0d0453a8249204606c47db504d82be0cc40c45043868a3e3a7e2cfc5016e410c54b8001037a0d04198834514ea2acc56782491f6e06c481185370aa62b0406a901f20973fbc07750438cd606f481990358d121be41b5503381a603ba812c249204619541934aab82be26be30283149107199443f40018002251243fc3690c6603463b486f480030714000903507ce2b0406a80d10c921994567835114ea02e407786830e3e0f541d0c3a3074a2b24155c60d202d034600083e71582035481a832b04ea29d40688351159d09d60e280b9204d034619581c51f1e00041f38ac1157a1bec34580d5038a40cc0784001928a2b2c81a83a104220cac441887f135e0d3c1a88ab314ea19ac0e285310172402c82190270df61bcc37a86f9152e03340d480d1019e035434586e70daa1dac56080f304e609d42b0855f0aa6000411e87530c9a0a9435c831303f619b41558aaa935f26bc8129035038a0cac565900b0dee1bec3458acf0a5e1be43b586630ac214e456086f50ed21934319846d159205bc29d8a9706c203940dc89af026e1a6c07980af0332044c0a8504980f203c280fc60f07aa0e8c1d2901f15911a1e34d8686a08f0774822c6c30e15410e069823f01de3e4436c8682a06b40d44a250418c0e0e942295035a06a41044fd81bf065602dc80dd01b01dd410606a83e7158109361268526a07f1a9437a8366a07b0d9c81dcff302ad40e679382faa06f036c1eb503595960cac4a289fb1f8b403437d868b037e3f1455e903380f226ba818c61908c940be09f8434a00f14e4803502d81aa0f5c1ce8562a057034c81350298092030a813c369201203ba812c0791579408629d9020a047092414e5021a01a40042b0501f82ee118a3d1c6a50d5d1aae31986ab0f45407612d82809ef33de40c443a187420cac51683e7128a2af4560807b038a0354078901b8d121be41b15019827a055a80bc16f08c5405629c83d4a02713941cb501182c211c43018452a01f14e4560477782ee186423147718232061a38ac6a10e950e865658a2d06562af427983a10e2a27ec1a88a750a62157c3bc86fd201607144a24715945a2b2c55e84f3065619ac80686f30df21b9c3b5855f1ee6158c2988a970c9a14dc29c8a7515820d340728ab302be0c542b2c23d0539157e2b286490abd0e8655e8a2d159613cc567852f0cc615943bb868b0ee21c5473989af00fa0e844a283c5038203ca806c1bf201719ac1b450098d161bea803c0d507a9401625f850ea0071dac2b150018dfa1de27ffc0471ef53fce34f86fa8d1b1a340784fef8e3e1a0a7edc54905393f662a9829c9f8b02dc0794fad8a7e0a527d5c4d90a1d3e7e13d8f9a8e631cc43834f8d842e36e2359c7090d653e260268f7b898207aa7bac13d02a53da671d8e31078e341a7b0c05900b606e2007c00f0d653d7e0d687589eb703bc2b0868d8d1a1de27a8c4b91fdd3d1e06a80f09e73103c6a64f2f8a920a7a790c10f0b120af2699c0491f191eb625c8f508f573eac10542b586be0ad23d4c3611a651e9e01a8f5a8f4b12cc7a3479b86ba3fca3ccc47d1fb51e5601b8fac8f27182c7b4478b84da3f123c1c1c71f3d1df61bb8f888eeb11f47ba477386de3ce23aac03d1e5d1d4e0e38f5e8e930ddc7bd43a9807e3d820ecc1c703b1091e0e58246848b072c122437186e20ea237fc1c51e410e0e1b7838287130dbc1c441f9839207e20fbc1c903ed07760e381dc83bf071c0ef42b1839a0ac21fac37307e90e161b78384870f0dbc1c3438b86de0e2a1f8c37307e10fe61b983f887e70dcc1f9445388fa114a1eac48107a91ab637f86ac8dfb1bfc37e46ef8dfe1bba372c6ff0dc91a8637f86a08d1b1bfc34641ad8eaa06b2354c7550d511c9e3aa87268de31d543a4468b8eaa1a2a34fc7550d3d1b0e37886c28d031bc4340400f8ea6003a3a7c7530e9d1dae3ba87728e4b1dd439246d78eea1b5a399c78b0e651b7e3c586de8e771e2c39d47158f161c523b4c79b0f311d0e3cd87428e371e6c38d46e98f361ba236ac79b0da91d5e3d387568cf31e9c33c47418f4e1d0239cc7a70e711c7e3d3871e8dcf1e9c37346e18f4e1b823aec76b0ef9059e3c181668e331e0c38c45418f2a150235bc7930d6d19b63c9866c8e571e4c39546518f5a19423adc7a90ca11d663d586508eaf1e9432845418ed21502244c75909111ade3ab84888d6b1d7424446b38eb612220d6c6b503591ac635981ac8d5b1adc0d646a38d6206b233cc6ad0359059e3518166801f19e400746758cea003a338c671001d19b6336800e88a311f4228442f88fe10ba219c47f086510c623f8430886b11fc21a43d389020f4a1ebc48107ad0fde1b983f69f930d747ec421f843e3f227fec6550c813f061ae8fc09f33073c7cc4f9b839e3e6a7c0c3771f013e0e1bb8f829ee30ddc7b84f3b83aa3cea097c1cf025d3df61bb8f7c9ebb0dbc7ae4a2186c22882150c35d05410a7e1b0829e854b0d8415241eb839e07aa0f2c1cf03c9079e0e781e684a7074c129425783a6095a12ac1d304a90ed61bb83b4875f0ddc1d743ad86ee0eb22dcc1d50b710bde1af82f685f70d7c17d42fd86be0bf21fec37907f90ca61ae832886470d74191432186ba) (ReplayFast.packedGroup 6 0x3106265839d06be1d7c27c85dd060a30125cfc4cb06de07341ae835f06c22e7c61d8c4107762d4c86580a104ba096c0ed8515092a127435c820f000e1adc00e83890aee10b47df8c4898770d741b08bd38a4a02b412d4b9f878e0ee45cf80a1015a2d225cfc35d06c2096c2928bd28eb30d741b08c2d18762c345cf8c6106da01041cf857317820f1c1dc8b57188a028c8614573899601540e6851904c6076c35c86c10d76001c35b867f0ec21dcc1c485770aea15cc04084f709f214e484686670e7a1d62877c4cb06de001c35b87730a3614641e883b11881413682684f8a1db1a4c09150eb843a3e1a874c5dd060a2f7a873c66d0d720772872c4950761438e24b82bea1c303e42b783f4a1bf14547be4f559eaa076a338cf310ce143761af836121b71394034820ea1b3021486bc01b018543561ec86728707132c1c150d38afa16ba868c6610e1d433e1ae835f021e162415f50cd8ece14d2865c35d06c242e27f4cfe90b3d43260ca8352a18f3e8c261863a975715fc15c4ba586622ad25d0cbab17420f0c5d250c5804604c2861c52504b5430625f85b4a17f0d7c85ec5f7060942ee4f9833313f942e60508252a16f177418250b5873a132c02a8388a16700f4090869103b942c61cc84cb1f5d42be21b90ad89b20e5a855c105026142a60ef859f214f1d7435f50a586ba0d7c15c82b7091e00540f550a3808e130c0f550a186be0d8402e8206a13f18143ab509d867e0ccc55746e18dc21bca84dc66b204f07148135045a08a076a84cc1d303a20a7a84bc5070ad1160e2c385828c671814319424b805a3f8c12541d9807a076284ac0b7037a0622829c0db20a5424e32c8568a12316fc09e843482bb05dc30c8460816702cc0ae8188a11f057c302831285cb171c09f82e4a11b04f42df84329cbf397c1cd8e548d570ce4355508b992a38e410c8daaa1131794327855aa10f04ec2e082e4a10b13bc530508382921102086c5bf0bc10426086810903714206298852f152141fe0e1907d867e3e3a83dc35d02da06e23bec16d064d1b5e03c877c8d633c5435846d39b5a34241308e0a852714ec197823f04e61b4c36b86d90df20a4c0d2900a9f8308fc19782730da61b5c36c86f9052619241b44f9382da3f027c8c1c51f2219ac36c86f306d51b6e0b0846b1f25144e30386da8a23144424585129ef306f434586a91ef11a1634280eea0f3014c0fc507787d241862a99060a0eb01e40ab5073822e06ec0c350718592329279dc2bd1e761624230506f808a0212836cf6101093db61548f6ca0d70aa4189506982060ada833c405085541967f182a2a0c70de41bb845ea0c3039415146db847e3e4436d831482f71a240bd80eaa0bf166408e8d98a0bb01b407846db8dd21b6a355c15f0c0a1aac0c446a38d361a8a82dc0490181092e125829ca09b1d84244504b84923f660728fd8843701ec279821aa07701b40f784e90471407e32b86409f6b199468dd03b06d5327603a8130959f01147b0802c95971a6c564c6f706d52b060b7819c957b040c0984ab3891a12742da4a978986079a53ad04b07a928b61b4818913f71aa437d49af81aa03ba4a2d04506f92216260850e910319ac1b5479b82be1e6a0b5c16902d600b23cdc339135d1df609d81568edb15f47e146b185e20aea342c6890d610e860b481270335000e3298640800325140e28685000629d400083e7158202e406a80ef0d061a2438f86f90aca2b3c1d083d50c920daa2b2c665068609d2000c00314ea00043428945038a2b2c3b6866b209a1df42988d1b0f362b3c2b2832f156605b47e0860f0336040c31f8049085204c22b2c1c506d2409c37a80d50daa2b0413985530ac91e6e1a18e488efb0004684832f1f6a2aca001c0010d0a25140e288851102000c1f38abd158203543be80af017e03bc341871f20b62a5c3cd8ab313f62b3c80f8f77145a2b247c1807b074a022c64e49fb8cca0ccc813479b82da1e6c4fd819b02063f8a82dc0010a7e41541ea8ac9074605bc22f819b201f041421381308efb000c1f38685000206743be8f811a3d1df60ce8f81077d000e3428945038a2b2c3b6877d20b625148078acf038a00043208f770caa182c5648f710006033407280ef15821a0c29c83a5040b1c7c1ea4003817a02fc1b08001110a22041518003033605a401681fd040a01a418183e515820e9471a505b8efa343468583c31a21403e33581c5000214bc68d89fb15660ccc7244d1b819a03948078f5a8efb25140e2876d00021a140578d1b033a05bc1df8f810efa3f6282cc60f0c81415e11f8e0a8ba3174432f5055874a414e29f83d48b07160c32f50518a7e0a4a827c04d1e5140963b086ba93f705b4812476d928a2a5c0698acb0cd61db453a904d01de27ec815868304ce1b647c8504d817225123b6cacb152e19ac4a280d30eda408e81a80ee9f8b017c042476d8d0a2a5c00080af0eda2b3c0ce8fb502d63f121dfd023078a0efc72750239ca60eec7324fc585061904291825a8edb2b2c000866b0a76251429785611f8a1db230bc617064d3f1636c8f91047a0a0a4fdc0d30a763d6a342c9fb128a3f1456583e70d0a2b0280fcff50a0613f42aa86409f6f1a9437a8f8e8d0b251406a800113f602dc0de80ef0d061a14344871f0d4a1be47db8ab3066241341b4864907aa))) (q (ReplayFast.packedGroup 6 0x17dc59c8b4a96932ef461d8b4b188a2fec246849d167b17dc2da4b39891a16d2592c5f70b652c7e5af8c3b16e60ee45be4b0f85820c2c1ae837b155d1ace33485e106d619ee37e879088a719a41b543a78cf61c2a04bc097170a0e9c867804f03920d741af836116e2114c5ed82b705724294011856b093a096c5878b75170231345e0836d08221464604822904562ccc3598c5e961f2dc45b0835d06be0adc15c848f093a0d84011825b0ad603d48528bdb08a60e9c8678bcd08362c3c7d18b1f17a92c3e1b6804f03922cf459b82290456146458786b316a12c7e20d836d009e072432b863d164a2fcc5d982290456146458f8c110d671e5426686b2964b106c01f835d05a2189c5c68ab50efe0cc4876452b84ee432a1d3c3a7097212cc61443a786ba0d7c5ba84b51756318204bc2a7012e12f425d8b24812f2f345b883a716722d8429585dd012e114c5a48c60812f433c169841b0082013c0e48b8f04ba025c3aa4b8f818e2f540bc856f1fd23cca295c52b17892c2600d80c48de3010c86c445386ba0d7c5d5409797aa2c242b7841301f20dcc02781c90d721b0435f872b0d261d741fa83f71e6604842cf85a10b7e04f4301847102c206ec33085e51b4e1e3c02986f1035a19b404b8452971b104c2b78f4296eb0a9c5924b7186ba0d7c834424383ea090c35b4b4b86ba0d845904b498786315a5a3c52f1eb50e9e1ae835f20d22e34867835d06be0e9c5ba8b35168e103c5a44b4786da013c266821506be2d1c588839f0f2a1c0c3b08faf0bba0c145b44b4997562e025a3c35d06be0adc00e8b29808602123bac0430082013c10a87530d821c241be83991f8a2dc21d3cb8d00820db402784cd042a433c0e48b930ea61ae436086bf0d261c243ae8b8f08361e541be8399168e0e9c5948c310e2b010c7e243a78e5603e42b78f3302421adc1fa83f70b4206ec09e83a70c0611bc3ba871502ad2d1e395804f03922d2c5878b4701f215bc02f86b707ea0fdc21683a707260f645a44b8f86ba0d7c5c78bab16ad2e3e020804f042a1d4c3608693171e2e6c1ae835f06c2028412d849d05712e6e867835d06be2eec5e080f9082215fc09182bf02f22e5e00a802301852e3e020804f042a1d4c02784cd06ba0d7c15c856b0afe2e3a5c9c35d06be0b4c15c857f17b92e3e1b6804f03921ae435b851918c12e36153835d06be2e348348b2505a62db25c6d0cf183a0dcc02784cd042a07241ae835f06c20adc83482b900462db42b5849d007a096c3a98bb70d721adc28c8c2897130f641f44b8384c62eba5accb3718762d22597c4cb09ed2c5602e906e961715f47df404f97422c2c027467d8be6142203fc03706fa19f403f4b0b86be0d847dd822517ea0d7c1b08fbb044a30041e18c04809f2e840278b0b16292c662128fbe8e2319dc3884b1583a20d7c1b08ff0961708745e2404f809e2c2c25884af17112c2e61284bd172d013e0278ba094eb04f4086875998ce054a340c42d089516461af83008ae7106c7f5452b86be0c121c4c0550101095624e85b084a7101c1be41b780220074098404f836e013c59782530ae62cbc1648bc284a72e241648be2809f2f340db90dd009e29d43ac825317362c2c020839904321a041be841518a5094e3ac83890ae20d741af83610a56084410c820704124284129801b092a146412d8b18809f06dc3ac836d21ba013c5c68be7186e071c02090cf0b2230c4108856f081e077435c86c10d7e1c243ae87950b42095429686b6809f0e645e190cf0b2208440278b9b1892010420787ad928a0772027c5910422433c1cc84cb06da0d741af83610a562e3c2b7840f009e083c24a8497057e008c081825b16b22e0c01f81cb0a321acc1be404f87320db41ae835f06c2013c00d801d00ba0afc58a849d0f2a096c3808b83039643ba2c8c35d06be0d841038209003a438a295c041038e0e64265836d03ba1eb436086bb0e121d841be90b109ee164429586b6836f06dc5e18b2f86ba0d7c1b08b2785720adc24b801d041d2c961ae835f185a2eac5f141b7836e1d646124b218142096a3accc5b0786313a0dbc1b70eb22c84850822317e91d663ac8b0b965e42841118c048eb30f0c5ec4253877201041b68255039a0d7424486b51e621b0c3ac821103b6097413182531f662ec41118b188eb343741af8361040e0824850804f003612545928b2707620e641e8877284ab43741af8361098e132c107805d1649094e32b835d0cba0d7c1b0825d04aa1254293820f0036094a12ac35d06c209741318255175d06de0db82190ed906de86e8759036e305c53acc3721ba0f0c61941b7836e1db65c4857397360e261e18b92836f132c1ce836f21ba19740db803507122c2c614876d0ae61aec5db8761187613dc1f28f3e8edb0d743a981db058e0b0412e8b6d18160d4c137819516851a06265839d06be1c0c3b084f90bba0c145e24389806a132c1ce805506de0e243ca87010e161c0c00386810d861d843b9808100fe076c27b84f90382035405c86670a6214e47ad4389806a0e7402a835d080e2e7c1c483c707721db43a981db058e0b0412e826316be2ecc8648b368edb132c1ce80550d721b0435d80070cfe1d843b9808100fe13dc0e080d50ab229d21c4c40709960e7402a8c41000e0e242168c53082e10245be876d1891) (q (ReplayFast.packedGroup 6 0x1fe63fc87fb094d2f7e0df81c5038623b2509ca1307860ee47624a139d7e0ef475e49819302046c509446b87da11ac6c84bd58a72035437d86f90d161c9c3b5902d01e12f062a584a6977f035429c83d6977b028412c4bbb8caa18ea5dbc571055d2ece1cc8ff897630654050827920b52eae07b82c71f9d2e862bf86a6973f15fc2d841dd807a3cac0ee4785821a1ce43c24b3d89862cf25cdc03f06fa1c0436e80f7055e421c7e74b93a14e07723d6c0410f592e3e0508256971b054c5c2cff306cd166e312859a9707165c5814b81804604ca3d3c0530f4d2df6081812a96ef12c47a54b758962076a5b9c4af073e086427c4b7182060af2091c4bd02452db613d8b688cef19dc38340d98afe0af206bc0d701b219b25b5c7890bc92da62618f9896cb036c82841ed809a07b2007c0f90ade003a5b0c3510c812d7e3358539038a2d665a9836a96af19ac1b24b53a0061be25a8c0d10c612d360818fa8969304141ff4b4385a6077259fc05f07252cee2df813d0cd20dac37b869b0e761e240ab8435073a179243fc6650c0621fa59bc3bf1a3d2cd60e881cf04652c7e03490129633042458c4b1185ce3c5415d41f780ae07da587cb0f05920b2c63a4b0f98f20b4c6454b0d86120d5a583c60d08b92aae29283b293e705bc232468185b20aea1c3c4cb073a01541c3459f8b3e177434049e18a3209a469246818ade03e434083f48f470b9c1064775899a41e235ac4cb073a13e2353c2e7057514b62978aea855b1764841424f891a122c1ec83950313006c1d841238082077a059c24f02e60c82047c76d012e023c2038189008212f405986a7055a2cec59a8b3f16920b1c07b81df0d821a4c091818116990ab629682ad05820b1c5b542ad979214b425e8041080e0d7c58f86b90d821cac3498b6101ee048c85e82ac8a5b12f40208b6517c20b3458f86c10d261e8c29646a7897a010420389e10d6a1a9c5f08bf1163e1afc3ae89f317c2101c1af83330ee927ce5f0835d03662aac0cd89f295572d943d1c18117d51dd687485a28d4f12f402084070d4e2e0460a80f7163e1b0434981230302315a353cb61179203dc2b884bd00821a9c58f46b593c212f40208b3b166a2cfc5a48b5701ee077c2b886a78d721b0435f86dd0d261d74348c2b107520ce42d040b381662f12296c407024603e42128be8855b101c2128bff180207d6237824281671db40c484bd0082023c203809701662cec59a80f7058e14b45ab81f50d220ab2296c2c7065612f4020804f16a614b40ef826307722d62059c76d0312023c04b80b289a319a41b382418cf61782059cb0f097a01041b68407009e072435a89e101662d945838b5f16fa2e0413185190ae2077c12086b90d7e1adc3ae84d1099e16842cf861f0c4604863ab87850bc902ce35a89e1161e0cac25e804106da101c02781c9166e03dc3538bc1161a318413181df0d721b043498123024205e40dd83c30eea014c0a6866d012a02643d180b28d4f2f6c587832b097a0104027852d1706077a296c57101ee0db40e486b90d821afc36e86930eba0ea42d0852d0d6e13343538aaa93c327845b282d317e11ad65a186b516fa0b1c5f746b596220b1c35a4b43897a010415686c10d262c440fa80f7166f1ad45f74b1196ee0f0c5be42ad86ba0d7c0ef81dd04ba08441aa85ab060507d6203835d06be048c0bc8b108313023c203876d012e0d741af8be316862db401e82c701ee2fd40fa8b0f176e0ab4614826303be1b04349812302f206246168b1186ae16ac1824189807a025c5f180f7058e2d0c5878bb704c6077c3608693024604840dd86bf0eba1ae436e832b0ae216843d2818883eb2f8c5b682c7007a302c0fa8b1f055b12dc61441f598162f8c5b680f7058e00f420386c10d26048c0c08c20811f023c5e641f3804603120cbc4bb0ae2077415786dd0d71023e0cb876d012e07d459a8b11012e2cec0f98b3701ee0b1c25e804106da013c1ae835f06c22aa45588a95055a07c40ee86b90d86023a0f9c0f7058e2c440f94b4b8cf21bca0f9c04f06ba0d7c1b08aa9156207cc54a4b11882e2d320facb1103e92cce25f857d0be616d2588cb1116ee10545c090bf16d12c461af84170836315c85e8c00945b06fc51641f583ea2c3c5df83c317792aae2b882af056216842cf82dd1556188c2f287890dd52c3e13c90ca8eeb1bc4599418985620c347db81888d4f15c407b86b90d821afc36e86930eba0abc15883a9024216842cf82dd061a06ec23c8661031217943c486a6848312f4020804f042a411c3ba41f3848207ca3bac4bd06da1e543ba8b1093c30b241638b8083e712f4020836d039207c40f990e683eb2f6c0fa83c316ed090e07e824283eb098c25e804106da1ad416381df03ea1ae235ac3c317d5090e2bb83f6832f065c5e441f5809e07241ae835f06c22aa45588a95055a090a0cbc76d012e06cc5878b3b032e0b045a481f4811f013c0e4835d06c2023a0fac28713c1023e0fa81f30d6a19b428a808f04b527861ae8a6b066227825a4c26d16a52c3e3b68097161e2f3259cc00d05612c7e0ef825d04be432c5d74b0f86ba2c3c59c8b6505822ac41858b1e96730d740d982cd15620cc40cd89f6961f0d7c5878b6508362fc485e8bde961f2c3c58f84110836105c5a483b918c230146248bbf0afa) (ReplayFast.packedGroup 6 0x3c44709825f1b7545367058e4904c636b25a9c66b16a6403233dc6690cf60daa8a5c65d02120ffa149c531052545262778562832f03dc0cb51478cd61582895c34106c53ce679c8d529a570e6c695455d8cd61572881d001201510be2df842e9b8719ac6e1507d815e09f22c5c1050b1530261a88f768ddf451c83e42418482440a372c3e307d1147e32e851f04b644ac05281b8834f170415486510dca1bbc60481a7062519ee33d85e2a28f19ec78a479b810a08d20fcc1d3039e09f202bc05703f11dc623b87708f2f1e5c3cd51458086030a0c6c1170319450e35286f520fd43e683c90f91fa9243e1998345121d45062ca8661038a41f4086c67b021943268648f14a27f028413f513d82da0d2c192512da25a00b289dcb9721ed44e60878402a26f444c2204feb80ae3faa89ac38d00d535860dd81171ac13d560df913481033d540405135867a2daa899c017004a030a86bc01121ad44c65cb82bca25f0e64597512d8cba3ffe0838ffe96c319545b0512b81524492894c66906cd0b8609d82e0a24f16d431d49c98afe0aea4c0c9c913012dae3348b6a9eb300d47ac51258a3e096a877c4bf21dd448e26e8390a243007c00d801104023c9c0355041a22e08d24e4d041023a2722568c13d02762b420a2c1450569280e196833d067e280a88fc13d21b913160f184c4a23b074c0e78280a23719a43358af6831b0cf488189fb031944660df833d220627ec0c251178cba19548884f0d8a3a0ec277acee51e1a0e6477c4ce389de338c77a839b1dc1445604f809d0371444e0318394a02716fc1c09013086944467e3820ea21f135426f8238a21b14747be47978f2e18ca885c13705f9442639e86faa20f04645144ddf827a377a795c13b0b823caa36dc33d0db5441639386faa20706fc19e8366a203045c00050ff838619a483e8473067e43f437a864b0ed23ec23a1c481184a181c3a14759827617043ac4e7d8b6239f287ed07f0b2a090287dc06d02a11e3633385950a5e1e342ef50f98caa169c31d50f7809204aa87ac1d103aa0bda879c51f171d43c632a863c8e871d0c3ad50ef89aa14227abc0351eae2dda5e0c54f178143b633085930bc1032600c802701910fee1fd8f2298cf319c3fd50e98656190286ec1c321b9439e2778d1ea1c707ec17f8fcea1bb045c19e8b8c8fdb07541bc8589094d179e3f587ed094d178e2f386470bc543662df85e4a19f164c31850cd81ce06e2864c64b1f61430e57d8aef0b2e2afa858c11b13b127b608d811913d9429e09e8dc2a14b166400046af8dd21aba850c1ef0465423e1a18f8ea08f1e243b49046a10f11cc2cc8636a08f165482350838dc60b8a1e7c47306f60f3a83cc5ad17751d663ac85e08d0f1a1c0aa505f816e278a82dc023003a039a82ac14905f9414609f843293f3415482889f8a0ab045c08c8ac4a0a3046c5084b8394ea248a3a0c7411705411e317864b0bc1410e2218a50a083045c4c04f4d9e9a055a81ec11b14e534861bd84751a4134fe09e8d3ea06706bc17e502d9fe61fea69fc3810b7e10d23c3c7690f0d2f9e5f38d3ea0570dec23a81191af9408611a81fb060a08ea809c1ab07ad400e03a814a8d471a8c0a94b858386045c19e8b8502a93ffe08581b89fe318ac3138eb89fd7134c1c54fe982ae319c2f04fcf82920bea77dc01d010933a66748ee707363bea7ddc34f0c813cfe86686bc83ef134c0fb4ebd82163cfa656c7430de92c3e2fc8ebc8e83075c5878c87058e32b20d0c7411849062e0c581a10319056601e81da82ab05640d1815481c30e540708f349bbf19a46e1c1c3207934fe6ef8d3f0596370a7dbc0a301893e66021906c9eb7016c2204f4f82ee0ca27a5c53315f1378e6458de31bb60edc6f24c8d80d2082a018c03109ed2e0e5878c8c8ceb16545c1416782ce19d27a1c067087e0e5a79fc31905793cae34d86e30f1230240a982cb0bc12fbe6bf8bef1b353c5633085950bc13b162e0813b1ebd34960248d249d7b17dc2624e918a5e2a126f0c3c107a9375604f81930191369e221839098b7004c62d4b6b86ce2dac37b4d8d870210d26b0c153034e061263ac19501191e3663a878c9a670e741cf8ed69a4b065409580230181347e2e085e4991731e46eb83bd1ba931e61dc83c31bc104862e0812098eb1dac2ad4c618bf21442535ca6b14fb0cfc1968a7c98bf02840624c5b8036021262bc1070575314e193877d02e60322535ca77066629aa627c043018931361ed8f7c9893017c1ca42b18ae203dc1584c45809a07925dbc0f7176d310619f8a7298770744699424ba132092a15ac4a30569166e259859a832f0b240cb46b180ca1ac236bc1c10dad30de3359020986707148154c3188ee417a5d9c4af176530b61ae8f4e9853036c82a4c2582ca4102608c1c520652fc61138c10828b05145f84b77806a2dda3bac2170ee9308619c908e983b06fc821479586da1e523aac1c70ea9305e1aa835b02da0ca2099c075026530560228130982312fc2f98fd69817135426b865e981317041714c058462130411c4c018142027414e4bff8cb219542c58fd497f71264248850897eb13741ca4bf380c606e25f8c20105f52fbe20a841b1b292fae114808a97d303dc0ee4be797ce0b241638d8c97cf35841698e9097c708b47ff4be18b060af23fdc1c302a5)))) (q (q (ReplayFast.packedGroup 6 0x1dc4cc50558bb24152716ce2d058e356a6eed1d51bb9417e82f892ea3e30f647c551ef95563f641d751ed814e0f741d751eb892e123c2844e8587b20e526bbc007070d358e6b182c7059a3a126b1cd770582358a151c1fb0545402680480ec9dd316fc774501d8026010c023901ca177280c85d51e9865a00028f3c497091e143a8f2c673166d478e203808d09bd2d1e3318b46a3c302ec51651b3867a00028c3c1490bb23d0417e81fb060d0afe18c82be834b382470f830b1c5d03ce02291b281db03b40d280f28bcb199c37b86f90f121dac8c385e48d5b04ec35651df8cca05842388a2ca3bb035484d4f3d87723cf2189c64b0625476e1658dbc80ff12bc1cf807ea3b305548c4c1c3159521d6439800110ea34fc43c45058386462227fc4ff0a0a129a801d0030371475e24d84930a1147560eb8a211d160b1c6c15081a1022a342998b048a17126c249850aa3a70d842a4865e98cf19a409e8c6721b147467ea8568a39f008c009812aa00b133427b41818be640120bfc17f19de06046844091839602443364b9389762e4c8ab50478cca3e3c37b90470de90fde07c84130ade0fda812c6cf04891ad6258821916ee409435a51cd82de066a2a8c0d30d0905d61b085510cbd05c60ba8170a36f010c8db51cb897e14228e4c4430b65471e31880d122513e7606883688757184425383ab08c507660ec803d01ee3e72192c1772062100419251c582ee0c9630c83248a5b14b4577417182e200b2232c60d08c940c60bb90308c23184430a84a6970312ec2058629059e455a28dc0131701026e240847d0136146c1b851c39ea630328e0c25d018d46fe0bc80c6a37b2e5c09651bb88360b4c08f51b988fa11fc2b783f0a36f028c0164383890211fc1c147318e6246d623e847f01f20fca8d9c105005946c600390b482c71b3c04c824702c619b28d7c627096614d28d6c5a50b522f028d5c35f0b9e197a555c0ad15553e2e0348f8a83e700540f951a9802e00940624d5f99da083a510ca2105a60b246af505f8172417a8d3c91b00f226128d2c9a900ee24fa7c5c4e50729077e7c581dea18701f403d88f49b8316545414a219a7a0b2c6e042598a92288412c829ea14b1254246850e95db430c8528ab90b2a2bb2854c4bb2151468e4eb807712ed46868d088d711d6165c44451a1a14a23542ca8876a14b164c852519f8ce603741d8458584f2031a2c0c5850b02197a06ec0dd0539096606e82589f5708ac097457b8bf23eaa2bcc57b0af2197a8cec5b1089216da8cdc223011546661128fd6a32f0714086c669021a0daa8cac4c30b6d464e3078328a323180c234862c9f5b036c7d6518f89de452432785e48b93172c2e484a6a31b0dac0d586f70d3641d236bc1c515961b5a81ac1c52069462e0e28077206b40d40785189827a16fc334836b0dee1a6c39d87890ff6423420985e0a0eb070483a4ff39fe622028c3c64f0ac5023e0cc80af011d46168c280010b322bea8c2c5970b262afa8c1c39122461386270865ea303302c2844d9b891a12746cd5127a2ee144256dd09d15b53b7e1cd8e589b37182c8934bef9b363b7c5f7517f89de28aa8bec1c51f1945be8b78a42a2f707141b44adb865a2b6a8a4c66722911e1e3c3862ea2f315f41fe51778462136c2844a7ba2ee29c41968a7aa2ef0cec1978ab09dd313bc2f24d9b9b363ba28bad17514da0cfc542517586760d0c55f5173892e444a26fc4df1ca639d420d8d54a2e3105c728516fa2de289a10ace39042a36aa8b7ca3b1482450448e516d9ca60e7c64f516b9ca639ac2088d54a2d30cfc3328b5120fd459e2d58642a2cb19542b451638caa04942b451619c6238dc1e18e3aa2bf2c8413f515b8a0213ec2aa412589fa140c2aa411f824a001408f5159844a3182743c0f901ee3a1a0c1c4d50cf905fe0bf81831a951ac620d8944820f041c35844b5897a12d2871c60d08c540de2e790e29f9f14fc81b43fb8c220fea7c9c5d91f9d32362728c8c989b14746264f5b869e3e4a719ce391c620e647194f1d80be3d6a5fac3df17e9085610a8df09e373c6c8ad8f1d04c2344267ac8db11c20fb4469426999ea09a2681c51d075933d6138826704da33d2134c26919f2098c681426984de09a27f6c017003e0222785c1571fe60d8a6cdcf0b0822366a7e6c4b9007e106c7f685a29e73456479c8fcc89bf137c6ad84151a99137e20c84171cb1082626f8208a28f451c4404e059c0a22028aecc951c72085c6f8515b9e36098c78e426984d209c46d25147a00215727c6ce05201531c671c8e31073e3252636cc6d073231c259dc1c31675381680091469bfb074c0e7827e928b048c25e8041128932466488cb89bcf08641098e04896b12d42578de699c312c425b84bd1dcd332e73d841b1ab1324610a8c90990f332c63d8c7f081e321a665cccb083610446704ccb9996104c6624ca18ae21682647cdfd1942323c6444dfd9bfa3e346cf4dfd8432084c6fe5159a2b23f326a8cd511aaa0edc6a651598826106c7284c8f8432085464751578ade16828aacdf1192a084c6d55153946a0cc44ed4e5f9cbe328464d83991931397e72f839d073e3932896c1d522593d4601f841b1ea144e62c49138a2a312d47c2514f9c6238cc1cd8c94a29b395c730839b1945384e709914c9e2338341318dae9c27) (q (ReplayFast.packedGroup 6 0x19a401080190dfa200c449c3e7010a2fec1b5920703861fca401c47704821bf4334920b10061fd40e1836a911f11dc334870d06ea0de43a587910f32212415684410b7617842c683051e0d212642488b090cf070c440484988ee09041bc837b10063b741f688c507ce33d45fd84ef1dc11f8623b824106ea0de43f047438a721d0a386c84910ce238412088d108ee0ddc5fd88b306f613bc3868eda90cf238412088d108ee2fec459837b09de3b9a424c24111a2009c00c886710921f6406288b301720dec685486784822344013801906ee2cdc0618351118d206e1f690508fc316fc2e0888e8eb316d431e447788ee0f9c465824111aa22ec3ac90631006238a3acc24111aa22ec3f080270032206c06180b71a4111de12088d50946124445d8bfb10ce16bc475875911c6418c40d8477005600641ba8ef5025a3652433d20d0eb2238a401c37708ce0e941bd8ed88eb32fec45d824111aa008400c8467089b021490342418eb20904449860f21d1090612088030fc2070422688cb1fd2219c1f388e71176402c03c86fb0d161bfa226c2410fc2200c3ac920d11c6008400c837506ee110c46e88bb010a01e41c0844d1999224e12091e9114d1f962f085e30b82224a120c2410eb2483425180210922127c24c801906ee110c46c88b10ff21f941f387d7010a231403c83a519aa330c1e18cd88fcb127c24c82410922128c22187f91162236c27787e5112b008443ac01901091f963ac844311622fec90683770fae337403c8cd68e231dec8ab469f895a1c443b9424184821fc409e842d10e61a7c83a87c08d3f21cc34b869d0d3e1ce43b5878f10ea0f9c43e8667231d090612088950eb2128c248849f09321f942f383510fe648343fe837506ee2d843218429033606c41f287f507020e947688eed07863bba3f2c019004e0ddc12e80c5166d090644a802b00320de409587e5085616342df86690481225609e85bf0cd2070c44a8ac90d361e240a982d10bc122560e1866906f20d9c5c686f702261e242f0858d08551ed60dd81c10f6921e61ba83790b7e22523acc75911d6201490784a3092216c41bc8669038610ac0898acb0ff5203e7048dab04c638ea3acc879094612442d8922310f2128c24885b10cc21d642df914121fa1ec23acc4a30922127c24c875908861fe23acc33f0b2a19841bc90fd244a070c325880f238e418c215811308da1d6243cc7f10002198425184910b62110c43988791f5a1a5c34f87390f1e21d477483e710f93eb61bc842b0886044c7d68878a447200c83f86f70d36488a912c02b00320de40bc812b0855488e1bc842b0886044c46e8fad827a1fea671c1ef1f59334634180ea999f1fd409e88c4889b0dd41bc8cd1089a333a66ec4a30922127c24c837506f21fe446e87d711b6236403c84ef19ba338a064c0c9166d22361ba8379111a0ab44624ed3873a0e7c769520f86ea0de409e813b241d22562e0920e91272254277888a901f0dd41bc85bf0b82203a3acc37506f229d43ac88d9055a224a841d0830dd5488629c8f8ca43f38c471ace35077238ea90ec6652069486e1c08fcea43319ac2b15143868a450c83952178c0619943184a2d816a28b290ac5cf05ed428e0b6832087f311fc23e83f88f2f428c3cb482f90620e044175213897a076a3e7c66b0f9e1ec429c81c316b1015e2698056a423194c31e520f91320ab446f446586ee0de4232481786ee0de444d90311165203e40782ad102d48361bb8379160d336e40a8cdb102533762268cdc9fd3154c1ba837701ca0f92783c3791d563ad42078eb89de306bc0cd4d9586f2365476e84131af936561ba83791b2a0e6477884111b0d365678384111b2938761ba83770a8e0f92004ce1d0012379270ec25f04da387266dc7e5004200643da808519b53b5e901802b0042006446387b5102602143f2812d19b701e463f8cc5198e10446404cc5881a102463d4c7f86f231fc66d84171989231e0108019010a418c1f3837506ee482c1bd920d0fb2231c90792090c86000c2c68fe911b20e0476883bd1dad3fa60e2837506f2111c15684410ffa238c449813700f219a42e08fe8a41f331c03c87fca41b0dec1bb8467198e3b641d287cf00f21fd2905c02b00320ddc1bc88ab1166119c1d28eff1db210440988d8ea0c705bc831520786f6481a904c47308ce2392903c375240b3b846638ed5873a3b52901c81523ff47fc900c377166d47fe5d287d323fe42ec3fb51ff82b607140d8885d02de234423e80af0d0921761ba837701a6035442e50bb86ea0de409d813d111d00be072802e911f223c15688ce90bb230c017885c974b00ac00c81310335280e5dd856889f7122c24b84fb23a110c609e869b0e761fec20684308f2f42ec5018ba488ab197c22a91fc86730ce43cb51fd8b02100a8fdcf1b104137761998632944328846ee51f981b20bf2866d1152199411625e9044a3ef27e44bf811d135940be8308f0d23ed095624682549e9b171c09e8f4d205d47de339829e9bb315f420144b599c212d46ed84ab1bb147d62d285a9094d4116020904506f944fe8308672a1470d1485d4b398452428a28dc0bd0a350c2e89f8286848f0c2c59c82468f5b12f43d651f3810a011c119478b8f1636ec1358d10a3ab47548f9891700fa23c28f9c07b00f2260a8eaca1b125e) (ReplayFast.packedGroup 6 0x5ee043866b005621cc3e0885101a61fc403c903482a7070c7f987fa81d712e41be402b912a009c224844701d6418c0a98019005604c4013837911621fcc45788b302360fb46b48d7b1b2217dc20a8d9282a700640158131010e054c0bd90bb23fe1f4c19580791b8505ee08d817b034201e43eb83ed0fb106866628c8082f70dd41bc8c7f1b0a0e6c6bd4153804e128c248849f09320dd41bc87f70ff21ff41f685ff18fe17e42fb8ed317dd03ae00c8027089200ac09884470946124424f849906f203ac1bb81530fee1fe408e846b0ffa48342db8c311009054e01384470f6a045c81588cf21761f4c23f815300f2068434e8c8102f61a8a1bbc027089203ac00c802b0262111c1bc88b10fe622bc09e87b5022e11ac0a988b3102e1a649068451066a1a943b888c0834f19ac36b4089873a3a9a043c1a7004200640428089010e1f7403c887d004e00ac224813111a631fc662811b1901021e0108875010e009c283808906ea397a0d3c089010e009c44a88010a0e11243fb81a7240d02263f98089111604ec439802703860ddc460833f0cca2e3408d8449115d0dde0e186a111561204044888b027622e41bb88570c5a21cc251802b057611944098f5b0b8e0cb444d46a19172021c0138547212d18b606680db1c3a22aa232c1170d46056c0b084651165171e43980891116128c01582bb06f23d6c792889b116605943578f6c86ef22e4013853f010f0ddc3168021004e00641ba87cb010e171a1bbc62d00420224013801906ea021c1bb888b0b8f1c9464a437780320084043862d01120ddc64a80270bee00640108087004e00ac1bc81c5088e11243f988b1115e2b440ab85c7190e1a5c096873920c6206c45943778032008404386a101121264106874106ee009a3a0c0190042021c1ba914e8d4318b40448835104a1ee441680270fd2070422383e7106220bc7a64377892200642fc81eb191d0226013837705fe0224316c6a10fd218b43f94089804e0ddc17f8019004202243a1802706ee0bfc248801903d617dc2fc882d191e0b9c224802b00320de40988c870e8221da3a1c02706ee0dd417f801900420224392c5f91cbd1a8635087cb00ee20b2350c07d00f21ee2316c07b0f610dde1bb8e308c0f32cc1cc8cb88c030e6c1cf8eb286ef0ddc71a45ff86ea0de47588ea9073632d22cbc5c71035069e3fb81a708ce48343fe456581aa15922c9c4e91cbd14fe2838ff488ef141c2fd444d8a761132228c16502be22cc8318812889b07bc14a43bb8b9e0bea120c597232d0686066885c81d700ac00c812d19b5032630085ff0911009e01381a10482128c248845101d616d406440eb86ee0de476c840f1dfd03261bb8f02804f068407584770482128c248802700320ddc1bc8451019240c490690630b5e22a42c980c307750326228844d07ce068423b82410946124406485af0c0e164c29f460791ca0e9446640c981d611341f380c911460e9444e4451889a0684075824108ce11d40d38ed7241a228c1a7881887773b941dd8d34889b11440d0837906ee03ac452903111c2119c010801911722fec22641a7900611cc0d3881e88a306840758241094612443168451241a228c23385b50c0d114631681a101d611dc12084a3092216bc22888a88c5b0de41bb9031034209042518491019216bc904860786f239d4735840f1ca517867398f3d1cc911462c9852f1cf5032630780c90482128c248875881930ddc1a6834f0191068612080eb113e068446b860f09461244228834d0eb1114623b866904820de41bb80eb113e40c4468884308a220540b0846f068228b43e944518482068446b80eb113e05b41a78ba487a70584237834123c106862518491048218742d7837906ee03ac44f903111a211b48d0860681d709041bb874b03421a8440a906311a211b4228852f11a60f9c59b88c3015e30941d287d30e8e0354344871d0e4a0f4c1e681c501d60e6c457445183421a84120874b102a418c468846d0fc211dc330860508a24684316879d0f121782350c1a108e611dc2c984a30922090422885af0c0f0ddc781853f9dca0ee478741a188a20dd41bc81a1055a237c3a5881f08ee090446b81a70a7e23943cc83ed0e8a1cec84688048a7f11443a59063103d069e831920883431d2c228881f0482235c831920908a21d2c40f906311ca11dc1208607034e23340d0832b10f214fc76b88e88a7f199c3a141a788fa21e47f483e710d623a429f86670ca21a84402920f118241d43f141a188a21d2c40f906308a222643a5881f0482235c23b88e508ce239433481a110d6069c29fc53f0a7623341f388e8834f11f430381a7111106867f488cd03421bcc1b381c50fc5181e1bb83790bfa181c4f988e4900711e423a88d68e970cc40bc874b08a22c323a5c3770e1b284c7638ec3076e3b2a228d20d08a2009c00c817901864802228c70d04821144233874a8fcb035413a445188a209043a5c81524060d440138019018a4802228c4770cd21c340b28607004200641ba837910061d2c3c8888f184a1e64228813710920ab444986f70d3622341f3808517f61f9490384130ff61fca446c4770cd209041ba920b0fea22341bd81c302ae3b5468f489388ee19a4120889324161fd444681c321ce44a4464832b1dad224e23b866900420064449480388ee))) (q (q (ReplayFast.packedGroup 6 0x647b1455580321552357c0191e4d050e00c8142805b006401644a78032129a189c6f70de61b8c373831281bb19cc8f78d0301b91a968ed8da88d3b073c0e88c8f04223fb20bfc57102fd18de27885e48c6b070c78546318366197a310c6651bb9179e29d92188a270d148ef44a58c1a18ea0c1c4bf030512466f38c90861f19a488f4145894a05120bdc4a502f50c3602092128547152415142bf82160afa16fc1c511010b6e00c828903f23f8a0c6c1c3031905162e98144856b199487e428d84323d5a0efc57d163105ee2e982b4826f06fc36d408783f2074c146849120ae04dc1f381cf03a609fc0bd8087094200941d882ab051a210442383a51c8505960b28512826f073c0e9827f051a077c16f849103f207540e881d30f76212c069853b038a19ac8058e0b1be62f2c379830d061e19e416d8757026e1a7441e449183aa074c0bd8fc91bfa20fc14691a90921164e0ce8f19166d0a3614681d503a605ec7e48dfd107e0cec43643239a02097c67b430989d2009a146c1cf03a60cbc196827f107509a600f81cf03a2005c3cd423f8106323a0dec085046d021e04381d51016074c0bd8fc910220c8c0de826903f208fc6fe880684d307540e781d31c2e0c246d241bd8052005c09540879bfa021c0ea81d302f63f2401280170f7618dc35240878646009400b8593010e03042f38269037a20f409d87ea837b057c0fc8323037a034c0128017018202dc5a0828c8b270c8c0de81d503a605ec7e481f9004a074400b9055010e030431086310b2611fc5da88a1047e2112318c5e704d2211409e87ea84d306f40fc80d3039e074c05a82691f81179e0bd81d503a63f242f3462182f607540e98fc902be179e248883e8b2707e4069828c864707540e9817b1f92021c3184309858e35120bdc17b05bf073c0e98e1285bb1bec1b1428d96960d8a0bdc1d503a637f4426817b0c6a0d14190816d100d05ee0bd8dfd109a0b7416f84a5092620ec2d8828d1c950b7e0e781d105fe20f441d87eb02760cfc146907f0386077c16f8e4b0dee0b1c2fa869b21f608d216ecdfd109a19940bd81f903aa074459a84e90fd6070c18492150a0e20f4425853b110238bc8a38df1178e387c379862105ba1d5a184cdfd107612940ea81cf092639f216fc1cf1b590a360ea81cf1cfd07c60ea81d105fe48520efc1d51c4105ee0e781d304fe077c0bd84a50926128424d884d107e18d43328bcb06ca1bec37981f10386179a0efc17b03f207540e881d3106e209c0ef86650f6e37cc5e58e0b1c42034c0e28593051a0c3437d86f3035a427c09b82df0b760bf4411428b877a331a0f8c1f903aa07440e98df31c1638840f8828d05160c3441e909f035a16ec88541df906e0ccc413417b82f620dc357889703aa074c190816d103a07e40f881d11be60cf4443417b83aa074c190816d02f6077c19f880a83bf0d140bdc1f902f6077c0f88dfd104105ee0ea81d3064205b4357817b039e20f4448880d20fa477a0efc1d1039e0c240bd81d503a60c8c2fe832102da37b47018da104fe211c4038471037e477c0d0887f00760b2425d81df13c11abe0ea81d103a60c8c190865320651a96060849085b70c3c16d82dd1ebd1a8e0e881d31e5d1a868c983528d3b16ec17e469981aa40d231bc7c506621eca2aec55d20022d5a31ac333107d00860e2866b004118c63188807066220fa318c32f06822042316d055089517fe22483068b8f07149104593866645ea0fcc1f90933074483081d31e5e0fa20fcc1f9107212640fc91a88933073c0e98f1a8923073c0e986d283f307e413e446b8d4a1bd41b1427da26644720fcc1f904fa0f9c42c88551bfa0d44434884f08e6126442d86f70892110c39d88650fde34fc42f427d8922214c6fe832b06a221a442786050cca126437a87691f62164c31841f984fa07e42e3885308d620241a885ff109e0cb40ea81cf1d9a373c1648e808bff09f40fc846b10120d442ff885b10c61294014862d08863f8408990668c5b112422188650fde215442f84ef18cd17fe2338fe110c111ae427846b022e1fba235c1f90b8e11ac42945c783aa074c1a68fc888d7213c431866b02be446405b87bc83f309f443485c710120d1442784990df61bcc35486e70bfe21840bd885306ae30840fc8113059611aa2ffc16108e2450c3f741f9868a06fc0af8185015e07e22e3c86910c6213c24c852f0922214c30283330cd61bd43b4862f0b2a164e2cc88650892216a13ec27d093f1294249919c893341fc3f7449183aa074c1a590a284fb218c24f880904fa0d34429815f093219ac3f78491094702bc88e427d893e20240ea81d31f92214c0af8863093219ac0e7827d015e1fbc248c1bf092240fc0c2449f86a237f224cc1d503a60cac7e48853065a213a248c117109d0856285821482a3070403b815086270c4c171446b83aa073c6b18dd282f705dc0bd44658c6e191431a43d787021c7c39c83d70c9e3632228c437163d0de62918b8e86ef17ac32f4375814640a2194c41708223ad20d0c66516a20d920bfc2c9215105f60bf817c82f707540e986190651021e89981f880572f7c1b140278cd62d6200cc02b003221ca010cbd5110100660bd8fe9010e008400c8375010a009c2c987ce804f009c22380870cd6071444086f717aa1a6c66790750fe9) (ReplayFast.packedGroup 6 0x3c4472b45db89ae176a191cd4b05a6392a135cc891b620e6c6d742658da60c8c13582651b451e2e3c58dad1a1209bc724484f895e12ac72b484d807e34e2425c90900f2275a424c92900f22902423c5d305f920862bc882081971304065484599563a3c1cd8e88908727b44b8811d1341210625c84bd22a237a241fc4bf0c72460241ec4bf0af216c241dc0a307c920e66c5839b190917561ae865f1ed6175241bc6530a4e174a30cc6191e9d139e27384a6901b006c40648358b023efa419c9f923ee271a418c5791f4120be3f18396905b194c18d82f8904f372c6df82cb1a7520464088c6d073e34aa412c2d31d7108367e3820c90233474691839d18d5184e4088f0e8bab184c25345d18ba2175425348239d120b1c6c0480b8886202a410c5810855207e0258c5e903b109459e481b82123efa40cc4dd0729205e40b8d7f19060e6c6c44817902e0e7c1cc8c7c902f31ec1ce8d788baf361c6be839b1901174e2eb85d3094d2056290865e902700645dd45ed8bda197a408c41b08323b8a406c0230295202e0dc844b2006052c084842a901317c432f4807824a1902402c0a501cd200e32e8568900333a46998cc90732334a3ffc0bb017224423e0c7c1212d17ee2e785fa8ffb111458f47f98ca617ea3fbc41b05a61eb23facea505a6359221fc43f07251fce62d8c4e8fe3445406247e7820600b2315c6250c56392a352c7e70d491fa63f487f111ea047447647f18232046c48647e991fa250408b89128283036415c814105f511762aa863a876b18441da43bb8c22117217dc3bb05f6135c28447e785a638b2131cdb71c22098c73944bb897600f45a147df82ba2f4a3edc36f06e6396a3eac58305751f4622d83b58a420ed222cc4590c61118e30884628f9b0c7c12d47c5859a0b3c6ad47c38a7645223dfc4d91e851ede32f87e317e91c1e08785890d4d0abe20d803d01d61c1c3ae87010dba03dc2b887b707ea434415747bd873e08643d640f98ade03e23dbc4bd17551ebe25c8ff88ef70b2c5db469588360ea434a80ea8a6314c47488a808d630b4c35845318a623d2a230c3b1075e148423046c58cc2433a34ec1bf066240fc7ef4137837e0cf423581368beb063c36245c38fc60e521f7c3ef0b8610ca269c4d30d6d168635d8761165d128e25c84a28ae709dc7cd450b892e16d2251c2cb0ae5127e022812a8927136c28643f589760b2465043098046101213ec5f9060d09a60088b0884c307043de42478e861ee20c6c66508f202dc0c6423fa3e6022a10ac4c10f8907c62b884b30c4e14642d0877b0d9e1b7412340f981f210441fa4025897e17d45cf4017802e1efc00b802503e2085433583e710f5085641d81f901a6021c195827483e3005c0f88887010e0d4413e41f1804a07c41f3801710f6187400b87cc83e31efc00bc02507ce005a0dec3c91cad020e1698d5c80532ddc35c86bb003f3cb43b0877505b2128a00bc01f039e074400b8029010606f43db850b047d06f60de80290fb6020c3ef8667039e07440f8823500da0c14043832b03aa074482a87d5214e1eba0f8c08323ad06f601480830926126c0de8509166906f60e781d1042a1eda041c1bd093e00a400f81cf03a2005c0f887b7010617e464741f18bf200a4043832b0f5e07c43e1813b039e074411a806d0c6900a6130802904d1098601481bd060e127a014c1bd003e005c04281f9039e07443e8869d00521ffc3f3853b046a07141844029810e075401481cf03a6005c1308dbd1b520b2c69c812b032a33dc6db83c91b75098603c87e91c2a38b40958131032a101c6898261208a39623f4c07905920b4c7038d47025604c40ca84071a0a09848228e228fa307540e787d08d3b073c0e88c8f0bf21fa224fc1d5039e38f46d582c91c3d06f601283e7010e0cac0fc81cf03a606f434e88330f6e19ac619849f015e47ea34ec1bd0926126c286869c837b06f413447eb8bee08ca134c4930936142413441bd803e073c0e880170bee17cc0de47e9839e07448aa47d1991241c464947cd83f214ec043832b110e14bc8be47c98df61c9c1e09006894742dc27c449f83f2034c043832b093d12866ad8d47059234e224fc4a32135030605b909a804b127c01284a1002e09f406083b1166d127e043801f004a128424d87e906a2127c1d887eb0f9a1efc1ca87c90fa21fbe0ca8b368fa307540e78a2117ce0dec1c087d108861f523f5c1f901a6021c19581c5223a02bc80d47e9894200941d891a9166d023e0d9808e8fc7019c5f947e1816e3de23eec6630b2a18bc0688b568fb302d4813464982d6066212bc0ad0a4a095a102c0ef0c92081434147d78766148432047d381c600b23e7c1ab02ad1f2e05f80bd02851f161158f868f8319642fd47bd81aa04f403c83d719a11eee08d813d205a0d8a346c1c100f21a348a444e186a2067a26ec4dd09c1006600c91f489f7006427d47b980324192079c01901e513fe00c84fe8f6b00648db43ab80320eaa308c0190c211ece00c91d082e300640b847b18032458a0b5c01902d5049600c81248f5300648ad45c9803217223cdc01920711e6600c91ac8ee300648964759803243e23a5c01922411d1e00c8bc08e8b00645ff424b8032092a3a1c0191a5d1d0600c8ace8e7300647ea472580321ea2373c01918751b6e00c8f7e8daf)) (q (ReplayFast.packedGroup 6 0x5062bf8140855f0b2c157480d832620323ebc0a30fad1f7619f87dc81a30cfc068424b8496123c7e141299ca6355434a8e26805b04a4093802c880b066c0b4816f08092d265a48e00929f44fc12b46e783de013c37348919aee1c023fac7f51122372c1688d3a91bb23746e24133809a04ca162ce2f1c7a0b1470f49159c5e38f41688d48921f243c4a7833112291e161698c8885330bfc11a8299222d0a8610b8d40840f3c7c017820682e73af40cc410b8c2e0a840d8817305d601ac08544358b7e04f43c28434969335041698d9e84972d240b78b5083fb07f412547a3802a1a9c24b87a28c5b18b4182419183223d8228fc51f07c92fce00a8efa97df3c742254be785d60c6c32f4bd59caa41146dc4bcb86ba0ada3dac017172e1ed25e3ce631dbe3292475c8eb1a152f0611a8306820304043cb4bbda1b603867ec80e0893345b473840e189323e2c24580e08567110c83340b3856602ca5dbd13f17a52ed64ee80b712512eae16c8304974b394472c840b1ca52e7e7ec8aab005d2e368b5840d22e12df611a82ff21b52d6605e80bf00592c9e1738b2685870b0c4598da88203012487b8b7d02020c825abcaaf066227d24eac32d13a92d467e18b49092e118a24ccfd91f1612648b98f3485b7013487582da816702cc58c4b4b83f608d21d3c3a70ee90bf65a68fa901fe0bf25a0c20f05fe082a423c255108e0c122c5c23505fe357a16dc29f09323cd432c865505b6040c2c5429d85b60a723e9cb4102621abc08182fc84132be41a28a08840f3234103820900c20f9206fc0df0fa527fe19689fe9687111c1834b418026431259ac3330341161e83485b90b0e1df218ec1b9063a23622e3ca111226171c5074b198d5e0bf21fec43707f92c364fb846f15852c262f2886695b700743d14ad1a2124242567d08514bd2b2e23a847313bd2b264dc8a3900ee254a516c13b02a5289605b80ec8a4314847be4a2198e633241e48c6a9427289419889d293f729fc4a98aef0aca2b824f9c3d9011127b621490c08b870f842e148cf919e06024f0ce53193e0e6c72e49a187ce0e42408cdf500ae3932400c7e30372170c06f802c8c0f040c5f04601900220441e483c7240906261c88393092a0622044c0890c02181a3ffc7ff20bd201e00b880692e3049431d445588721152486c63906ed23d67f88ebb0c523ada46ace4b1c92189472248218a3a3dc20a3c14711a91116222882120cd23ae687839f18d120ee04e883a8e9302b43a448d581c644d2401c8d51005216e865885b177902267568089196123a6307835291cf346468b8ec307923afa2e8c127031e1f8c01643b58a4a02b41da85d091cb169c2d684a68f3702fc05e879a919344540614527919238c21fec58107f9094606180a304a2149a471cf3f03b523866588cbb078632da46fc3b71ccd23768228e9c905f136441740bb817602e448445a38aa60394152459d8b46120c2ce48db996e189465d47f58fea371246ccfff0579235e7898e2e91ab0cfc19e8a0c91a7427456d8abe91a32bbc1a28a0686330ba418c81b8919f18e460548cd832606e241bc659106d232e2458ff6914f229c69c48c9a08a36aa452c281114a0a1a463c51d075923166a684091aa522a66a788a91cc5230e6d58d4905a638f2460c0011182289c2788aba918313d48bf48bb8a3a0eca45ccd491c7a0b2c70f48b3859a22ca0dec8b91a1606f472948b991720f0c1e28d10917339cc1e38d0c862f3c6c18b878a91670b1c71048b19b5a411471f48af93722ae408b8a06902b36ac6a482c71c3d147628e88148c2b3c3430a48ab8a3a148440448a985a636c2453c2d11b791a963528db8914b09241ab48a3864636b224fc105093d228644082bc913f46ac18046a59aae0b4c73c44a18d4a1282441c64d110522661ec90e518911d2681788988c2b1d2432f45ed9e1a0ec41d786150bd9143624a848d0a1922760b688769137017c5fa4899955647145e948978d2a36a22e9c5d30f35225633286988fb3355c6dc82c71c511ee61a087d883e30b140f8422f845e09f234ac03f0d291c9684c87b88d471a8c3d8449989321c92439c58710e5207e13b881e90bf07bc42f41cb8a7638120b1c1cb02c5224e21290d28d6335247188dab0d6238f2448c2cd059e35ba447cdaf1cae09bc685488d9a9a36bc1638e22911739646d782d31a9922260af9072910f006c105488185020c5c143479ba1ea1e6a43ecee51df20e6c673487b869a096a43cc57f2329062e4fd818a8cbb19842ca85de8213197408448778152096a401c9f5068a2afa3e0c507166a200c84984fb0f821e4c00c45d18ba2197a352c1130d4921d60e1833f208d21ce18d82b890db02ac1d7486b837e0daa434c5792181219609e8d1a8d2f04f40ab83d70d2d218e7508dc5043232ba1b2c66906c91a86350835a90c30574200861890bf013c7e3485d89ba20ba406cf81166d1eee0e187ba81a3199431780d120fd05c60b8845e82170d7c357802d0372042c17e4771901a06e2282ca61132a294c2828a5a8b5f15e42d741098ee200b408487448c7b021c00c863c8c27105c3094031899a00c43ba485b8a46197a42cce2f1b5609b471d48578036081a21fc7e3087e06e242ac39f1945214e7238c97073e38fa428ce47192e085c6f942719a0e38ec1388e2e8da7) (ReplayFast.packedGroup 6 0x3ff43eb87f103620c7c02583e50296110c22482a50011052e0f9813101b24734320860908061f5c098819b02da052a004cd510e1a378c00482cd0d4d052e6a8870d171a29ea06cc3e903e6037c057801702620d3c0c9890d16da03647cc883f02960f6c1ef854b0a9e154c15588e51bb2397c149844b055a204a0a5c3e901be005c486883f03263e640f9834f01b22db431c82690262197c0b287f9101a101c21285ad1e4a20542c991ed119a052c17a82ef191e397c2934815815e005c01790b91cbe20dc1498813860a2052406c0df0c72197c3fc83e9002e243422547f987d2064c06f863902ca005c486844308720ab43e88f25060a3dc490f4165887a217206fc3e90262190c5dd8fd10c760cac1a8834f011e064c42d860d0c1207cc41082b317c247f479c80df07c223347a1848b1f46059206fc01707ca037c02581648fdf190c320850b098615523e8c495091a2acc22e425f89be225a004cde3195e002412f826d076e386a094cc91198604a23a5c3050e960c1a3c7c7d11042066239bc80d033113fe31d87230c16182427f408f8262195c863808e82cb12847ec8a7112822a545618ac502ca2ac221dc43b0371164e5558f7718120d3c7d9413182621cdc7bb86410fae182c2c94737832a06f2394cba5126227b231fc1950c850a5e5f98c14833b08cc04541318c7e487c1a881310bee190a098c3510e5206740248b61203e190c3208429156621a42bc860f036e04c459e906f00ea09fc1838b21052e08d2394c3510366063c5b08643085215e459e82868c7f18fc0d787ef033a190c2148bca8c7f2cdc0ca8bcb17d210a432b863e8e471fe431d47219f0621b40cc471b925a29b403d8a188d4f00044cb8a7314da298c0ab892c8d2f02e449f45af891e122c56d86a6824b12fc32f81250b5d1a3665482de889f1a5c4b7431183de0a420b3c13d20e904360e1810c82af034c29d868c81f7199c2df853b01a6070409e847f10ce3e4437b86fb0de61a6c39d81ad0eae055c8468099089e03ec188806f00e2059a34bc9e312161c6c4f3813d20ea1a6c37b82df13d201e40e183e713ca035434b471b8e36111c4f5471b93c6242c2f3c1c100f219a48c6903487af03547a383d70d0510be70286fb0d161c9c6f080ee8843440c2f343cda1de43c21dfd0ad19550eb62b385e910d10e962b4909322ca0f9c2178923074a24ac48e844312420dec2398e52874b474c48c891f002e1d6449083a520a630a41d1892521c6405c7bb842111de056c484832b0e6e06ec08c84751fb90e9648e80170eb224841bd8543123e1c8c39087330e3610841d6892508ce0e941df83cc8843247400b875912420dec31d858d123623bc08d8423084211d41f58f25121110be8499165002e1ca449483e723a615a448e891f12321e3c1c087591f9e2484391873b085e0fac1f689251fca3c345834729902624ac7fa89190ad2151c48f891d07023f3c39486fd19b1204e2b4854309f6005c4094cd9923641fc477478f92561e3c4948547123e14dc66c478f925216fc3c78f151235336639e87272026247266bc4d91d092fbe5f78084807700ec0ed4081806a0202158c2cb0561334e7148c93043236a25cfc1b101bd215e5cf8857076533466468ccb9996395a667ce59194a0e7c73c485590aa395a666cd13078e3962664c65f05da4442662c3c11c85330e79e83c31c9d1b16362864b21d9206e4f48475151110ee21d881a997718a43158e7a997339cc3138e74996732cc6a64aaf86b60d4c307863a8f9b17cc3e6429394da2a4c55d8293155d137655f852f15750e5e26e839696af2d5c4ffc33d13fd1f368f590c08a47087413b8f3481570f6c055445b87ca02ae055845b0c610a866ab82a118ed02a605486310a461f3265aceeb19d60e6c77e431f8c620c7c42d484190823e1264bceab065235aa474c63b11d2190a22dc45b0765142e245850a921b1e64486407f800647e43214053992e37cc0298e3f192e01fc7234cb39aae0e7c63b4caf84be09b470c489186760cf44f1480f97ea397a293c80f0a4d168e4488794854b2c7c15285a3224519de25c867699572c7c11b4ca989de1792273c65509cd32866f28d97058e3a5a648ce571cf638ac34a8d58991b395c3d68dba822339647068e2303e2395a06fc1b50222037a643cdef1bfe38040f88dea990b391473a8e731c4e07c47084c838baa181a640c195227531fe02581ea98fb085c73c4c739d0e0772636ccab078632a2145ccc90516330a160c2c11a8d31ae0fd90608f0b31dc3c28ca4912f128444b4c4999de344c1658d049877070c0e288fc86130c241d94bcb83e62d42459cd4b116636b23eacbcb0fa930c66aa8e27059639d2612cc251ca52fa602487f0912f225c6d78d4d17d2388a44bc7ad112e36f2612c7ad1b6d117e230845e926310542048e6e81b7034c06d8930984302740734405880a10aa0cbc1971cb104a60948e7497ff085c6fc4bfb98d2085c67f41979a9a388c0cb8dae912f1eb444b8d388b93103475440d18b2a03420bac0190b9205d25a8c04902611dc612d8877014a1dc253ec1270dcd27b6735840f1ce9201614b8804805312c401445f5836617d23dad0d70f69099e2f989ec83e3099c0f847e7867629f227dc49b09f51f4605587d083ab07543f3480b8892202a014c2170051))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc0dc81f1065e428c174838e8167014c02781b517d101d602981ed209e123c035819500ea3e6c60280b3009e063c67681950092428c1c7877d03aa0bc404e831c81670d743218b7102c901d6035818f009e0124836406b818e014e07f821100d609dc13d804f009202bc0968215043a08a40598101011a2af45a890ab026601d40668009164a1ca4642810b00a62c0c56283370c563922029cc3b0cd60dac37d868b01de014c4a0833f12c5042e54c8adf15ba253429d8c3b168d040605980ff025a08740f1827704f60b6c14f8ffd164902ce07f812d0452087410a82110166328c73b8dff10aa101c266884f1cae1e5400fc701003e1c0a059c12d042a02cc73883c31ca902ce0a280ff025a08a410a827704f6005c0598017060a44ec0278049017a17441c79167036502ce114821d042a078c13b827b009e012417f8101017a17440858e5f04a6327c64d83c301660442085c6af080e37ec14d810b1632321c0018846853712741fd83b3077a37da129c04f04f609dc08080bd0092174416c84ab080e08540e484cd0eea1b2479b87090f2a0444085856b0b121f6c05984890a32383a080c2fd00060402088c40704ee09ec0278049017a2c6432c800310620442059c37f04ee012410a827b05d62d34085857f0166190c469410b85d20bac5b8810b09ce1df20a2c27b03e104b60968049237a10a40a2412d828a10a409641f19c9239141e18e3e828b09ec717804903e22af40f8827b0c86040c07f804904a641a415e8797017a0512129c0ff03c609dc13d801700922d340c780bd0b0e29f430b85d283e309ec13b8e091c7638f470f862703e2101c099864302c904ce09983208367397c46940a98a9a02a2096c0bd031e013c024812c834b17cc2d940ff9ff609dc13d8c7f091e03fc2dc913b071e190c180835d02cb0b140d28ab481ff03fc0b2804f009244ec0c780bd14fa04b664e90ab025905960b280ff05b231fc2548f8901163fec13d8f9322ba06cc7178c951c7a38ec71c8df118e238c43138775006e1b24384921104a614120d9c79b05f9059607f8f891ff617ea07fc5ff060e173c63f848f091a122c7fd827704f6005c0278049157a02345a890ab0a3606dc3e9818f214603fc03a87ab0c863f6414d845f0c362022035d161042a424c0358017009244ec05e816514fa2c64224830482cb063c10a909322ca013c0248b51193a06dc07f8ff50cbe0f8c866406ba2c208548b2810304ee09ec00b804f00923ea455e818f017a161c373802d0ba21df432086af0e8201ac79d91ed1cbe234c386412da43e0f7423040978ca619640b2404f815e013c3b681b3025a14ac04b8bcd17922f745e18bd9175e2f6c20a81f0852f124c5e6404f978a0d7c182859103ae013c0f785f908920a5c11a449397b20f0c5ed41b3815e025c13d81b288071464149412d825a100c5b681cf085217cc3f785b2880704b42018b391789100e0968ffb009e07bc85f8238825b04b42c88bc4825b100c2f98429217e12fc02781ef0cb60124118812d17de00248694403a17e100a0d9d0cb03660654350412d80922fcc0964403a142013a1aec8f51d4a3a7c3128ea284df36dc686826f1ce501ce10b80730ee904ce1ae81b102da04ca0cecb2900ba06721edcbf31652319402d80591e890cbe3f383db14ee0cbc55a43db8c3a0d0c53543ad9c4635341658e58871f05b42c3832086c30d8485889d286c3045c883434f85d61f5218fc41b0f5d0886110849285eb12fc33e4227844e022a177c4b104322ddc1ce85a0855b12c42d08158855712c410c839d00aa0202151c2a31d150a961158f7a85473a6c1e18e9885071304115857a84b3016400885f51ec109362e188cc848f0d1419f89d282e7228c3e288a682d7370454241699cee328c2d18e6082cb197c1bb8ab30dad04c62148c1481bf402416f40a98c160932047cf710505005611591608013002400b8015011e17cc2d485a50f65023e004863b002a005c03fc7a922c9005603f83070012005431d80170f6101fe0988009002a18ec1f386571fa218343c7921e802b023c00480a904d201fc2258131002a005c1f3850b0fa20e547be82ab1bb20ab41829160811f002409883e70e6e067a03fc00901b20f9c09884251e4a1c84054801501be059459b90b9011e01fc182921e80ff00241f38131084a3c9439085ad002e1d640b288370cbe18e42aa8ef1040601fa054c00901be04c41a884e116c2066c32080030152459440384bf18fe09fa06fc009002e04c406f835109c202fc7fa819b0c86201c25f818123ce136c0b4824681bf04c4004854906c2037c2bc83e702ca052c0b5826916d2096410886a302e620642b48c01036243046278407084a11841518f3d1c9e0f0c73242a3a29a32346f18d51058e328474983b710450a4e25b88e284b3037c004854902ca15a425f90a51fae09620b5c00901be15241b08131033e066431c81b102d605ce8e9854906c215e41518569075a110c2ed416b919e15a200ac017002a00740f986488297052c0f982bc82cb183c7dd414b82e6067a06fc0090c761a8c06cc30722c1002600481bc80330a94017400987d2005c09880df011e0024604835116c202fc0cd86410fae06c40b5860b07ca0e3c1c6801911ca112a047c08f203d00261f4813101b24734778819b0006) (q (ReplayFast.packedGroup 6 0x49c60f403f8c621a8c01f8415081e195c5958c47024f41bc24f805b00b20d7a01fc6a3002e18c433a8c55165600fc5bc8053172a0ee461f80a306ea06540c78643181e14ac31382cf024e2b1a01fcc550c6200fc1dc8c3f014606cc44c825d186a196c6288227174e19f438986c30eaa2f8c5ca46758d461ad41e18b3107861b4433a8c5c8da3010c318803f0786196c7e28c388d6b1ad435146c987862dfa363c3c317391ad61e18b7f04b22cc2356d1c317151aae1cd83851e920c7a353cc3f0cbe30d2351c6770d2b2d541e18b4e81432cac1e18b308137028c050809a8d231d545c546718ce20f24611467d890211fc7f546778cee19c41e38c228cef0f24338c671185519d61178c068ce30f1462a409b9772026c60d439d984e0e74591465f886e062232dc39901d60e0e7a483828cb31b0c3a84657882a106c5bc464987320e0a318c63118c50e16240847f00aa0e6c1c24631985e0f0c62c45ed809617b22a6c655189a405a1c9d14b20b60ffa1c8c393072215340b68f948af70b7c8828bbe81ff0714811402f805e03fa1c9c57b072518ae49e89a5038218c431583630dee1a6c324462b8c561bdc34d893d134a18c4324ca9d02ce111c551462b927a26940e0836b0cca2a9c004862a8c671f3c81a4631934a2a7449e85e7154918ae4f8833d15291856282860d0b151556562867516010b2619a888883b30b1c0ec4201840608042aa86148107209c0418e2c85470b1c15140838592020a30dc941158a26ac0d38aa8852f1634321428f852e0a3a16dc29705b5025e14b809682670a5c0994165852e05921edc29707b508a614b822883230a5c0c8424d852e0932092c2970249185e14b8f98872f0a5c1cb4319852e0c6230ac2971991181e14b8be68bf70a5c64145f5852e1dc22f6c29711910cde14b833687fb0a5c1fe432f852e0cba1aec29706b917a614b86068ba70a5c41045d1852e21a22e1c2971001074e14b81d28b830a5c41a45b9852e23622d1c297105d168614b88ba8b3f0a5c4554593852e23322c8c2970c29147614b851c8b170a5c4634587852e17b22c1c297107d083614b820c8b030a5c3db457b852e1f8a1bbc29706ed15e614b91fc8ae70a5c64e456f852e2f822acc2970b01153e14b85788a9b0a5c8c1454b852e302a2a0c2970b0514ae14b87408a4f0a5c7b04521852e1e4a28fc2970db5142e14b85e88a0b0a5c32f41b9852e06e221dc297087507b640b8d391a9e355c63b8ce103d906d60da9136885f070482441b7838a14e406a842f05bd039e14b81b701ce327221fc2970d8d07f646591ca830b07f4392417d822e06120a2c78b02fa0512150c297189a0f640c48521087e10f4318418987b206220efc297086e077a07fcbd30a3d0136108808b0a2e3e9c0268e77078639c2026c5171f4e085c6ff850b191e084402682a101fe3112026c5170422323c7d3804d0f2a1c143b3839f042e14ac282852719fe3e7c2b98f9b1bfe21446f5825d0c4e0b4428c8fcd09e246ba293c5171f4e085c293452b8a2e08446478fa7042e130c63f8bfb0a4f0f1c6ff451b8afa2072026c4070a2e4574647804d0542106c20885050a36149a026cc8f0a2e08440268ffb0a0a103c807852797fe39b228dc57d1679145e64c8ca30786327a285c3c717f514166528c7d1c01139e10e85af03d513866b88d75078635ca1a0c89114da0d044fa418b963e397a015c179022e062c01544d38ade104c2cf40b593b602d450f44a383823fcc83a4073899a01ca185c30b228a0a1a249c72915dd111608e8984875f46243fd43a58cd621aa18ac22b04f90a3e2b3883c80a30e944934033896615c40198445063e3d44311861f0e02014438141cd81460f6406191cd075d06b61ec8f7c81af31b465340518d2a128c0dd86dd0562057c3bd857101ee073420d803f06da035c18a85190d6e014424984c91d89014602880950cd9035e2e0813b01ee073401f836d0dd61bb437486e30f1206b43ad8b9b1a3e035c26485590a2e0a3c2a0409182be18cc35583390f42024402881ac88ab106c22a44a9959e290a249c6ad0f22347a22fc1bf08a5115625c80f70ae21a42222c67701d50fee8d1891087c708ac44243b586de134a1d9ca210222331c1e38c6e87571554320438f81860c2c0634259a0de013e027825881cb12bc897401981ca00621a7c659069d0186030880486bf013c7a2435d8b1608ea14cc2990475094612880c683a7074c1da4141897e050219bc0490ba10cbe22a883486432df411d42c386560b0a18ec44715e10bf61a68f7685e3141c3e085f714050bbe8b280170c76169c3d942db8092065446440bb8176113c05b8916858b0c145a58306848f091c517833d13bd0a6e8bb823a84a70a1c43d8280847f08fc11c422189820882114c5550da108567b783aa83e3360c6ce83c31b3107b610c8055006a02040ed8f590d6a0bbc0e086b90cce29d48d841d58422022a0d9c0431f6d067e02a8671216905962d58444828b067c22741338be620f2085c429011a02ce0048b24813f013c059809f013a006c214810b101602840278d25013e4454174832100923edc0638009025b0cbc38641119dc633941cd8ef682170124080cfb7243d02ce02480c480eb235465d8cb880d70f0c46f4053903e01d402981ed00d60654321818f009e) (ReplayFast.packedGroup 6 0x696420825e803f133400f417189420b9c461407f80fe10fa0a1cac90a2d04c65c688c522d5049e2128b0a8247027c5e540fd9e063bfc8708d8e81e710dc4d0409b897e153c253403783260932006c625150a24e403c899e800b00140d28037097e13642f98509002e03cc0e885670a9e129c00683bb0c22335c791801104a1003600281a5006e12fc26c85f30a1206042b38017024610f42218124800b00140068c19000a0f8c006c0fd1806049c10f813101fa050c036809b09020e7c10c8283001a30fc1dc8c54801b120423e847f02e210243ca87010cde1cac1f983f1001a121c1b88bfc85070f648f88237146d05c61db8c3c824f087c0988143013603cc01b848108fa11fc5cc8b91172a0e7c093840916b601242148ae1115a2b9c574838d07b205c210fc0fd01362e1c0a1806d01fa087c2288490843f04c407e814300da026c23f8c03086e11441cf8237147504c65fb80fd979e04c401b810b0bee050c0e88bd7024e2de420480fc83a300dc2128437089506960028bd08137026c0028bf901e6069440f80e0834b050c036809b006e130c07981a5047231fa0d2c037098603cc5b681cf09ca2c7c034820f1e8215fc22383ab0b61050e00280f317a21c5458d409b806e2ce458d8bcf013600dc28d813117ae049e20887310f29026e04d8b6281fb00dc23e847f0f2a1c04796872b07e603f407a8b6713920b64173812681cb006c00b90290143019c00e8049031e170a04dc05301e500fe024810520521b9c0624005806e00fc00284250136050c1cd80a101e600dc0218c5b01ca030a0a1c1d11836050c615409b807e087c0e8809b03490746002803f03a20a0c1ce839907362cb2141c037084a2cca0e8c0f3006e0014212803f0f6a03940e8821f850630aa0e8cbcf01e600dc00284250f6a039404dc03f0732026a002c00503a100fe002803f03a3307c62583c3188d069660d8143877a308a01fc03f179d039600481a4807f039401f8037084a15f42da85f70be6300a072c03f006e10942be84af09961924003875f01ca16d40a185dd0bee2e1c5b98b1c81cb1924003875f099600fc01b84250afa0dfc079804303aa005c0728faf0aae17741f490d300121d1c41d80c2828703cc01b85b518fe177410884f88263317404dc3c318a100fe04d8131007e310a098c3b718a9026e1dc83c3187e00fe01b848d084a15f40798f711efa115c1ee843a800b001401b809b16de10a401f409b813600148da872d1e6219f45d18131006e12fc2f9919917ed04c633e8ba301e6120461383871646087c8cd819c81370014203803f16de1034611403f800a03cc01f80fd0e5a1cbc79887190cfa026c5d18131162a2c8a098c67d174607440798049006e120423f8055216a0e2c61384c7030212fc2f981a50a12112c403814305b500fe0898be5020600fa093c77516b900fe0798b5116dd001600284090822101c01f80fd0e5a3cc4167403f96c603cc0248abd17d900160028701000e1cac8da82ce800b00dc23e847f007e46d41f983f1000a03d4241856b06fa0e641cd81271626099c5964127824e04c401b403f8e5a3cc401f82cf8c9219f40798037059e0d7c5f88b5d08520f6a1afcb7b162a2ea2167c385162600dc0858b1c807f1cb4798867d070a00dc01f82cf165a2c5c25f85f323322c72167c03f0e5a3cc433e82cf1752466c60142cf8cfa089c5d683c3006e0e1433e8b2b17e22e9a0efc437167e0f840ef4283873231720b7c0090119048e240847d08fe0f9c57e40f38d4619c4079411f82de066207ec57701fa0fe2079c695168900fe1cc8383176500de33b8631007e00dc20380f3168a30ac611841908162dbc60f80531716047c35c8f5318ea303208fc007023e0ef460d411f820a01247db83750cbe1b9c60c867d174503ce01b8407007e19dc3188415081e195c62a8b4f188e014c5ca80f30d72001c1c283b90d4d03ce7a98c75181d00de07986a3006e014c1af811f07860a0c024863108fa3edc1ba825d02f206546098629059e11ec32c8122823f03cc01f86a3006e014c1af80490c6231541dc8c3f1f6e0dd412e8195181e3d4c16786b9128a1cac1cd811e806f03cc01f8631024e00dc355872b023f0f8c8dc811f0786312c32f8283876e310a08fcc55188e0ee432f8c3e806f03cc01f80370d4618c425c868f0d721c043ca837d0736047c1af83e3090a31441419160890b03cc1e18c5d062a45821f1cc35078630e21afc6c71729047e16984bb0eaa01f412e91bf023d049e3648b7881e719dc318847d168a30ac6118625077a306c05180f30d721d3423d817906ea030c0638b6f0096097434840f38cee2d143188c2b18460ef460d80a30c4a11f4093847b02f20dd406180c716de03cc025825d0f022e2c3618754824f18c46158c23077a306c33b8b45007e1d443a786c30efe03cc0298375032a1ab2079c6310e5646e460f80071856308c1de8c1b007e2dbc079865f183103ce240847f00aa0e1c1c58c27098e12143d2859b05a617745c583e317ed00fe00b86770c6211f401f8b451856308c5918625024e0ef460d80a3036622643da825d183205e4079847b16de1d343a880070d8619f43aa8ba3043e2e2a079c47d02f2063c23d85270e9a19bc395809b237203cc60f4127807e2c8c6118677168a18c420c840b16de))) (q (ReplayFast.packedGroup 6 0x8ea01ac66901fd005601a801500c6063c2c086550081018e89d8034802b005c2e580150142435a020c0390ad100d601a80398bf2458201ac03517ea15a201ac06700c6435c2c991610bee190c22383e7239a0e42012c51d0359005632985cd072d00360de80350a0e0a3c00491c1001a00540208025006a13f410881f5012d00560068025002a03d2012c039012200d400a8e3b004a048201cc0d701ca00d48b08025007202bc2b383db001a08442039045006a109418686b90e56024409284fd01e60fdc25e8111108a0fc407b824308de077206bc03904220034072830d0d7a1d9c25e80350a0e13f42b380d7051d03960728015001a03d61e18db681cb00546dd40d7802e155c30e809b0a2a14d2048c3e3006900e601a800d002a13f400b8567013600e406b8211002a003401a83e309fa005c2b3809b0072049407a83c3050500e61318e730a4a0ee47324035801a00540928211007200d413782631b6e39cc73a826d1c8a2ec426f8d5505a61eb41dc89e121aa399201ac039001a049428184fd042202442b381bd01ca03d426f80350e5103d612e87ad078601ac8a6826919ad039627e8503002a00e42b381bd04ba005c09184a1118607cc1a785d50add0246006801501ad00e600a800d0072024406bc3c31b75024601c80151b6d00e6006821101ca0c3401c904501220f0c1dc86b90e560494281850709fa035c215844b07ce10b407e89e1087a3ef400d859081af003410880e5061a00e482280910786155c35c86dd0082071c00a884106da049428184fd002e13a42b38559094e145414980f504620fdc2eb887d0c46187c06b857102fe1dec0ec86b70e1e133c00240d781ae0e6c74640f5824a141c225843713c1039626f8091807200341e18015001a00e41dc80911e060f1c0828d348123084400680390772005c4b88507078e02448c290448123049400a800d012203940248c8107ce103466a839b1dd90396694839b0765024628184fd012203946964039807239ca072ccd703120f6400d8400812313f407283e71f7900e601c8211001a0c3435f875d0d721cac73d8415078a4114079809122c2040c1a7850309fa005c2b385fa81e70034092850309fa33cc6a88839014606241ec8400812300341db84150a0613f407980910ace00d2048c01507ce0242079cb8101e6090c23683f481e734546408e82812334c478080491902103201ac017006900e6108800d061a1afc3ae86c10d26005409284fd0c26411401c8091078a0edc0798cb51a6e3c141ec80f481e70edc0c880f31d263a5432f884481e70ea423c83f48123044c18686bf0eba1b0434986b90dba01041b68ce51e1e328474b8455075205fc1fa877b056203dc0ec81bb0cc204ec04840398422003418686bf0eba1ae439580151082140c27e83bd01e600e47878f0905a6134a079c017021e1fb42a1832e807300341088613076e0f1428383bd01e60f9c225904502260054092850309fa005c01c85670a82129c07a819119be3c0403c80a303a6118428e893304fe176415f40f5996a3c1488982a081e70ef400682110c264114089830d0d821a4c00a8841024a140c27e80f3078a0edc07a8039072a32d478289a107b2028c200c43d0b210e560c891bb19be05e41cd90d707ce0e5477940f58fda10042a1843701ea0b4c65a40f382223c3c3c180f31e110ef608982318a0613f421587ed0a8616240878015024a141c00b84430566184428282310bb5003600681bc81eb005c85980f5065d07d600b85570c3a239428a8292804b00941c58806801b0ef40068113002a140c28382110aae394c6d78e57049a12dc0ed86b90e56104420781f51c61103e0068113002a093472b8daf077a08442ab861d0012201c14985850a3238320face530226224c2078025026239440fa8e22882336bc25b8113049a076c35f875d1cb2222c31287a5090e0a4a207cdaf0226224c0128131111a31ca1dec0150a06141c12e86d31cae0ef48cc8e30877b394c4a786ca801b00541de800d04ba223c3698d4d0092317a1dec0151bae34f46ed8c8b079233ec082c04919020f9c206400d802a049400b83e71a9a45840858971001a395a01ac427020a0cba006c03523ca0a0472983c91442003469340358422155c6408e53193201d401a83bd0526437c727440d8ce609fc7db440b877239a21fbc3e71b4d064601e8190865f0cbc2e0857908c610e422c403999fa33cc69b8039032234c21f0c3e70ce5064625d86c10d261ae439582d317260fdc2388f32825701148378191025506d622083e10369102602c859287f30a041f391e487e71e5c38643f199be0e6c77943e38ace10a41edc5070ba1094662d825122890eee0218dd50c2d04961179160812f005c25f8097002e17cc2b381248757284c19e89d485e7045c19e84e085d73c5c5e0423185d60bcc118439d8b422cda1c6c0150f650e2e0de800907160d34063438b8afe0024898438790be082a1c2c33b05a90e0e00b873883f30a240fc8742824338ac6dd82c71ab100160028120806700140194091800a02421b8c0050aa10d7e002868485b7001433c42cf800a1942161c0050ead0b0631c85048507356420b8e7284bf14747be42518326185a126c24d109a36ba126c041007a353210fc8b305860b0469c40dd9fb203720e8cf210941) (q (ReplayFast.packedGroup 6 0x38e6569010819714843078c2d0a8a18f205ec5f301ee232c26b84d50581027e39e868b086606ac0d180ee810f1f7c555402d81c600b404380150895021e09180e3019500b60ca83a1010e063c04f80bd0a5629f402980e3089217fc016804f07d1038e071809f01c62f2a083d1870609038e0248443157a111c0c78195010e1f2c0dc8305201e0c1c2ec9055040606d2065c259017a005c1f4802d0bf2005c05e825907d200b4224810b0c7e06540658b1f007e01d472f84928197012400b80bd04b20fa40168449157a042c31f819500a609fc11a8075009a1d24529824b0e5100b6225802d066e038c3a54029899a00a2062c27f032a0a0204ec0c700963edc09280cb00123ca40f2848f22ca07cc62f80c5053a02740968c170b261fcc083412d98a604b2094c32b0efa1f9a092c655024a152487980c70efa00240258fb70259041e0a58c57020e0ba411c41258a8e15241348c210196012c7db80c71baa0a5c0f9817916da014c90f8f29091e04a409282ba852f09a430b880e819700340654183867a0cec22741578bf2055c0c08183052e0a7e00488e8852f17e40ab8181030614441089159045e0d545578305037a05b40bc81831f56349414b83190dca181a14bc2d920aa065c0d285a303fb27841e1914c8307160c0fe4157830204ce7d581330bf206bc0c18b8f0f16055c0a24183a2b241da099d1590bf204cc14b83cd053d04ce7d58e130bf204cc5468a8f09d201d42c6867b0386266a099cfab1c2645642fc84e902662a44331818314ce14ec2b187790dfa219c4ce4183a0c224dc5af8a8682673eac7098335030604ca19ac075150a1a3449c42979f56384c27485f90012113c14b83a5037e1794013853b14cd0a5e004844f0bf213a454681bf052e19ea0abc5f90216190c03a899f14d224e45428a9102ae2a3a136c33504d907260e483b4831319ac0c442af8b561292145c1c32251065e1268196839f073c3f74065855e01920cfc36f033d02ae28e80aa83b30e4c0ec828a87270a2c00491b313b90e1e29782a191063e320ecc1d914ba00244ee900d0df61a2c4c98929109228920ecc1d913ba0024145ca61132624a40e282a101163e3c37b869b148221240b38a59088629441bd8307196107661f38a47125205e45da8a4105163fd45118c110d061c7c90d8a5908860e1c18381d8851706bc520892907ce291c0bc8bb51326022c424826114b2159c1c9919f05160dec8214393838a288c0788c9f076e3262150c2a114c10e4603c921d071b06ac251436d86da26421c3c993220227721b6c99309de261a1aec991124e01e451f432f82fe46945134329817e29f42b943278b7a0b0a18dc6f90ed61bcc36c86fb0d1619ac29d8fb91ee640ec37f414b96e2052a11bc0d3038a19ac8bd84210de613a436c844d046d0c3602481bc85eb333473d42f19b5e32241cf8db885df003411d40d1930e289c52180d1148105d631c85a902e90afe329882d0bd20be215bc5490a8a151c4438f0c856304f40a94033859600ca150c33f00010a663328f9d242d0a3e2218a5a84df14bc3318595051e1e342ad864b04dd0a3e2ca864f0c9a1e1c32e426f8ede18ba136c15f20d5098e1638c76848705c45a4423f920e01f44ae4231850e0512105c5af1fa5081e1d38794840b130426c810e83eb02dc05c844e83c7023408181dd80c222ba0ecc08d0205074e0049174838f162c59b41bb992e0ca42e441b1838a03541029026835f1254246810e835b27e40cdc08d09c106462a5810e831319a43328b04830317e4006830682ff430c8d3417b8002045c4df4143870e0132092c3190b710446282831b0add043e287800d0a11011e0218047050d04264d6852f136104164ca852f132103c606980f11fde414a081cd6b1ace0f0c6b640fd89b203de17a800d030103ce2cc81f081cf06c422d40658ae20b2c7a8406180c201944bb40e590ae081a01bcf43006d035e09e81c100f20f5a050c00d0ad241e417740978e2e395a032c119023a26a2030c119023627d2027c00d0469010664088c2807307142684015802a013c3f98039001a031c84b90930012397c2a38041089227ec09185f709bd013e01c909700c200342a3910d0caa013c59482f100ca025c40f85ed035e0c9c1f94097853209fa032c00d04f6025c17f823a80c300e429f804f212e1514006801716b201845f980a080c3005c0278b590072425c006806104fe2fcc14c40618072425c2a38017009e02f405f853f1842078c1c680610bee0422030d097001a14fc0bd9117047d013e01c853f04d2435c84b85430a8e44340308091009e066c44e827f17d6487a030c039001a09a422390d7212e151c00b85450caa007429f80a100c2207c0f1877d00ca08e417f85f7056e1d14224854d07fd0196886821d243d018601c800d0a7e09a486b90970a8a02842a3801b046a09fc030806520f64492050c27b03260d7204bc53f001a425c13d90408123435c02d840880c73e042304039807215a42a3910d243e00e47fa84fb00c6435c5a0804d227615a42a3910d08923544033c36112da11144c54063807215a42a68063011617dc01c8447017e02f42b485471fea005422480e707263ce472f814280c709a400a87f322c217dc2fc8449024615a42a285490416397c26f804d14710106006847716d2) (ReplayFast.packedGroup 6 0x28240e186650c3a08241b486fb02162562174c27b018d0b8e7db8096806f00dc72f410184f6012c08042c382761714161857505c50b767608ecf07863b22138c19d1ed1027642c809d04e10a96045800d18b60f9c2b48f0d243d087602582a4840f0b641034011843a0042167c0b7135d07d62d981f4858f06fc1988368824b0714069812506d10aee25a8bd509ee1d8c3b287090d860df45ba8dae8553034c06a8a9a853b110c5794297801a3fd2147cc81239e0e72133d1030abd08ae27784f303b1078628c90248377265419f8984828314c42779080822f3fd443b40f3823603ca07ec9c1053226ea07bcd591aaa0f0c6a640e78fc20b7205ec1bb0205023e05e80f7092e099c14780f709aa17cc0d784db09ae03f40f8907707d2039c08b808f0267031c0de408f80be17cc25f91270a2203dc26a849b035e136c26b80fd03c21f344658425088604d482c814105ee2e7c2fa808f07c9045e2f980f703e20fa428884bf045604cc08b88ca851f03dc2f98009119509b626d810f04c3458411282610a020c1a130d15922c1096600b87a90a1507c60c0916080ff159c00b807e835b327c65183c901bd06363cc82c082cf01e455c40ed82ce02d407689c682cf059c1348167031a035c5088ac5068e271c0d6826d05fe42f4557418d82ce28444b089c703e22c041478259158a063458141f1938e07c457f816714220c3c56241f1888e098430e81670aaa16cc046883303e109862238b010cd2271c4b0816714222c0c5628833067a06b41a68add02be0982147c16704d109664e3816714220bfc562808d10662b5419e825909c20d3456e4167938e2b14575896100122c0c83f86f70d36059c57f84470bce2c02145c69b0e761e24125c12b20320154125426d92c22c044e385e715d509a60468833020503b613480ed1422258403b81c500123ed4581426981da28444b080770356002490e8b0281db258405b8961038a03b434486f906c60cf456240ed92c201dc0764261816e446212cc15f037e0cf409d82a906260d9c3228647210609b2125c66521b2424408685bf095a2cbc265858f0ebe1d8400386b701921dcc29e82ce846f0b041ab422da20a0d8a113c1ff20c107d60308aed03e107ce3bb901706a506e650d891d1486159451b41b5811a1fa408140fb861e03ea0d1c1ab2315064604b8f7d0379055656480ad815a01f403d88fc815b248403c898a814b029405683e4812f025c2f0405f837a010c11387f318b6030c0458b290a4e08b402d805f00b202440b6827f176e00bc1f4409780d6025a096cc7719260b2c1638ca5152e322205ac12d149e264405a8a2b20fe1bdc34d811b06ba055205ac991025a293c52f800913b60464493808d032202d40638cee8323297c0d1834d007206420d1ca5f0012276c4c8812d14560cf40d64191932204b45278a5f0012276c08c8927038228d48a9846b1fbd052e01c87e0825b00e41ae808b08920c1c65b412b83862b4422940e381c63072092c6fb046e1a2c82e4117850e09fc0d781912332183c8308b20822b2fcc095401189ce00443d140d781ae2a2c4cd811702f2045453981830f7504565448449022a2a3208bc99b022a2a3406b8a8b027a045c547866508922a2481e83ae8247181459a41178012113a08ac0d71516266c59d8a80821711e43f040d79336110c06b8009151e2a24620810b01ae0024547866503860da437a87690dee1e2422386c51519042e06b800908e62a3a06bca73088602342278117126a031c0fa881b19e10346421862a807300e400480d108e626544958a4301160dec08540d181a2262c49080d703b2179c51c40d794a628e42238a4b1242262c06b8a4507ce0e44527410b80f23262068c11508da00e4091844903b21984092812d0386042c08980d11236110c2ca8b8281a3070c297844903b2179c702864d01a104b629788ef130a07143ee864d1c09042e22481250a5e076408589250bce28f2085d1cd0656110c22481d910ea2304085412583b2249c51584432282295a091c1150886048c224916e82470f9c221844903b2198409188ef123e248c0e18d3f07021cfc21a86fd0c520d9a091c44308920764091898d22822612091c4490bce076208ac92b089207644ca85e71485042e330828b02161bdc37c8a570f121dac2979088821716fc0e18c6716d6027e089832b239900e604f80391596276423c8a52813f042c01c8479145e2654147830f025900e6091847508de00e404f8921016e293c51c898b00f2037a04fc12308ea11bc01c809f0886263422481d906da16fc7aa8984813f048c23a846f088600e430e8125147e2474414882b147619ac05b813d0892076443385bf061e043458480df01fe0ebc37d84ed00e201bc0678115013e19b43884125824611d42378039024a022c1f484490a2212947cb89f3243d00e601c8921016e262c51c814b03b2111c525826107ce29120a5c0790cd22e145144039824a052c4778443131a11240ec86690b7e0f9c4c480d50f72260c17e83ab094a163401c414b888611240ec814b12460c3c48d414b888611240ec85e714760c3c5134125949a28f4492898f00f2112422181d914aa04946ef412d88920762092c32b06624164519412393ae042c4b689d906f6022c4258361011a31ea085c44903b2275c48485e712d9)))) (q (q (ReplayFast.packedGroup 6 0x13e00a8306807700ec5ef803107ce01fc02780b30d121be44018362816702e41fd8f471409013e03f83e700762f7c018804f0b9e02cc06583630df61a2c05cc0b91449032e19580cb16ad02ce5ef803107f628144fa8f470d121be41b1832b019627fa027c031060e013a03fc3e700762f7c027803112222544059830700fe24fc19e83630de61b6407440b387ce254447c89110062257460e84790df61bcc07186a90db2255c18385cf127e0b244a58f670ace03a204ec1ab0c6900ee0278031060e02742e78449002a071400483e7007627044d489b90cca0cfc2cc84730166048c07e89b506962b0201dc449038a00241f38031007619945218ae5157e2bbc03b811b0d0e3d1a01dc1c500120f9c018836b0dee1a6c07780f30076046c0dc81a302a103ce1978699156d03be0aa869915c100ee004803b067e07141b586f70dbe0f9c01884730236166416a812303420a9c2fe913d23a628c4154918a813b00241f388f912ba070c332836b0dee1bd436f876901de0274224893f12a60cfc2cc84730236421c09181a105aa04ac4a585fd054e44f2077c00912ba199447c81c306d61bcc36c83e712a2177407481af032103a6018891d1fea0134671893a809f013c1f38f6904be487a05cc2cf136e01dc51b409d80620272027c04f0062173c1f3809d0cd200ec2dd80b911f20ad449f40b98116071435986ef065e236a059c9b70fca266204ec1d912b62bec7e5889515c5013e2e785bb00122f7c7e8858d14921acc081817b141500ee4ae803114860f9c4e0918b01aa2b92018c00d0ad2150c1f3819080570a5c015810b00620cac0e986f70f121cec34d86fd0aae002404e80b900762a7c4df804f01662a0a01dc3e7021600c419581d30dfa1bdc34d873b0f1200ac004809d055219a401d89a3009e09d44cc403b8172042c018832b03a61bec34586fd0dee1a6c39d87890056002404e81c507ce00ec37a87690aae02cc07480ee8173042c018832b03a61bf437b869b0e761e240158009013a2a8402780b881df042c018832b03a61bf437b869b0e761e240158009013a2a4c0278a6c81d343241e48874813b042c10885570f8e256c49f88f912ba070c87f810701e5013e37986d90df61a2c60880af01a61bfc140806d047a0c44027402b806200ac1fc835b06a6183c3ff810b0656074c37d872707ce04dc0b0895b127624444a8866907a6414c4ab83a303e500ae01580c680770aa4077402ba1ae0974057810b00620cac0e986fb0d161aa400682110aae1bc402782ef007644ec12682bb098e083c1738bdf013a24fc48888f9024222341e1802a813b30440778a9313de268c0d4817c8077042c0188b9704f209741088557080e319412681f500c218746ac8d390806350a018c2110062097401d809d1162101c08e409d8076003416e80311b5a38bc143825d0422155c01684e1055a390438a804f07ce3e2a01dc031050e00348b2810b0076027440180bf02da44f407482eb05dd03a62938084813b00348b2864080771904469403182ee066c709810b03a61bd436a819b001a0b7401d80af047a0de404e8273095600c4320812a806308f408581d30de61b6437d868b001a0b7405782110aae071410480d301d200c41484209815e08241f382a88413042c01a8a9e813b02740cd41d386ca0d8c0e2895a833700ec057810b125e2a0c5328669186505de8ba8009068100ee0cd81d302ee099449781c502162a0c22986f30db22994069800d0422155c16e82090962342401d86bb0ec213dc80284c9052908266e88cf9078e37320bbc17703370d043ff8d0882ef00248ba82571a1233147244031975600c20b0c1c5055203fc07786690d12282c37c912a826f24bc54182a9006902e614b83e7021600244ae8a8515f60aa433480b901fd04ae497853312b9047604681dd09c1042e00a81bc8167042c0e1809f04ba18741f3844913f614fc84786f50ed21bec34583430cca14cc84380b28217027c0e1908f0df61a2c085895b017226bc1f38ae28217070c8478533013e1bec345829710ea02ca083c24b06e64232079c95308862552059c697127e3044549409f813e2be455d80f301660cfc08e8e2e813f002404f40f381e6027e059809f04d103ce57b8009020d02ce4de80b301e60cac04f810b01d90476195809f01da26f4085cabb0f760c72079caf701e6041e57c809f01da2aec87f89bc81e7027c0768abb01660024504811d01e60d3456c911b08ea1a72079c00914122aec059809f01da0d4c09b8af5094a1ddc0bb838b0d42095c4ac8af7013e03b455d8241020e2bc2059c10b1412027c4de80b30216282455d809f01da002457c80f3005a070c04f80ed0b320cfc04f80ed1582002457a8af908d20a62085cabb067a027c0768abb023a05e40cd409f92b2112457b810b1412082422f86f70f121cec34d86f3137a06fc04f8af502c2446c203844315e204f4086830f025640641f790d905b601bc06a869e8413042c504809f15ea11c4071410b937a027c57a800915f2180c2248af708da2aec2ca916881c706fc28980e3068a0f0443f409f8892027c57c8009141226f42218af115ee0c3c55d409f88862bc44ac810b089226f457b8661027a082404f83ae8217042c4de420995ee19844de81c1116a22dc8bd8ddf0dee1bf403b828a8217) (q (ReplayFast.packedGroup 6 0x17ac320860d0739028605083770b56002405f85f7036902fe2d585a90b4a0284320832b070603b40fc862b01a603042d485a5010a028405f8641065616ac1c180ed0012283c2e383c923b902fe07080bf0b5616942d481f9070603b43158085001206fc80686fb0de61aa436c80e512be2d9411e808d0fd213840c38fdf0716056c8c9894c81cb038405f85ab0b4a16a41c180ed201a1f8437d40e1817e16ac2d285a9070603b404280091226283c2e381c50cd60da43e491dc817f16ac2d285a9070603b40428009017e244c0db8a0e817f0cf405090e9017d005e2d285a90706096400b40bf8b5600244fb80bf01da403437d868b135625040b38a24817f02842d285a907060dda050c5ab0012183c30680e113ee250455880a101da19ac05f86fb0d522c34198815f2129038630786390b56002407085f71c5d028600686550ca60f9c05040e1865a0cf450040bf93ee0b1c55840b9858203ba04cc02d2275007e10b801e812b3c7c072406183f603ca02dc655057d016624e82550809015e04481e28067010c11d402b8aa6445a012c23301c608e200ac9c1148601dc4ae400b8206371c1668e9e800f3ddc320860b012e41647b8800916ae239a002c00b002a0094003800b000a094401b85450ad100962ab803b01720c0a005c007000a00240c98251012e028c0128055006616cc12a88cb0016101c7b880e907a2093c1ee859300ae14c40154057817e016418240559712397a019c005005a137c0128251000e00240bc803308560154298834b04f6074426e40559cae39dc6518c910e0e3d941038dfe806714b45768e7a804b00141288097000e002401685f7089217c426f802507d2397c1e8852d005705a472b400b8146161c12a8f7c800f00140c0805f005a08740c985f918c245640d780070896025c0c8814701460f740ab80bf00b5001e10885f9011e05e421584430b46055c1a583051e420b640d281fd032d00163788101042244ec063827b04ba00140038033012a015c2c681ed0016395c6dd8e77194639840909045055604644fa400b800a031c13d86f1006644ec12e809500ae16340f68007020208442c2800b05fe042c02a835700c2095404c400b800a1bc4063827b0202001c015809500ae002c11a8211227609742c290d7041e445c2458495092e138c16085b709ba101c1ab8099911a186482283b91ee236ca04ac0c704f6040400386f1000a08d489d8b9721ae045c005811c80af44ec063827b09420404108800719a20154002802b0de208d486b800b09ba083c25284e30ba6025a02ac0c704f60404003802b000a042c26e4033818e09ec080800700561bc4002823503de084489d8585177a0384190810b0066090c26e8cd08067472458f4007818e09ec00284b50de2040411a913b049a084412e858521ae397c40782f1177a2c7c22881db05b20bb4173842d0d721b7439580070582110c59240079966333c0cb877b01f23892002d13b018e09ec12686f10202084412e90d709d2023c1128841000e00cc0ed86b90d7e3cb43ae8055178e453426f80f713c20b4c1e187a50c4a37d47268811090e15b4149859d03ee199c29d800480ab335c04b40339b7636bc1358cd718f1001e08080c704f6023c420822522760934378821104ba16145cb90d7015e001c6dd8da31a7236f46cf8519006642b422181dc800f023c0ed86b90e5601546a68e59000e42b4857842d00ad015626f9044800f076c360867f0d723cb40038e571c1a35347268df51932204428c836f00aa0e247ae81f70f4e04fc0b1814f06e10206670815880170a242c280c704f6040489d821104ba02bc09180f5015e1614063825d04f644ec080821102460f0c70884b5049a076c35c86cf07861464122800b013202546aa8c9f01023d62091c4b5049a36bc7068c991a9a39540ed85190d721b3c122800b0132025414680818102053c0a6835e823b2c4459341178422031c12e8b971cae36ec82286f119962e8411a410b818e09ec080913b0de208d41a6821105b20bfc17582ed012e045c0b881970216334208bcc4d0581042e1e18c4d046e137c6188c24820f3f641f440579ca23ce487040339b5e106c6dd84b319120cac6d8826b063e00cc3808da91e5a072402b856b0d010406063827b1f2e04041838b0f06ae024431d84950c1a3dc404b41018bfe3e5c89d808b0b0a2e5c5a1886107fe3ce40aa8516802f005c3d940fd802e063204dc017013503ce00b820081df005c27f40e9802e0852055c0170451024600b845c810b005c3a3405b802e147a02cc0170d5d011e071819c808706f4017c04717e6022c0718043165200bc62681b3030a0244043827e805f023c594852700b2016c38a80e30de21fcc048907b04fe00bc1f485690a86045a02ec0e304e1011e5f984251bb2023c022808b01c6011c119805d0c1a19041c5862c80bb109402285b2808f2fcc2128dd903be023c071919b162a067408f8e3303c5011607184470bee0a945f981270bd60174021804518b60fa459b80ab0a3a168409a815d0332011c1ac8144808f010c00b8047203a05d4452405d81c6022c042805d011e1faa071cbeb22c1032e08086430202245403a8ac6817300c404f40b3997a33041e18cbe8143185459b407fa2ca050a006c07f001a005405085691b36151c0c8407fa2c2) (ReplayFast.packedGroup 6 0x19403f85e70035019600480651382241c010868d13a1003e09e810d211a003c0a940a395de046c55f4045814600c2010c009004227042248aef00362afc016844715e500b608d82b08043112400480450042272c03c89628043011406784490012035c17f80d300ca241c01089c3015a00b41868b3707ba15ca069c07901a601fc4a4811b1459035e022806d019e002406b807900fe070c43384470dee259471b869b08623dd41bf84190112023c71e40d780ca241c16f80210dee0c6c4e186e3134e418463581ef088e26cc17289cc808b01144708045019e112417f8031193202b401683c718d1034e4a38075034e2ab2056c5f709be00740564045889200245f98c1501a6011426f40d3958e011400e40cf8012022c06980d701b6033c47040db811600244ca892b00f200e464f40d781a6002406b80b5132a24ac06cc66b00f20e3481a40d781a6022c13e844703160132069c08b0012006c4ae80150359033e03d823e819b14bc01840cb845602d204fcaab01b9006e00d809e818b006c08440c380360502060c01b04d102d600d80b4817f006c14d40bd8036035a05dc01b031102e600d84dc8167006c08240ad8036186a055c01b0951029e00d80aa8147006c29840a18036144204ec01b1205026600d8942810f006c4d640818036259a03fc01b12d101d600d8acc80d7006c1f440658036273a031c01b1609017e169804a807705cc01d88d680ab13bc1374037800a02640b94023878e33ba00ec037003a128418a88b8803b00dc02a801d062a24548a7801b0442130410287bf05f621cc21f801b07be0fa200ec01b006e01540b9888b11861e141cd88a90bf231840ab91eb035e001445088810502008c00e82b904b631ac7de405597c608bc4614037806e12840b9888b0d4a230c1cf83990f0a22a444d8bf3069e044201bc04b01c632cc1688853006200dc47583c9093100de07182e91f46122c01b404b8082396401882f5007e012c7db840a8083230c0b98031000a3332009c055002600fc06c8017000a010202cc307007238da02ac055002e022c18380a080ab004c640801300aa0d445cb82af1776059202ac08b007e097418388e102fe1ac2028c057060d013e01f915e8027015c7bb8003009e004c2d08307243d013e004838f007f00fc004804b009d00fe025803f009f027404b403f807e09ec0298449239a025c7b8844300b100fe027808f00a209ec13b804b00a6097405780e300aa00fc72f81cd012d00fe02f8ad7007e21e485188d080bf0ccc1988aef0012281a02ac01b01da00c47058853016638fc16e895321361e5406980cf03c21c0201fc057098600fa028c27b009e014c0988051088e45e409391cd172d0146027827b0986224c0048ffd1eee2e5c2bc404f80a6137c00d803100a20024076852f04f6014c8e6804f012e022c7b88aef0a1a0152028c05104f6190c03a89cb142a014c1798ac680a3014c26f404f803609ec3218053015e137c065807501da258c33580ff019a034c291862a8093006c083403f9f4a16d201ec1bd00920b8c04b80a306ea00fc8178195031e03142068749010e0f742138589087500ee04c81bc806300c40de80991c7500c601e8e3b006239dc01d914d09b217e4087824f012d00ee00d803d194638ec0188e77011e39ec72b8d59062a36ec3fb82131bfe084403285f9041638aa018c1bd1ab200c46dd803b1cae00c46dd803d19460a0c3de4031807a00c4651403d8036017c04582111ab239dc0718dbb007a014438586c301021d4c25d82cd024239ec724857f009d014662d8e771ab2395c141809717662264730404f84ba2fcc1dd8317057900ee71d82cd000a3922018c0311cae06f40298282806301b400d8e5707d239cc1e8806b07b205a418a8e3a8037006c0278b3680370f9c00d8063015a00c402886730076013c1404051a3aa238200dc18122ca006c00480310ce600ec0278281015a0e8c2ab80bd0a6e152415b80b9009a04a40288a17143a071406d822d07a9006e01886730076013c14080ad0746155c18383010b9e14741d8801b014e3f6c05c818100fe014450e80bb017d02f601880bc817f060c0d840bd913e0c1a05cc99714c629bc496871b038203c201dc03122c200ec00983b10b3e0c1a01dd161006207ac24683b100363dec04580310ad2203c01d8300815b0f840278f1b04ba00c40f381e5091a004c1f383b080c700c4045404fa2c200c4027403f814600fc1ba806307ba0ca2050c32f11c1027605180c280bb238402e82a500bd017602e88e080cf0b4c081400d801a0274033800900ae005c2528449088e0cac5ef83630dee1cec3668733014225fc4b9897b12f225f41f6859706f6119c20f841d12ea0b4c17f821b12d90286073847508de2712006c09d0be2003400b83e7094a071a04ec0670012005c224809d014213a42f7805f23c6002402b832b12f203b45a98537017202b428b40a1802e1c8a04ec01703e21c8a033c1c300f2015c19583630df61a2c04e842e80af190c00bc08f002e01142fb823b211602fc2d5800900ce040a00bc0170c8217dc02285ab0012195430680a107fa015a050c5f7014202f405fc5ab02dd005e2d480bf16da07ac00b80450b4a17ac16080fd03f217dc88781e9166d02fe2f580bf01fa0b0402580131e1a2cda05fc0130096))) (q (q (ReplayFast.packedGroup 6 0x128404787d8801b00040098027000a075c10f400b801e0c02002c00b004600140068000807302f44978a7913320b7c37082e0806729e4019813b133100360eb803a80170014014802703ae002c047800c801700bc00088e102060b3474e82dd073e075c43188dd082e002a002c0270009003e1738008800b001400780238bee023c01781d705d5003e002808f005e075c11d908b000d00160118005001d005600d803100060052007c03903ae000400781030786209201cc0390001011e00e80008073019c757402f804e011c01780270072075c1184047807200043e28322807b0b4c15140398072075c01e81d5000e466c117807e8087075c250403d822a00e400280238002075c018805f0046222a01cc06d00b900260268007800e070c01e8039001200f6022803d000e070c00180b50086402c37d80470296277a023c0070386010c01cc0b500720e1a021c003048d00f602c891d0892248401c837b1ca5001e00181bb000e07144ca80b5016600e4150400d804e003201ac027020500ce05e8153133100b67e581d8805700ac2a74027807a014c0de40158a5e0052010c07b00fa001a00cc5dd0059003e6e480671d7500363fa8000800f003c000800711da000c4838349013a0034479852f186d00360068003120d003600688f704920122006c00711da11e404e852f0cc60ce411e8048800f003400189070002027400388fd0892241429787dc800f000c4838007088e0062006c003120e027430288f7001a23f42978449120a000419f864d0aba13bc47c4019920a002404e800100aa23e2003c09d0a5e001c2cc8000800f003447b860500120274331862f0f3e1dac00388fb0a721582006c00d001f00a4478400d801211cc1a58e4480130cfc000400791f20dec2398407013a198c29780070e6a1ccc38e879d079611948c8862107460cac480832511ed001e47f88f906f611cc04e852f083a108c1f583ed02262404003871d0f3e11941958345239a23b2003c8f906f611cc04e86630a5e18741e783cb015e0e8c08f903111da243c47b8339186e08f400c88f28003001c000800f0042003c001800d0012010c4d8807913fa02dc06f400f819a0032003c0090066001c55b80d5001a14e44378871008e19ac0e289a905be1a64013857b1c0a00d437b86fb0de601c403784ed09d614a439d8727202a024c00790b51e6203241938488808f00240018046806700240018033008f00542f389b08067003400481c5000600cc02185e709de03141334043800602e40184033801200340e280030686001c53688d3209602e40e58a92800f00242f38006801b006c043800900f2000c03a86650159002604c8003019a251a003c003018a00c2001c077001a416400186410c16013c006800700ae073c1438076800700347bb80031556025a001c00d000e015c0e78003001201dc14285d3243d0026006805100ee003402b80070012010c01986430616023c162404380ae073a019c077013e02a4006806b044e154c321809b006500360068013800a06f2006c013000e002419580c1036a2f7c1b186f90ed60234081806b03c6418400680d10f860222009c05b012203bc042826d0026016c048863b0c16183c304804309ca07fc24582b901de2eec0238fa30379011e041800100d60cac00483530cd20254032804700e501960328600812b006c5498125127d024600b808502061634195800700122f7c0f180c106c619ac37b86f90f121dac044914909de193c2ef408993020002042c00702dd016e009805b0c72083400490d71ed1016e31d860b094a004c04a806a8027001c00981490896005c3918fe71776098405340438012024426288e88027004c17c838b0c76016c00384a52272010c04582f907163ce40aa88e08087004c17c838b01de080c048826d0012131409940138b9e1764009402d89ea032a009c44b000f01dc0168043002e110c009808f0b5a00247b490d70de200fc03283bf0112001a021c04300ee018601f81bc808700b404785a70b5a01ac042801700860c1c1828061046901fe021823480ef0024099407385020294129401380260c1c7b4402d88863f44252864300120a3c004863b0c12182c252842b005a0c245cb8b3680cb031c01f8005017d00b62528bbb085615641594029837a097406380310a66011200ac9c112ba070400d80150cd647644328af30886028a00ac01b002a14ec4ae82df0de61b647dc86f70dc63e443358077038222fc45e80271c0a12ac26685190052177403982c3209900a600d895d002a2afc45f88bd15f600a407d829c80532afc4ae81c1003619ac16f86f715f63cac56980150a761bcc36c8fb903de22fc45e80fb15e641541538f930f121b7c5778aed0236178c16b838500510056550801500ca2bec55f801b0cd600b4569813b075e046c2248aee805b006c81b8af3089200b4577406580362c240328045141901960bc895d00360b7c37d86a90dee1a6c3358aa100e200540e088bd157e200c86e8d611e560c3c09c80b115a6067c2bd8c6b15c9018e01f8f9a808b00240108065008a25ac03180d915f501160048065004202ec0e1836b00fe32a4022895d161218dc27480ab015a01b4004895d004202ec03281c306d61bec34581bd015e00fc6089021154102b60e1836b0dee1a6c319407f8012) (ReplayFast.packedGroup 4 0x2da40de400b800a00a4025801d02d5001e002802722c200a400082ff0bee00740038032801300140188029017a00f40048003018500268b0802700020bfc2fb8005008200d42508f65001a104c1658031095600a405e803b049a007407583c7125e00e400f80de800f11240028999023629fa002c0050016001c0508009008600c2004c0090022001400580e3000e02844708c71003613c40164011800a001c0658014801700540098007000a028401e80cb04560064026808100f6466c0114009800e0c1c002c02700c2001404781bd001200dc000400991860002002c015000a004c111807f008e0052003c015000e023c00380250042038c72f80170bee0022003c027001600040128031007e0c540318007009a00441d683c71891002e01f802504fa000401284a1001600fa010c0210116008a00bc0170bee2c7c0348f8b0ffa21e48ca8f410055009600a803f004e000417f90bd003900260128008807f004c01f8f68808700fc72a83c71a1d001600282f0807b00146dc403b800a36ba01ac0051a7100be0028dac804700146444013800a36aa006cdb5000b00340138005000100360068006800b008c0478005005e075c0098cd30432098a011c005008500860108006801b075c017800d0476023c0008005007a00d2009c00503ae)) (q (ReplayFast.packedGroup 2 0xc00480e300160c04006800f0029000e01480110062000c29780448007000c0008013000a00ba006c00700520032002c00506b50056002812c802700140c14011800a02f2006c00523a9002e0028c44801300140974007800245840038005011e009c2fc829f0015001e00280270002002400380030016) (ReplayFast.packedGroup 0 0x8b080070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23654 : (runProg 6 (evenMask 217) (s23654,get4 s23654 0) p23654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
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
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h32 h38 h72 h76 h88 h90 h96 h98 h100 h102 h104 h108 h112 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s23654 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4112 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z951,Z5131,Z951,Z951⟩,⟨Z2133,(R (R Z6478 u28 28) u110 110),Z2133,Z2133⟩,⟨(R u63 Z3126 63),(R (R Z7319 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z165,(R Z4414 u90 90),Z165,Z165⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5379 u100 100),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6744 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3359,(R Z7584 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4746 u72 72) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5850,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2684,(R (R Z6932 u24 24) u88 88),Z2684,Z2684⟩,⟨Z3632,(R Z7806 u118 118),Z3632,Z3632⟩⟩,⟨⟨Z690,(R Z4919 u76 76),Z690,Z690⟩,⟨Z1770,Z6166,Z1770,Z1770⟩,⟨(R u113 Z2952 113),(R (R Z7135 u98 98) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4190,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1000,(R Z5212 u100 100),Z1000,Z1000⟩,⟨(R Z2160 u44 44),(R (R Z6554 u98 98) u110 110),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3186,(R (R Z7490 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z226 65),Z4490,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),(R Z5472 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2536 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3439,(R Z7640 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z483,(R Z4777 u72 72),Z483,Z483⟩,⟨Z1494,(R Z5990 u98 98),Z1494,Z1494⟩,⟨(R u113 Z2743 113),(R (R Z6997 u98 98) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3682⟩,⟨⟨(R u15 Z726 15),(R (R Z4952 u76 76) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6254 u98 98),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2990,Z7177,Z2990,Z2990⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4282,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1037,(R Z5275 u100 100),Z1037,Z1037⟩,⟨(R Z2241 u111 111),(R Z6622 u118 118),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R (R Z3227 u110 110) u118 118) u128 128),(R (R Z7513 u24 24) u88 88),(R (R (R Z3227 u110 110) u118 118) u128 128),(R (R (R Z3227 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4588 u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1293,(R Z5564 u90 90),Z1293,Z1293⟩,⟨(R u113 Z2571 113),(R Z6837 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3495,(R Z7694 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4819 u72 72) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1514 32),Z6059,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2829,(R (R Z7054 u24 24) u88 88),Z2829,Z2829⟩,Z3733⟩,⟨⟨(R u15 Z763 15),(R (R Z5020 u76 76) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1934 38),Z6346,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z3025 63),(R Z7217 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z3996 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4350,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1082,Z5312,Z1082,Z1082⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6710 u118 118),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u63 Z3265 63),(R (R (R Z7537 u24 24) u88 88) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4700,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5761 u100 100),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u113 Z2634 113),Z6873,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,(R (R Z7763 u98 98) u110 110),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z622 15),(R Z4886 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6114 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7098,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3794⟩,⟨⟨Z902,(R Z5074 u90 90),Z902,Z902⟩,⟨(R u104 Z2010 104),Z6406,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7268 u110 110),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4130,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z965,(R Z5154 u100 100),Z965,Z965⟩,⟨Z2141,(R Z6490 u28 28),Z2141,Z2141⟩,⟨(R u127 Z3151 127),(R (R (R Z7399 u24 24) u28 28) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4420 u90 90),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1129,Z5400,Z1129,Z1129⟩,⟨(R u49 Z2524 49),(R (R Z6750 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R (R Z7595 u98 98) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z447 65),(R Z4751 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R (R Z5899 u24 24) u88 88),Z1447,Z1447⟩,⟨(R Z2694 u100 100),(R (R Z6948 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3639,(R (R Z7838 u110 110) u118 118),Z3639,Z3639⟩⟩,⟨⟨Z695,(R Z4929 u76 76),Z695,Z695⟩,⟨Z1789,(R Z6194 u98 98),Z1789,Z1789⟩,⟨(R u113 Z2958 113),Z7142,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4213 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1010,(R Z5228 u90 90),Z1010,Z1010⟩,⟨(R u108 Z2178 108),(R (R Z6562 u98 98) u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3196,(R (R Z7498 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z237 65),Z4512,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1236,(R Z5514 u90 90),Z1236,Z1236⟩,⟨Z2541,(R Z6814 u110 110),Z2541,Z2541⟩,⟨Z3456,(R (R Z7646 u28 28) u98 98),Z3456,Z3456⟩⟩,⟨⟨Z503,(R Z4782 u72 72),Z503,Z503⟩,⟨Z1499,Z6006,Z1499,Z1499⟩,⟨Z2755,(R Z7005 u110 110),Z2755,Z2755⟩,Z3688⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,Z6283,Z1897,Z1897⟩,⟨Z3002,(R (R Z7202 u24 24) u88 88),Z3002,Z3002⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4296,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1051,Z5291,Z1051,Z1051⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z6666 u118 118),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R u63 Z3234 63),(R (R (R Z7520 u24 24) u88 88) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z298 u102 102),Z4640,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1297,(R Z5579 u90 90),Z1297,Z1297⟩,⟨(R u49 Z2595 49),(R (R Z6846 u98 98) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3505,(R Z7727 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z557 79),(R Z4837 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1519,Z6070,Z1519,Z1519⟩,⟨(R u127 Z2841 127),(R (R (R Z7083 u24 24) u28 28) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5040 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1944 38),(R (R Z6358 u24 24) u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z3045 127),(R (R Z7236 u28 28) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4010 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4366,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1086,Z5326,Z1086,Z1086⟩,⟨Z2354,(R (R Z6717 u24 24) u88 88),Z2354,Z2354⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7545 u24 24) u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4728,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1370,(R Z5769 u100 100),Z1370,Z1370⟩,⟨Z2647,(R Z6881 u118 118),Z2647,Z2647⟩,⟨Z3591,(R Z7767 u98 98),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z645 79),(R Z4902 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R Z6122 u28 28),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),(R Z7112 u28 28),(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩,Z3820⟩,⟨⟨Z913,Z5085,Z913,Z913⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104),Z6426,(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104)⟩,⟨Z3099,(R Z7292 u118 118),Z3099,Z3099⟩,(R Z4056 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4142,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,Z5175,Z970,Z970⟩,⟨Z2145,Z6522,Z2145,Z2145⟩,⟨(R u127 Z3162 127),(R (R (R Z7407 u24 24) u88 88) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4450,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1150 u24 24) u31 31),Z5417,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R u113 Z2528 113),(R Z6767 u28 28),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3417,Z7604,Z3417,Z3417⟩⟩,⟨⟨Z455,(R (R Z4758 u72 72) u100 100),Z455,Z455⟩,⟨Z1467,Z5958,Z1467,Z1467⟩,⟨(R Z2698 u100 100),(R (R (R Z6957 u24 24) u88 88) u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3647⟩,⟨⟨Z703,(R Z4934 u76 76),Z703,Z703⟩,⟨(R Z1812 u100 100),Z6211,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2968,(R Z7159 u110 110),Z2968,Z2968⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4232,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1017 u88 88),(R Z5248 u100 100),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2211 u44 44),Z6578,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3200,(R (R (R (R Z7502 u24 24) u28 28) u88 88) u98 98),Z3200,Z3200⟩⟩,⟨⟨Z249,(R Z4568 u100 100),Z249,Z249⟩,⟨Z1260,(R Z5525 u90 90),Z1260,Z1260⟩,⟨(R u49 Z2545 49),(R (R Z6819 u28 28) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3463,(R Z7654 u28 28),Z3463,Z3463⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4791 u72 72),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1503 32),(R Z6023 u118 118),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u38 Z2769 38),(R Z7025 u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3703⟩,⟨⟨(R u79 Z748 79),(R (R Z4978 u76 76) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1920 u102 102),(R Z6302 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z3013 u90 90),(R (R Z7206 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z3976 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4316 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1059,Z5296,Z1059,Z1059⟩,⟨Z2318,(R Z6691 u110 110),Z2318,Z2318⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4656,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1307,(R Z5611 u100 100),Z1307,Z1307⟩,⟨(R u49 Z2609 49),(R Z6852 u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3519,(R Z7733 u98 98),Z3519,Z3519⟩⟩,⟨⟨(R Z586 u28 28),(R (R Z4860 u72 72) u100 100),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1546,Z6090,Z1546,Z1546⟩,⟨(R u127 Z2850 127),(R (R Z7087 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3749⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5056 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R (R Z6367 u24 24) u88 88),Z1977,Z1977⟩,⟨(R u127 Z3056 127),(R Z7246 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4022 u72 72)⟩⟩,⟨⟨⟨Z152,(R (R Z4383 u90 90) u100 100),Z152,Z152⟩,⟨Z1096,(R Z5333 u90 90),Z1096,Z1096⟩,⟨Z2358,Z6728,Z2358,Z2358⟩,⟨Z3319,(R (R (R Z7561 u24 24) u88 88) u110 110),Z3319,Z3319⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4735 u72 72) u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1381,(R Z5776 u100 100),Z1381,Z1381⟩,⟨Z2665,(R Z6897 u110 110),Z2665,Z2665⟩,⟨Z3613,(R Z7783 u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z657 79),(R Z4906 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6134,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2921 49),(R Z7118 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3828⟩,⟨⟨Z922,Z5095,Z922,Z922⟩,⟨Z2104,Z6446,Z2104,Z2104⟩,⟨(R u108 Z3107 108),(R (R (R Z7308 u24 24) u28 28) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R (R Z4068 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4172,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,(R Z5194 u90 90),Z986,Z986⟩,⟨Z2155,(R Z6535 u98 98),Z2155,Z2155⟩,⟨(R u127 Z3166 127),(R (R Z7451 u98 98) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4468,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1168,Z5447,Z1168,Z1168⟩,⟨(R u113 Z2532 113),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3433,(R Z7629 u110 110),Z3433,Z3433⟩⟩,⟨⟨Z472,(R Z4769 u72 72),Z472,Z472⟩,⟨Z1479,Z5970,Z1479,Z1479⟩,⟨(R u49 Z2707 49),(R Z6988 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3665⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z4942 u76 76) u100 100),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1821,Z6223,Z1821,Z1821⟩,⟨Z2984,(R Z7169 u110 110),Z2984,Z2984⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4254,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1021 u88 88),(R Z5270 u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u108 Z2218 108),(R Z6595 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3210,(R (R (R Z7509 u24 24) u28 28) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u38 Z263 38),(R Z4580 u100 100),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1283 u90 90),(R (R Z5544 u90 90) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2549 49),(R Z6826 u28 28),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,(R (R Z7684 u28 28) u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z513 15),(R Z4798 u72 72),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1510,(R (R Z6046 u24 24) u88 88),Z1510,Z1510⟩,⟨(R u63 Z2814 63),(R (R Z7039 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3716⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R (R Z5014 u76 76) u100 100),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u38 Z1930 38),(R Z6311 u98 98),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z3017 u90 90),(R (R Z7212 u24 24) u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z3984 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4338,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1074,Z5301,Z1074,Z1074⟩,⟨Z2340,(R Z6699 u110 110),Z2340,Z2340⟩,⟨(R u127 Z3257 127),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4676,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1341,(R Z5669 u100 100),Z1341,Z1341⟩,⟨(R u113 Z2623 113),(R Z6861 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3536,(R (R Z7744 u98 98) u110 110),Z3536,Z3536⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4865 u72 72) u100 100),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1550 u96 96),Z6102,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2860,(R (R (R Z7093 u24 24) u88 88) u118 118),Z2860,Z2860⟩,Z3767⟩,⟨⟨Z885,Z5066,Z885,Z885⟩,⟨(R u104 Z2004 104),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3063 127),(R Z7254 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨Z159,(R Z4400 u90 90),Z159,Z159⟩,⟨Z1110,(R Z5342 u100 100),Z1110,Z1110⟩,⟨(R u38 Z2368 38),Z6735,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3325,(R (R Z7565 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4741 u72 72) u76 76) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,(R Z5787 u100 100),Z1390,Z1390⟩,⟨Z2671,Z6906,Z2671,Z2671⟩,⟨Z3617,(R Z7793 u110 110),Z3617,Z3617⟩⟩,⟨⟨Z671,(R Z4914 u76 76),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6155 u110 110),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2940 113),(R Z7128 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3832⟩,⟨⟨Z941,(R Z5112 u90 90),Z941,Z941⟩,⟨Z2109,(R Z6459 u28 28),Z2109,Z2109⟩,⟨(R u108 Z3117 108),(R (R Z7314 u24 24) u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4098 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4116 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z952,Z5137,Z952,Z952⟩,⟨Z2134,(R Z6483 u28 28),Z2134,Z2134⟩,⟨(R u63 Z3127 63),Z7321,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4415 u90 90),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5380 u100 100),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u49 Z2511 49),Z6745,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,(R Z7586 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4748 u72 72) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5851,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2686,Z6935,Z2686,Z2686⟩,⟨Z3633,(R Z7814 u110 110),Z3633,Z3633⟩⟩,⟨⟨Z691,(R Z4921 u76 76),Z691,Z691⟩,⟨Z1786,Z6174,Z1786,Z1786⟩,⟨(R u113 Z2953 113),(R Z7136 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4202,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,Z5220,Z1004,Z1004⟩,⟨(R Z2162 u44 44),(R (R Z6555 u98 98) u110 110),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3188,(R (R (R Z7491 u24 24) u88 88) u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z227 65),Z4496,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1180 u88 88),Z5488,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2537 113),(R (R (R Z6804 u24 24) u88 88) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3445,(R (R Z7641 u28 28) u118 118),Z3445,Z3445⟩⟩,⟨⟨Z484,(R Z4778 u72 72),Z484,Z484⟩,⟨Z1495,(R Z5991 u98 98),Z1495,Z1495⟩,⟨(R u113 Z2744 113),(R Z6998 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3683⟩,⟨⟨(R u15 Z727 15),(R (R Z4956 u76 76) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,(R Z6255 u98 98),Z1871,Z1871⟩,⟨Z2991,(R (R Z7188 u24 24) u88 88),Z2991,Z2991⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4288,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,(R Z5276 u100 100),Z1038,Z1038⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z6623 u118 118),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R (R (R Z3229 u110 110) u118 118) u128 128),(R (R Z7514 u24 24) u88 88),(R (R (R Z3229 u110 110) u118 118) u128 128),(R (R (R Z3229 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4624,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1294,(R Z5567 u90 90),Z1294,Z1294⟩,⟨(R u113 Z2576 113),(R Z6840 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3496,(R (R Z7695 u98 98) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4823 u72 72) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1515 32),(R Z6062 u98 98),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u127 Z2834 127),(R (R Z7068 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3735⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5035 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u38 Z1941 38),(R (R Z6350 u24 24) u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z3030 63),Z7218,(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4358,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1083,(R Z5313 u90 90),Z1083,Z1083⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6711 u118 118),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u63 Z3266 63),(R (R Z7538 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4704,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5766 u100 100),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u113 Z2635 113),(R Z6878 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,(R (R (R Z7764 u98 98) u110 110) u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z630 15),(R Z4888 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32),(R (R Z6115 u24 24) u88 88),(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7106,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3799⟩,⟨⟨Z903,(R Z5078 u100 100),Z903,Z903⟩,⟨(R u104 Z2013 104),(R Z6410 u98 98),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7270 u118 118),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4134 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z966,(R Z5155 u100 100),Z966,Z966⟩,⟨Z2142,(R Z6494 u98 98),Z2142,Z2142⟩,⟨(R u127 Z3152 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4432 u100 100),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1141,Z5405,Z1141,Z1141⟩,⟨(R u113 Z2525 113),Z6751,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,(R Z7596 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z449 65),(R Z4752 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,(R Z5915 u98 98),Z1452,Z1452⟩,⟨Z2695,(R (R (R Z6949 u24 24) u88 88) u98 98),Z2695,Z2695⟩,⟨Z3641,Z7841,Z3641,Z3641⟩⟩,⟨⟨Z696,(R Z4930 u76 76),Z696,Z696⟩,⟨Z1791,(R Z6195 u98 98),Z1791,Z1791⟩,⟨Z2961,(R Z7143 u118 118),Z2961,Z2961⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4215 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1011,(R Z5232 u90 90),Z1011,Z1011⟩,⟨(R (R Z2187 u98 98) u110 110),(R (R Z6563 u98 98) u118 118),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3197,(R (R (R Z7499 u24 24) u88 88) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z238 65),(R Z4560 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1247,(R Z5519 u90 90),Z1247,Z1247⟩,⟨(R u49 Z2542 49),(R Z6816 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,(R (R (R Z7648 u28 28) u98 98) u110 110),Z3458,Z3458⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4783 u72 72),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1500,(R Z6015 u110 110),Z1500,Z1500⟩,⟨(R u38 Z2756 38),Z7006,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3697⟩,⟨⟨(R u15 Z735 15),(R (R Z4972 u76 76) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,(R Z6286 u118 118),Z1911,Z1911⟩,⟨Z3003,(R (R (R Z7203 u24 24) u28 28) u88 88),Z3003,Z3003⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4302,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1052,Z5292,Z1052,Z1052⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6667 u118 118),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u63 Z3237 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4644,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1298,(R Z5584 u90 90),Z1298,Z1298⟩,⟨(R u49 Z2597 49),(R Z6847 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3506,(R (R Z7728 u110 110) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4839 u72 72) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1534,Z6078,Z1534,Z1534⟩,⟨(R u127 Z2846 127),(R (R Z7084 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3741⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5041 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u38 Z1945 38) u40 40),(R (R Z6359 u24 24) u88 88),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u127 Z3049 127),(R Z7237 u28 28),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4012 u72 72) u100 100)⟩⟩,⟨⟨⟨Z139,Z4368,Z139,Z139⟩,⟨Z1093,(R Z5328 u90 90),Z1093,Z1093⟩,⟨Z2355,(R Z6721 u98 98),Z2355,Z2355⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R (R Z7553 u24 24) u88 88) u110 110),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4732,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1371,(R Z5771 u100 100),Z1371,Z1371⟩,⟨Z2652,(R Z6883 u118 118),Z2652,Z2652⟩,⟨Z3593,(R (R Z7768 u98 98) u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z646 79),(R Z4903 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32),Z6126,(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32)⟩,⟨Z2912,(R (R Z7114 u28 28) u110 110),Z2912,Z2912⟩,Z3823⟩,⟨⟨(R Z914 u90 90),Z5086,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2083,(R Z6434 u110 110),Z2083,Z2083⟩,⟨(R u108 Z3100 108),(R (R Z7293 u24 24) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩,(R Z4058 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4152 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,Z5176,Z973,Z973⟩,⟨Z2146,(R Z6527 u118 118),Z2146,Z2146⟩,⟨(R u127 Z3163 127),(R (R (R Z7409 u24 24) u88 88) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4452,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z5421 u90 90) u100 100),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u113 Z2529 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3418,(R Z7610 u118 118),Z3418,Z3418⟩⟩,⟨⟨Z459,(R Z4761 u72 72),Z459,Z459⟩,⟨(R Z1470 u31 31),Z5959,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2699 u100 100),(R (R Z6958 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3651⟩,⟨⟨Z705,(R Z4935 u76 76),Z705,Z705⟩,⟨(R Z1813 u100 100),(R Z6218 u110 110),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2977,Z7162,Z2977,Z2977⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4242,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1018 u88 88),Z5253,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2212 u44 44),(R Z6586 u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3201,(R (R (R Z7503 u24 24) u28 28) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u38 Z256 38),(R Z4572 u100 100),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1274,(R Z5530 u90 90),Z1274,Z1274⟩,⟨(R u49 Z2546 49),(R Z6820 u28 28),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3464,(R Z7657 u28 28),Z3464,Z3464⟩⟩,⟨⟨(R Z510 u90 90),(R Z4792 u72 72),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1504 32),Z6026,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u38 Z2773 38),(R (R Z7032 u110 110) u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3710⟩,⟨⟨(R u79 Z749 79),(R Z4990 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1922 u102 102),Z6306,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z3014 u90 90),(R (R Z7207 u24 24) u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4322,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1070,Z5297,Z1070,Z1070⟩,⟨Z2319,(R (R Z6694 u110 110) u118 118),Z2319,Z2319⟩,⟨(R u127 Z3253 127),(R (R (R (R Z7527 u24 24) u88 88) u98 98) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4664,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1308,(R Z5616 u100 100),Z1308,Z1308⟩,⟨(R u49 Z2610 49),(R Z6854 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3527,(R Z7735 u98 98),Z3527,Z3527⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4861 u72 72) u100 100),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6094 u118 118),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u127 Z2852 127),(R (R Z7089 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5059 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1999 u40 40),(R (R Z6370 u24 24) u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3057 127),Z7247,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨Z153,(R (R Z4384 u90 90) u100 100),Z153,Z153⟩,⟨(R Z1100 u24 24),(R Z5337 u90 90),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u38 Z2365 38),(R Z6729 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3320,(R (R (R (R Z7562 u24 24) u88 88) u110 110) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4736 u72 72) u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1382,(R Z5778 u100 100),Z1382,Z1382⟩,⟨Z2666,(R Z6899 u118 118),Z2666,Z2666⟩,⟨Z3614,(R Z7785 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4907 u76 76) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6138,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2927 49),(R Z7124 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3829⟩,⟨⟨Z934,(R Z5103 u90 90),Z934,Z934⟩,⟨Z2105,(R Z6450 u28 28),Z2105,Z2105⟩,⟨(R u108 Z3111 108),(R (R Z7309 u24 24) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4184,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z5198 u100 100),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2156,(R Z6539 u98 98),Z2156,Z2156⟩,⟨Z3175,(R Z7466 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z213 1),(R Z4476 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1174,(R Z5465 u100 100),Z1174,Z1174⟩,⟨(R u113 Z2533 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3434,(R Z7632 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z475,(R (R Z4770 u72 72) u90 90),Z475,Z475⟩,⟨Z1480,(R (R Z5975 u24 24) u88 88),Z1480,Z1480⟩,⟨(R u49 Z2719 49),(R Z6990 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3672⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z4949 u76 76),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1822,(R Z6226 u118 118),Z1822,Z1822⟩,⟨Z2986,Z7171,Z2986,Z2986⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4258 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1022 u88 88),(R Z5271 u100 100),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u108 Z2219 108),Z6598,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R (R Z3224 u110 110) u118 118) u128 128),(R (R (R (R Z7510 u24 24) u28 28) u88 88) u118 118),(R (R (R Z3224 u110 110) u118 118) u128 128),(R (R (R Z3224 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4584 u100 100),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1285 u90 90),(R (R Z5548 u90 90) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2550 49),(R (R Z6827 u28 28) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,(R (R Z7687 u28 28) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4803 u72 72) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 Z1511 32),Z6050,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u63 Z2815 63),(R Z7041 u28 28),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3719⟩,⟨⟨(R u15 Z759 15),(R (R Z5016 u76 76) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1931 38),Z6326,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3018,(R (R (R Z7213 u24 24) u88 88) u118 118),Z3018,Z3018⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4342,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1075,Z5302,Z1075,Z1075⟩,⟨Z2341,(R Z6702 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3259 127),(R (R Z7533 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4684,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1355,(R Z5671 u100 100),Z1355,Z1355⟩,⟨(R u113 Z2624 113),(R Z6870 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3538,(R Z7745 u98 98),Z3538,Z3538⟩⟩,⟨⟨Z618,(R (R Z4866 u72 72) u100 100),Z618,Z618⟩,⟨(R (R Z1552 u90 90) u96 96),Z6103,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2880 u40 40),(R (R Z7094 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3773⟩,⟨⟨Z887,Z5070,Z887,Z887⟩,⟨(R u104 Z2006 104),(R (R (R Z6394 u24 24) u88 88) u118 118),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3068,(R (R Z7255 u98 98) u118 118),Z3068,Z3068⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨Z160,(R Z4410 u90 90),Z160,Z160⟩,⟨Z1119,Z5356,Z1119,Z1119⟩,⟨(R Z2371 u48 48),(R Z6738 u98 98),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3328,(R (R (R Z7566 u24 24) u88 88) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4743 u72 72) u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1392,(R Z5788 u100 100),Z1392,Z1392⟩,⟨Z2678,(R Z6907 u98 98),Z2678,Z2678⟩,⟨Z3618,(R Z7794 u118 118),Z3618,Z3618⟩⟩,⟨⟨Z680,(R Z4915 u76 76),Z680,Z680⟩,⟨(R u38 Z1723 38),Z6159,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2943 113),(R Z7131 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3842⟩,⟨⟨Z948,(R Z5113 u90 90),Z948,Z948⟩,⟨Z2115,(R Z6462 u28 28),Z2115,Z2115⟩,⟨(R Z3119 u128 128),(R (R (R Z7316 u24 24) u88 88) u110 110),(R Z3119 u128 128),(R Z3119 u128 128)⟩,(R Z4100 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4120 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z960,(R Z5149 u100 100),Z960,Z960⟩,⟨Z2135,(R (R Z6486 u28 28) u118 118),Z2135,Z2135⟩,⟨(R u63 Z3128 63),(R Z7340 u28 28),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4416 u90 90),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R Z1127 u118 118),(R Z5381 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u49 Z2515 49),(R Z6746 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,Z7587,Z3393,Z3393⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4749 u72 72) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5872,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2688,(R (R Z6946 u24 24) u88 88),Z2688,Z2688⟩,⟨Z3635,(R Z7817 u118 118),Z3635,Z3635⟩⟩,⟨⟨Z692,(R (R Z4923 u76 76) u90 90),Z692,Z692⟩,⟨Z1787,(R (R Z6178 u24 24) u88 88),Z1787,Z1787⟩,⟨(R u113 Z2955 113),Z7139,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4204,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1005,(R Z5223 u90 90),Z1005,Z1005⟩,⟨(R u108 Z2165 108),(R Z6558 u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3194,(R (R Z7495 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z232 65),Z4504,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,Z5492,Z1181,Z1181⟩,⟨(R u113 Z2538 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R Z7642 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z485,(R Z4779 u72 72),Z485,Z485⟩,⟨Z1496,Z5994,Z1496,Z1496⟩,⟨(R u113 Z2745 113),(R (R Z6999 u98 98) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3684⟩,⟨⟨(R u15 Z728 15),(R Z4959 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1873 38),(R Z6278 u110 110),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2992,Z7191,Z2992,Z2992⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4290,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,Z5285,Z1046,Z1046⟩,⟨(R u108 Z2271 108),Z6626,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3232 63),(R (R (R Z7518 u24 24) u88 88) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4628,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1295,(R Z5569 u90 90),Z1295,Z1295⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z6842 u98 98),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3498,(R Z7708 u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4824 u72 72) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1516 32),(R Z6063 u98 98),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u127 Z2837 127),Z7071,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3737⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5037 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u38 Z1942 38),(R (R (R Z6354 u24 24) u28 28) u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z3031 63),(R Z7227 u28 28),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4362,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1084,(R Z5317 u100 100),Z1084,Z1084⟩,⟨(R Z2347 u111 111),Z6713,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R (R Z7542 u24 24) u88 88) u110 110),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4708,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5767 u100 100),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u113 Z2636 113),(R (R Z6879 u110 110) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3579,(R (R Z7765 u98 98) u110 110),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z634 15),(R Z4893 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32),Z6118,(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7107 u28 28),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3800⟩,⟨⟨(R Z911 u90 90),Z5080,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z2029 u111 111),(R Z6411 u98 98),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7288 u110 110) u118 118),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4138,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z967,(R Z5156 u100 100),Z967,Z967⟩,⟨Z2143,(R Z6495 u98 98),Z2143,Z2143⟩,⟨(R u127 Z3153 127),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z4440,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1142,Z5415,Z1142,Z1142⟩,⟨(R u113 Z2526 113),Z6763,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3399,(R Z7601 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4754 u72 72) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1464,Z5951,Z1464,Z1464⟩,⟨(R Z2696 u100 100),(R (R (R Z6955 u24 24) u88 88) u110 110),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3642,(R Z7850 u110 110),Z3642,Z3642⟩⟩,⟨⟨Z697,(R Z4931 u76 76),Z697,Z697⟩,⟨Z1809,Z6198,Z1809,Z1809⟩,⟨Z2965,Z7144,Z2965,Z2965⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4216 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1012,(R Z5233 u90 90),Z1012,Z1012⟩,⟨Z2189,(R Z6566 u98 98),Z2189,Z2189⟩,⟨Z3198,(R (R Z7500 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z239 65),(R Z4562 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1248,(R Z5520 u90 90),Z1248,Z1248⟩,⟨(R u49 Z2543 49),Z6817,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R (R Z7649 u28 28) u98 98),Z3460,Z3460⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4785 u72 72) u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u32 Z1501 32),Z6019,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u38 Z2761 38),(R Z7012 u110 110),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3699⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4976 u76 76) u90 90),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1918 u102 102),(R Z6287 u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z3008,(R (R Z7204 u24 24) u88 88),Z3008,Z3008⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4310,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1053,Z5293,Z1053,Z1053⟩,⟨Z2300,Z6670,Z2300,Z2300⟩,⟨(R u63 Z3238 63),(R (R (R Z7522 u24 24) u88 88) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z300,Z4648,Z300,Z300⟩,⟨Z1305,(R Z5585 u90 90),Z1305,Z1305⟩,⟨(R u49 Z2598 49),Z6848,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3510,(R Z7729 u110 110),Z3510,Z3510⟩⟩,⟨⟨Z567,(R Z4842 u72 72),Z567,Z567⟩,⟨Z1535,(R Z6086 u110 110),Z1535,Z1535⟩,⟨(R u127 Z2847 127),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3742⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5046 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u38 Z1946 38) u40 40),(R (R (R Z6362 u24 24) u88 88) u98 98),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u127 Z3050 127),(R Z7238 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨Z141,(R Z4374 u90 90),Z141,Z141⟩,⟨Z1094,(R (R Z5330 u90 90) u100 100),Z1094,Z1094⟩,⟨(R u38 Z2356 38),Z6722,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3317,(R (R Z7554 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4733 u72 72) u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1376,(R Z5772 u100 100),Z1376,Z1376⟩,⟨Z2658,Z6884,Z2658,Z2658⟩,⟨Z3595,(R Z7772 u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z647 79),(R Z4904 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6130 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2917 49),(R (R Z7116 u28 28) u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3826⟩,⟨⟨(R Z915 u90 90),(R Z5088 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2084,(R Z6435 u110 110),Z2084,Z2084⟩,⟨Z3101,Z7296,Z3101,Z3101⟩,(R Z4060 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4164,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,Z5177,Z974,Z974⟩,⟨Z2153,Z6530,Z2153,Z2153⟩,⟨(R u127 Z3164 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4460,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5424 u90 90),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u113 Z2530 113),(R (R (R Z6794 u24 24) u28 28) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3420,(R Z7621 u118 118),Z3420,Z3420⟩⟩,⟨⟨Z460,(R Z4767 u72 72),Z460,Z460⟩,⟨(R Z1471 u31 31),Z5962,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2700,(R Z6969 u118 118),Z2700,Z2700⟩,Z3654⟩,⟨⟨Z714,(R Z4936 u76 76),Z714,Z714⟩,⟨(R Z1814 u100 100),(R Z6219 u110 110),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2978,(R Z7167 u110 110),Z2978,Z2978⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4244,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1019 u88 88),Z5255,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2214 u44 44),(R Z6587 u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3202,(R (R (R Z7504 u24 24) u28 28) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z261,(R Z4577 u100 100),Z261,Z261⟩,⟨Z1277,(R Z5531 u90 90),Z1277,Z1277⟩,⟨(R u49 Z2547 49),(R Z6823 u28 28),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,(R (R Z7674 u28 28) u110 110),Z3465,Z3465⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4796 u72 72),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1506,Z6030,Z1506,Z1506⟩,⟨Z2775,(R Z7033 u110 110),Z2775,Z2775⟩,Z3712⟩,⟨⟨(R u79 Z751 79),(R (R Z4992 u76 76) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,Z6307,Z1923,Z1923⟩,⟨(R Z3015 u90 90),(R (R Z7209 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4330 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1071,Z5298,Z1071,Z1071⟩,⟨Z2338,(R (R Z6695 u110 110) u118 118),Z2338,Z2338⟩,⟨(R u127 Z3254 127),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4668,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1311 u28 28),Z5635,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u113 Z2621 113),(R Z6859 u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3528,(R (R Z7737 u98 98) u110 110),Z3528,Z3528⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4862 u72 72) u100 100),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6095 u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2855,(R (R (R Z7091 u24 24) u88 88) u110 110),Z2855,Z2855⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5061,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),(R (R Z6378 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3061 127),(R Z7249 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨Z154,(R Z4392 u90 90),Z154,Z154⟩,⟨(R Z1102 u24 24),(R Z5338 u90 90),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u38 Z2366 38),Z6731,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3321,(R (R (R Z7563 u24 24) u88 88) u110 110),Z3321,Z3321⟩⟩,⟨⟨Z406,(R (R (R Z4737 u72 72) u76 76) u90 90),Z406,Z406⟩,⟨Z1387,(R Z5780 u100 100),Z1387,Z1387⟩,⟨Z2667,Z6902,Z2667,Z2667⟩,⟨Z3615,(R Z7791 u110 110),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z659 79),(R Z4908 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6146,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2930 49),(R Z7126 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3830⟩,⟨⟨Z935,(R (R Z5105 u90 90) u100 100),Z935,Z935⟩,⟨Z2107,(R (R Z6454 u28 28) u98 98),Z2107,Z2107⟩,⟨Z3112,(R (R (R Z7310 u24 24) u88 88) u98 98),Z3112,Z3112⟩,(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4186,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,Z5200,Z998,Z998⟩,⟨(R Z2157 u44 44),(R Z6546 u98 98),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3177,(R (R Z7484 u110 110) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z221 65),Z4484,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),(R Z5466 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2534 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3436,(R (R Z7633 u28 28) u98 98),Z3436,Z3436⟩⟩,⟨⟨Z478,(R (R Z4774 u72 72) u100 100),Z478,Z478⟩,⟨Z1492,(R Z5983 u28 28),Z1492,Z1492⟩,⟨(R u113 Z2738 113),(R Z6992 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3675⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z4950 u76 76),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1828,(R Z6227 u118 118),Z1828,Z1828⟩,⟨Z2988,(R Z7172 u118 118),Z2988,Z2988⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4262,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z5272 u100 100),Z1023,Z1023⟩,⟨(R u108 Z2223 108),Z6607,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3225 u118 118) u128 128),(R (R (R Z7511 u24 24) u28 28) u88 88),(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩,⟨⟨Z281,(R Z4585 u100 100),Z281,Z281⟩,⟨(R Z1286 u90 90),(R (R Z5549 u90 90) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2551 49),(R Z6829 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,(R Z7689 u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z519 15),(R Z4806 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1512 32),(R Z6054 u28 28),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u63 Z2820 63),(R Z7043 u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3722⟩,⟨⟨(R u15 Z760 15),(R (R Z5018 u76 76) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1932 38),(R Z6334 u110 110),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z3019 63),(R (R Z7214 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4344,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1076,Z5310,Z1076,Z1076⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6703 u118 118),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u127 Z3261 127),(R (R (R Z7535 u24 24) u88 88) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4688,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1356,Z5690,Z1356,Z1356⟩,⟨(R u113 Z2632 113),Z6871,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3553,(R (R Z7755 u98 98) u110 110),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4867 u72 72) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6107,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2881 u24 24),(R Z7095 u28 28),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3774⟩,⟨⟨Z888,Z5071,Z888,Z888⟩,⟨(R u104 Z2007 104),(R (R Z6398 u24 24) u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3071,(R Z7256 u98 98),Z3071,Z3071⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨Z161,(R Z4412 u90 90),Z161,Z161⟩,⟨(R Z1123 u88 88),Z5362,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6739,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,(R Z7567 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4744 u72 72) u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,Z5823,Z1393,Z1393⟩,⟨Z2680,(R Z6915 u118 118),Z2680,Z2680⟩,⟨Z3619,(R Z7796 u118 118),Z3619,Z3619⟩⟩,⟨⟨Z688,(R Z4916 u76 76),Z688,Z688⟩,⟨Z1736,(R Z6162 u118 118),Z1736,Z1736⟩,⟨(R u113 Z2946 113),(R (R Z7133 u98 98) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3847⟩,⟨⟨Z949,(R Z5114 u90 90),Z949,Z949⟩,⟨Z2130,(R Z6463 u28 28),Z2130,Z2130⟩,⟨Z3124,(R (R Z7317 u24 24) u88 88),Z3124,Z3124⟩,(R Z4104 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4126,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z964,(R Z5150 u100 100),Z964,Z964⟩,⟨Z2136,(R (R Z6487 u28 28) u118 118),Z2136,Z2136⟩,⟨(R u63 Z3140 63),(R (R Z7398 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z4418 u90 90),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5395,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u49 Z2518 49),Z6747,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3394,(R Z7591 u98 98),Z3394,Z3394⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4750 u72 72) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5883,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2691,(R (R (R Z6947 u24 24) u28 28) u88 88),Z2691,Z2691⟩,⟨Z3637,(R Z7837 u110 110),Z3637,Z3637⟩⟩,⟨⟨Z694,(R (R Z4927 u76 76) u100 100),Z694,Z694⟩,⟨Z1788,(R Z6187 u28 28),Z1788,Z1788⟩,⟨(R u113 Z2956 113),(R Z7141 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4206,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1006,(R (R Z5225 u90 90) u100 100),Z1006,Z1006⟩,⟨(R u108 Z2166 108),(R Z6559 u98 98),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3195,(R (R (R Z7497 u24 24) u88 88) u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z233 65),Z4508,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,Z5493,Z1235,Z1235⟩,⟨(R u113 Z2540 113),(R Z6808 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3454,(R (R Z7643 u28 28) u98 98),Z3454,Z3454⟩⟩,⟨⟨Z492,(R Z4781 u72 72),Z492,Z492⟩,⟨Z1497,Z5998,Z1497,Z1497⟩,⟨(R Z2750 u118 118),(R Z7000 u98 98),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3686⟩,⟨⟨(R u15 Z731 15),(R Z4965 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1879 38),(R Z6279 u110 110),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2997,(R Z7198 u110 110),Z2997,Z2997⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4294,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1048,Z5290,Z1048,Z1048⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6659 u110 110),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u63 Z3233 63),(R (R Z7519 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4632,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1296,(R Z5571 u90 90),Z1296,Z1296⟩,⟨Z2594,(R (R Z6844 u98 98) u110 110),Z2594,Z2594⟩,⟨Z3500,(R Z7710 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4825 u72 72) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1517,Z6066,Z1517,Z1517⟩,⟨(R u127 Z2840 127),(R (R Z7082 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3738⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5039 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1943 38),(R (R (R Z6355 u24 24) u28 28) u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z3037 63),(R (R Z7234 u28 28) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4009 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4364,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1085,Z5325,Z1085,Z1085⟩,⟨(R u38 Z2353 38),Z6714,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3269 63),(R (R (R Z7544 u24 24) u88 88) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z349 u72 72),Z4724,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1369,(R Z5768 u100 100),Z1369,Z1369⟩,⟨Z2645,(R Z6880 u110 110),Z2645,Z2645⟩,⟨Z3589,(R (R Z7766 u98 98) u118 118),Z3589,Z3589⟩⟩,⟨⟨Z643,(R Z4901 u72 72),Z643,Z643⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),Z6119,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨(R u104 Z2891 104),(R (R Z7108 u28 28) u98 98),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3813⟩,⟨⟨(R Z912 u90 90),Z5082,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6414,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7290 u118 118),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R Z4054 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4140,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,Z5165,Z969,Z969⟩,⟨Z2144,(R Z6519 u110 110),Z2144,Z2144⟩,⟨(R u127 Z3154 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z194,Z4444,Z194,Z194⟩,⟨Z1148,Z5416,Z1148,Z1148⟩,⟨(R u113 Z2527 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,(R Z7603 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z452 65),(R Z4756 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1465,Z5954,Z1465,Z1465⟩,⟨(R Z2697 u100 100),(R (R Z6956 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3644,(R (R Z7851 u110 110) u118 118),Z3644,Z3644⟩⟩,⟨⟨Z702,(R Z4932 u76 76),Z702,Z702⟩,⟨Z1810,Z6210,Z1810,Z1810⟩,⟨Z2966,(R Z7148 u110 110),Z2966,Z2966⟩,Z3863⟩⟩,⟨⟨⟨Z35,Z4224,Z35,Z35⟩,⟨Z1016,(R Z5234 u90 90),Z1016,Z1016⟩,⟨(R Z2210 u44 44),(R Z6567 u98 98),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3199,(R (R (R Z7501 u24 24) u28 28) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z247,(R Z4564 u100 100),Z247,Z247⟩,⟨Z1259,(R (R Z5522 u90 90) u100 100),Z1259,Z1259⟩,⟨(R u49 Z2544 49),(R Z6818 u28 28),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3462,(R (R Z7651 u28 28) u98 98),Z3462,Z3462⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4789 u72 72) u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 Z1502 32),(R Z6022 u118 118),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u38 Z2767 38),(R Z7014 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3701⟩,⟨⟨(R u79 Z747 79),(R (R Z4977 u76 76) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1919 u102 102),(R (R Z6294 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3012,(R (R (R Z7205 u24 24) u88 88) u98 98),Z3012,Z3012⟩,(R (R Z3974 u72 72) u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4314 u90 90),Z88,Z88⟩,⟨Z1057,Z5295,Z1057,Z1057⟩,⟨Z2314,(R Z6690 u110 110),Z2314,Z2314⟩,⟨(R u63 Z3241 63),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4652,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1306,(R Z5586 u90 90),Z1306,Z1306⟩,⟨(R u49 Z2607 49),Z6850,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3517,(R Z7730 u118 118),Z3517,Z3517⟩⟩,⟨⟨Z576,(R Z4848 u72 72),Z576,Z576⟩,⟨Z1536,(R Z6087 u110 110),Z1536,Z1536⟩,⟨(R u127 Z2849 127),(R (R Z7086 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3747⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5055 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u38 Z1950 38) u40 40),(R (R (R Z6363 u24 24) u88 88) u98 98),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u127 Z3051 127),(R Z7244 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨Z146,(R (R Z4381 u90 90) u100 100),Z146,Z146⟩,⟨Z1095,(R Z5332 u90 90),Z1095,Z1095⟩,⟨(R u38 Z2357 38),(R Z6727 u110 110),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3318,(R (R Z7556 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4734 u72 72) u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1377,(R Z5773 u100 100),Z1377,Z1377⟩,⟨Z2664,(R (R Z6887 u24 24) u88 88),Z2664,Z2664⟩,⟨Z3596,(R Z7774 u118 118),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z648 79),(R Z4905 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6131 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2920 49),(R Z7117 u28 28),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3827⟩,⟨⟨Z917,(R Z5092 u100 100),Z917,Z917⟩,⟨Z2095,(R Z6442 u118 118),Z2095,Z2095⟩,⟨(R u108 Z3105 108),(R (R Z7307 u24 24) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4168,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,Z5193,Z980,Z980⟩,⟨Z2154,(R Z6534 u98 98),Z2154,Z2154⟩,⟨(R u127 Z3165 127),Z7412,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z207 1),Z4466,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1167,(R Z5429 u90 90),Z1167,Z1167⟩,⟨(R u113 Z2531 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3432,(R (R Z7628 u110 110) u118 118),Z3432,Z3432⟩⟩,⟨⟨Z471,(R Z4768 u72 72),Z471,Z471⟩,⟨Z1478,Z5967,Z1478,Z1478⟩,⟨(R u49 Z2701 49),(R Z6982 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3661⟩,⟨⟨(R Z718 u80 80),(R (R Z4938 u76 76) u90 90),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1815 u100 100),Z6222,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2981,(R (R Z7168 u110 110) u118 118),Z2981,Z2981⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4250,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1020,(R Z5269 u100 100),Z1020,Z1020⟩,⟨(R u108 Z2217 108),(R Z6594 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3203,(R (R (R (R Z7508 u24 24) u28 28) u88 88) u110 110),Z3203,Z3203⟩⟩,⟨⟨(R u38 Z262 38),(R Z4579 u100 100),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1282 u90 90),(R (R Z5543 u90 90) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2548 49),(R (R Z6825 u28 28) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,(R (R (R Z7683 u28 28) u110 110) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z512,(R Z4797 u72 72),Z512,Z512⟩,⟨Z1507,Z6042,Z1507,Z1507⟩,⟨Z2806,(R Z7036 u118 118),Z2806,Z2806⟩,Z3715⟩,⟨⟨(R u79 Z754 79),(R (R Z5013 u76 76) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1929 38),(R Z6310 u98 98),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z3016 u90 90),(R (R (R Z7211 u24 24) u88 88) u110 110),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z3982 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4332 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1072,Z5300,Z1072,Z1072⟩,⟨Z2339,(R Z6698 u110 110),Z2339,Z2339⟩,⟨(R u127 Z3256 127),(R (R (R (R Z7529 u24 24) u88 88) u98 98) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4672,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1312 u28 28),(R Z5665 u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u113 Z2622 113),Z6860,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3531,(R (R Z7739 u98 98) u118 118),Z3531,Z3531⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4863 u72 72) u100 100),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6098,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2859,(R (R Z7092 u24 24) u88 88),Z2859,Z2859⟩,Z3765⟩,⟨⟨Z864,(R Z5063 u100 100),Z864,Z864⟩,⟨(R Z2002 u40 40),(R (R Z6379 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3062 127),(R (R Z7253 u98 98) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨Z158,(R Z4396 u90 90),Z158,Z158⟩,⟨Z1108,(R Z5339 u90 90),Z1108,Z1108⟩,⟨Z2367,(R (R Z6734 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3324,(R (R (R Z7564 u24 24) u88 88) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4739 u72 72) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,(R Z5786 u100 100),Z1389,Z1389⟩,⟨Z2670,(R (R Z6903 u24 24) u88 88),Z2670,Z2670⟩,⟨Z3616,(R (R Z7792 u110 110) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4911 u76 76) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6154 u110 110),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2932 49),Z7127,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3831⟩,⟨⟨Z940,(R Z5108 u90 90),Z940,Z940⟩,⟨Z2108,(R (R Z6455 u28 28) u98 98),Z2108,Z2108⟩,⟨(R u108 Z3113 108),(R (R Z7312 u24 24) u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩,(R Z4096 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4188,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,Z5205,Z999,Z999⟩,⟨(R Z2158 u44 44),(R Z6547 u98 98),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3182,(R (R (R Z7489 u24 24) u28 28) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z225 65),Z4488,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),(R Z5471 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2535 113),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3437,(R (R Z7639 u28 28) u110 110),Z3437,Z3437⟩⟩,⟨⟨Z482,(R Z4776 u72 72),Z482,Z482⟩,⟨Z1493,Z5986,Z1493,Z1493⟩,⟨(R u113 Z2739 113),(R Z6993 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3680⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z4951 u76 76),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1834,Z6230,Z1834,Z1834⟩,⟨Z2989,(R (R Z7174 u24 24) u88 88),Z2989,Z2989⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4266,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,(R Z5274 u100 100),Z1025,Z1025⟩,⟨(R u108 Z2224 108),(R Z6615 u110 110),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3226 u110 110) u128 128),(R (R (R Z7512 u24 24) u88 88) u98 98),(R (R Z3226 u110 110) u128 128),(R (R Z3226 u110 110) u128 128)⟩⟩,⟨⟨Z290,(R Z4587 u100 100),Z290,Z290⟩,⟨Z1287,(R (R Z5550 u90 90) u100 100),Z1287,Z1287⟩,⟨(R u113 Z2569 113),(R Z6835 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3493,(R (R Z7693 u98 98) u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4816 u72 72) u90 90) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1513 32),Z6058,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u63 Z2826 63),Z7044,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3724⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z5019 u76 76) u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1933 38),(R Z6342 u118 118),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z3024 63),(R Z7215 u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z3994 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4346,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1081,Z5311,Z1081,Z1081⟩,⟨(R (R Z2343 u110 110) u111 111),Z6706,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R Z7536 u24 24) u88 88),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u79 Z341 79),Z4692,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1357,Z5692,Z1357,Z1357⟩,⟨(R u113 Z2633 113),(R Z6872 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3566,(R Z7756 u98 98),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z621 15),(R Z4876 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6110,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7097 u98 98),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3793⟩,⟨⟨Z889,Z5072,Z889,Z889⟩,⟨(R u104 Z2009 104),(R Z6402 u28 28),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3093 u28 28),Z7264,(R Z3093 u28 28),(R Z3093 u28 28)⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨Z164,(R Z4413 u90 90),Z164,Z164⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5375 u100 100),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6742,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3357,(R Z7577 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4745 u72 72) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1429,Z5840,Z1429,Z1429⟩,⟨Z2682,(R (R Z6918 u24 24) u88 88),Z2682,Z2682⟩,⟨Z3620,(R Z7804 u110 110),Z3620,Z3620⟩⟩,⟨⟨Z689,(R Z4918 u76 76),Z689,Z689⟩,⟨Z1765,(R Z6163 u118 118),Z1765,Z1765⟩,⟨(R u113 Z2947 113),(R Z7134 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3848⟩,⟨⟨Z950,(R Z5128 u100 100),Z950,Z950⟩,⟨Z2131,(R Z6470 u28 28),Z2131,Z2131⟩,⟨(R u63 Z3125 63),(R (R (R Z7318 u24 24) u88 88) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4110 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23654 ok23654)
